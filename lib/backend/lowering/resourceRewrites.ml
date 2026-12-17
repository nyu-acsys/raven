(** Resource-statement rewrites shared by both backends. *)

open Base
open Ast
open Ast.Stmt
open Ast.Expr
open Util
open QuantifiedIndex

let rec rewrite_fpu (stmt : Stmt.t) : Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  match stmt.stmt_desc with
  | Basic (Fpu fpu_desc) ->
      let* field_symbol =
        let* symbol = Rewriter.find_and_reify fpu_desc.fpu_field in
        match symbol with
        | FieldDef f -> Rewriter.return f
        | _ -> Error.internal_error stmt.stmt_loc "expected a field_def"
      in

      let field_expr = Expr.mk_var ~typ:field_symbol.field_type fpu_desc.fpu_field in
      let* resource = ResourceDescriptor.field fpu_desc.fpu_field in

      let old_val =
        match fpu_desc.fpu_old_val with
        | Some expr -> expr
        | None ->
            let view = ResourceDescriptor.view ~loc:stmt.stmt_loc resource in
            Expr.mk_maplookup ~loc:stmt.stmt_loc view fpu_desc.fpu_ref
      in

      let assert_stmt =
        let error =
          ( Error.Verification Error.Frame_preserving_update,
            stmt.stmt_loc,
            "This update may not be frame-preserving" )
        in
        Stmt.mk_assert_expr ~loc:stmt.stmt_loc
          ~cmnt:("FPU stmt: " ^ Stmt.to_string stmt)
          ~spec_error:[ Stmt.mk_const_spec_error error ]
          (Expr.mk_app ~loc:stmt.stmt_loc ~typ:Type.bool (Expr.Var resource.fpu_allowed)
             [ old_val; fpu_desc.fpu_new_val ])
      in

      let exhale_stmt =
        let error =
          ( Error.Verification Error.Frame_preserving_update,
            stmt.stmt_loc,
            "This update may not be frame-preserving" )
        in
        Stmt.mk_exhale_expr ~loc:stmt.stmt_loc
          ~cmnt:("FPU stmt: " ^ Stmt.to_string stmt)
          ~spec_error:[ Stmt.mk_const_spec_error error ]
          (Expr.mk_app ~loc:stmt.stmt_loc ~typ:Type.perm Expr.Own
             [ fpu_desc.fpu_ref; field_expr; old_val ])
      in

      let inhale_stmt =
        Stmt.mk_inhale_expr ~loc:stmt.stmt_loc
          ~cmnt:("FPU stmt: " ^ Stmt.to_string stmt)
          (Expr.mk_app ~loc:stmt.stmt_loc ~typ:Type.perm Expr.Own
             [ fpu_desc.fpu_ref; field_expr; fpu_desc.fpu_new_val ])
      in

      let new_stmt =
        Stmt.mk_block_stmt ~loc:stmt.stmt_loc [ assert_stmt; exhale_stmt; inhale_stmt ]
      in

      Rewriter.return new_stmt
  | _ -> Rewriter.Stmt.descend stmt ~f:rewrite_fpu

type bind_target = {
  target : expr;  (** A variable bound. *)
  existential : var_decl;  (** The assertion's existential for it. *)
}

type lowered_bind = {
  bind_targets : bind_target list;
  bind_assert : Stmt.t;  (** That some values satisfy the right-hand side. *)
  bind_havocs : Stmt.t list;
  bind_assume : Stmt.t;  (** That the variables' new values satisfy it. *)
}

(** The parts that the bind [stmt] of [bind_desc] lowers to, in this order. *)
let lower_bind (stmt : Stmt.t) (bind_desc : Stmt.bind_desc) : lowered_bind Rewriter.t =
  let open Rewriter.Syntax in
  let* bind_lhs =
    Rewriter.List.map bind_desc.bind_lhs ~f:(fun qual_ident ->
        let* qual_ident, symbol = Rewriter.resolve_and_find qual_ident in
        let+ typ = Rewriter.Symbol.reify_type (QualIdent.to_loc qual_ident) symbol in
        Expr.mk_var ~typ qual_ident)
  in
  let exis_vars =
    List.map bind_lhs ~f:(fun e ->
        let ident_name = "$bind_" ^ QualIdent.to_string (Expr.to_qual_ident e) in
        Type.mk_var_decl ~loc:stmt.stmt_loc ~ghost:true
          (Ident.fresh stmt.stmt_loc ident_name)
          (Expr.to_type e))
  in
  let alpha_renaming_map =
    List.fold2_exn bind_lhs exis_vars
      ~init:(Map.empty (module QualIdent))
      ~f:(fun renam_map e1 e2 ->
        Map.add_exn renam_map ~key:(Expr.to_qual_ident e1) ~data:(Expr.from_var_decl e2))
  in
  let spec_error =
    match bind_desc.bind_rhs.spec_error with
    | [] ->
        let error =
          ( Error.Verification Error.Bind,
            Expr.to_loc bind_desc.bind_rhs.spec_form,
            "The right-hand side of this bind statement may not hold" )
        in
        [ Stmt.mk_const_spec_error error ]
    | errors -> errors
  in
  let cmnt = "Bind stmt: " ^ Stmt.to_string stmt in
  Rewriter.return
    {
      bind_targets =
        List.map2_exn bind_lhs exis_vars ~f:(fun target existential ->
            { target; existential });
      bind_assert =
        Stmt.mk_assert_expr ~loc:stmt.stmt_loc ~cmnt ~spec_error
          (Expr.mk_binder Exists ~loc:stmt.stmt_loc exis_vars
             (Expr.alpha_renaming bind_desc.bind_rhs.spec_form alpha_renaming_map));
      bind_havocs =
        List.map bind_lhs ~f:(fun destination ->
            Stmt.mk_havoc ~loc:stmt.stmt_loc (Expr.to_qual_ident destination));
      bind_assume =
        Stmt.mk_assume_expr ~loc:stmt.stmt_loc ~cmnt bind_desc.bind_rhs.spec_form;
    }

let rec skolemize_inhale_expr (universal_quants : universal_quants)
    (subst : expr qual_ident_map) (expr : expr) : expr Rewriter.t =
  let open Rewriter.Syntax in
  (* Inhales use arbitrary variables/maps; WitnessComputation constrains exhale functions. *)
  let generate_skolem_function_inhale (universal_quants : universal_quants)
      (var_decl : var_decl) : expr Rewriter.t =
    let univ_quants_list = universal_quants.univ_vars in
    (* univ_quants_list computed here to keep the ordering on keys constant for the construction *)
    if List.is_empty univ_quants_list then
      let var_decl =
        {
          var_decl with
          var_name = Ident.fresh var_decl.var_loc var_decl.var_name.ident_name;
        }
      in
      let symbol =
        Module.VarDef { var_decl; var_init = None; var_is_free = MachineFree }
      in
      let* _ = Rewriter.introduce_symbol symbol in

      Rewriter.return
        (Expr.mk_var ~typ:var_decl.var_type (QualIdent.from_ident var_decl.var_name))
    else
      let map_dom_type =
        Type.mk_prod var_decl.var_loc
          (List.map univ_quants_list ~f:(fun (_, v_d) -> v_d.var_type))
      in
      let var_type = Type.mk_map var_decl.var_loc map_dom_type var_decl.var_type in

      let var_decl =
        {
          var_decl with
          var_name =
            Ident.fresh var_decl.var_loc ("skolem_" ^ var_decl.var_name.ident_name);
          var_type;
        }
      in
      let symbol =
        Module.VarDef { var_decl; var_init = None; var_is_free = MachineFree }
      in
      let* _ = Rewriter.introduce_symbol symbol in

      let tuple_expr =
        Expr.mk_tuple
          (List.map univ_quants_list ~f:(fun (_, v_d) ->
               Expr.mk_var ~typ:v_d.var_type (QualIdent.from_ident v_d.var_name)))
      in

      Rewriter.return
        (Expr.mk_maplookup
           (Expr.mk_var ~typ:var_decl.var_type (QualIdent.from_ident var_decl.var_name))
           tuple_expr)
  in

  match expr with
  | Binder (Forall, var_decls, trgs, e, e_attr) ->
      let universal_quants =
        let new_quants =
          List.map var_decls ~f:(fun var_decl -> (var_decl.var_name, var_decl))
        in
        { universal_quants with univ_vars = universal_quants.univ_vars @ new_quants }
      in

      let trgs = List.map trgs ~f:(List.map ~f:(fun e -> Expr.alpha_renaming e subst)) in
      let* e = skolemize_inhale_expr universal_quants subst e in

      Rewriter.return Expr.(Binder (Forall, var_decls, trgs, e, e_attr))
  | Binder (Exists, var_decls, trgs, e, e_attr) ->
      let* subst =
        Rewriter.List.fold_left var_decls ~init:subst ~f:(fun map var_decl ->
            let* (new_expr : expr) =
              generate_skolem_function_inhale universal_quants var_decl
            in
            Rewriter.return
              (Map.add_exn map
                 ~key:(QualIdent.from_ident var_decl.var_name)
                 ~data:new_expr))
      in

      let* e = skolemize_inhale_expr universal_quants subst e in

      let* () =
        Rewriter.Logs.debug (fun printers m ->
            m "ResourceRewrites.skolemize_inhale_expr: found existentials:  e: %a"
              printers.pr_expr e)
      in
      Rewriter.return e
  | App (Var name, args, attr) ->
      let+ args =
        Rewriter.List.map args ~f:(skolemize_inhale_expr universal_quants subst)
      in
      Option.value (Map.find subst name) ~default:(App (Var name, args, attr))
  | _ ->
      let* expr =
        Rewriter.Expr.descend expr ~f:(skolemize_inhale_expr universal_quants subst)
      in

      let* () =
        Rewriter.Logs.debug (fun printers m ->
            m "ResourceRewrites.skolemize_inhale_expr: e: %a" printers.pr_expr expr)
      in
      Rewriter.return expr

let rec rewriter_skolemize_inhale_stmts (stmt : Stmt.t) : Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  match stmt.stmt_desc with
  | Basic (Spec (spec_kind, spec)) -> (
      match spec_kind with
      | Inhale ->
          let* e =
            skolemize_inhale_expr
              { univ_vars = []; triggers = []; context = []; ambient = [] }
              (Map.empty (module QualIdent))
              spec.spec_form
          in

          let spec = { spec with spec_form = e } in

          Rewriter.return { stmt with stmt_desc = Basic (Spec (spec_kind, spec)) }
      | _ -> Rewriter.return stmt)
  | _ -> Rewriter.Stmt.descend stmt ~f:rewriter_skolemize_inhale_stmts

let rec rewriter_skolemize_assume_stmts (stmt : Stmt.t) : Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  match stmt.stmt_desc with
  | Basic (Spec (spec_kind, spec)) -> (
      match spec_kind with
      | Assume ->
          let* e =
            skolemize_inhale_expr
              { univ_vars = []; triggers = []; context = []; ambient = [] }
              (Map.empty (module QualIdent))
              spec.spec_form
          in

          let spec = { spec with spec_form = e } in

          Rewriter.return { stmt with stmt_desc = Basic (Spec (spec_kind, spec)) }
      | _ -> Rewriter.return stmt)
  | _ -> Rewriter.Stmt.descend stmt ~f:rewriter_skolemize_assume_stmts

let rec rewriter_eliminate_binds_for_inhale (stmt : Stmt.t) :
    (Stmt.t, expr option) Rewriter.t_ext =
  let open Rewriter.Syntax in
  match stmt.stmt_desc with
  | Basic (Spec (Inhale, spec)) ->
      let* () = Rewriter.set_user_state (Some spec.spec_form) in
      Rewriter.return stmt
  | Basic (Spec (Assert, spec)) ->
      let* () = Rewriter.set_user_state (Some spec.spec_form) in
      Rewriter.return stmt
  | Basic (Bind bind_desc) -> (
      let* prev_expr = Rewriter.current_user_state in
      let* () = Rewriter.set_user_state None in

      match prev_expr with
      | None -> Rewriter.return stmt
      | Some prev_expr -> (
          let* printers = Rewriter.current_printers in
          let* expand = Rewriter.current_type_expander in
          Logs.debug (fun m ->
              m
                "ResourceRewrites.rewriter_eliminate_binds_for_inhale: bind_desc: %a; \
                 prev_expr: %a"
                printers.pr_stmt stmt printers.pr_expr prev_expr);

          let* bind_lhs_var_decls =
            Rewriter.List.map bind_desc.bind_lhs ~f:(fun qual_ident ->
                let* symbol = Rewriter.find qual_ident in
                Rewriter.Symbol.reify_var_decl symbol)
          in

          match
            ExpressionMatching.match_up_expr ~expand ~printers
              bind_desc.bind_rhs.spec_form prev_expr bind_lhs_var_decls
          with
          | None ->
              Logs.debug (fun m ->
                  m
                    "ResourceRewrites.rewriter_eliminate_binds_for_inhale: Could not \
                     match up expressions");
              Rewriter.return stmt
          | Some var_map ->
              Logs.debug (fun m ->
                  m "ResourceRewrites.rewriter_eliminate_binds_for_inhale: var_map: %a"
                    (Util.Print.pr_map ~key:Ident.pr ~value:printers.pr_type_var_decl)
                    (Map.map ~f:Stdlib.fst var_map));
              let assign_stmts =
                List.map bind_lhs_var_decls ~f:(fun var_decl ->
                    let _, rhs = Map.find_exn var_map var_decl.var_name in

                    Stmt.mk_assign
                      ~loc:(Expr.to_loc bind_desc.bind_rhs.spec_form)
                      [ var_decl.var_name |> QualIdent.from_ident ]
                      rhs)
              in

              Rewriter.return
                (Stmt.mk_block_stmt
                   ~loc:(Expr.to_loc bind_desc.bind_rhs.spec_form)
                   assign_stmts)))
  | _ ->
      let* () = Rewriter.set_user_state None in
      Rewriter.Stmt.descend stmt ~f:rewriter_eliminate_binds_for_inhale

let rec rewriter_user_annot_elim_exists_from_exhales (stmt : Stmt.t) :
    (Stmt.t, expr option) Rewriter.t_ext =
  let open Rewriter.Syntax in
  let rec find_existentials (expr : expr) : var_decl list =
    match expr with
    | Binder (Exists, var_decls, trgs, e, _) -> var_decls @ find_existentials e
    | Binder (_, var_decls, trgs, e, _) -> find_existentials e
    | App (_, exprs, _) -> List.concat_map exprs ~f:find_existentials
  in

  let subst_existentials (expr : expr) (subst_map : expr qual_ident_map) : expr =
    let rec elim_exists (expr : expr) subst_map : expr =
      match expr with
      | Binder (Exists, var_decls, trgs, e, _) ->
          let all_existentials_exist =
            List.for_all var_decls ~f:(fun var_decl ->
                Map.mem subst_map (QualIdent.from_ident var_decl.var_name))
          in

          if not all_existentials_exist then
            Error.internal_error (Expr.to_loc expr)
              "Expected all existentials to be matched up"
          else
            (* Below the binders enclosing it, whose variables a witness can mention. *)
            let own =
              Map.filter_keys subst_map ~f:(fun qi ->
                  List.exists var_decls ~f:(fun vd ->
                      QualIdent.equal qi (QualIdent.from_ident vd.var_name)))
            in
            Expr.alpha_renaming (elim_exists e subst_map) own
      | Binder (b, var_decls, trgs, e, expr_attr) ->
          let e = elim_exists e subst_map in
          Binder (b, var_decls, trgs, e, expr_attr)
      | App (constr, exprs, expr_attr) ->
          let exprs = List.map exprs ~f:(fun e -> elim_exists e subst_map) in
          begin match constr with
          | And -> Expr.mk_and ~loc:expr_attr.expr_loc exprs
          | Or -> Expr.mk_or ~loc:expr_attr.expr_loc exprs
          | _ -> App (constr, exprs, expr_attr)
          end
    in

    elim_exists expr subst_map
  in

  match stmt.stmt_desc with
  | Basic (Spec (Exhale, spec)) -> (
      let* prev_expr = Rewriter.current_user_state in
      let* () = Rewriter.set_user_state None in
      let* printers = Rewriter.current_printers in
      let* expand = Rewriter.current_type_expander in

      Logs.debug (fun m ->
          m
            "ResourceRewrites.rewriter_user_annot_elim_exists_from_exhales: prev_expr: \
             %a; exhale_expr: %a"
            (Util.Print.pr_option printers.pr_expr)
            prev_expr printers.pr_expr spec.spec_form);

      let exhale_expr = spec.spec_form in
      match prev_expr with
      | None -> Rewriter.return stmt
      | Some prev_expr -> (
          Logs.debug (fun m ->
              m
                "ResourceRewrites.rewriter_user_annot_elim_exists_from_exhales: \
                 prev_expr: %a; exhale_expr: %a"
                printers.pr_expr prev_expr printers.pr_expr exhale_expr);
          let existential_vars = find_existentials exhale_expr in

          match
            ExpressionMatching.match_up_expr ~expand ~printers spec.spec_form prev_expr
              existential_vars
          with
          | None -> Rewriter.return stmt
          | Some var_map ->
              let subst_map = Map.map var_map ~f:(fun (var_decl, expr) -> expr) in
              let subst_map =
                (Map.map_keys_exn (module QualIdent)) subst_map ~f:(fun ident ->
                    QualIdent.from_ident ident)
              in
              let spec_form = subst_existentials exhale_expr subst_map in

              let spec = { spec with spec_form } in

              Rewriter.return { stmt with stmt_desc = Basic (Spec (Exhale, spec)) }))
  | Basic (Spec (Assert, spec)) -> (
      let* prev_expr = Rewriter.current_user_state in

      let* () = Rewriter.set_user_state (Some spec.spec_form) in
      let* printers = Rewriter.current_printers in
      let* expand = Rewriter.current_type_expander in

      let assert_expr = spec.spec_form in
      match prev_expr with
      | None -> Rewriter.return stmt
      | Some prev_expr -> (
          Logs.debug (fun m ->
              m
                "ResourceRewrites.rewriter_user_annot_elim_exists_from_exhales (assert): \
                 prev_expr: %a; assert_expr: %a"
                printers.pr_expr prev_expr printers.pr_expr assert_expr);
          let existential_vars = find_existentials assert_expr in

          match
            ExpressionMatching.match_up_expr ~expand ~printers spec.spec_form prev_expr
              existential_vars
          with
          | None ->
              Logs.debug (fun m ->
                  m
                    "ResourceRewrites.rewriter_user_annot_elim_exists_from_exhales \
                     (assert): No match up");
              Rewriter.return stmt
          | Some var_map ->
              let subst_map = Map.map var_map ~f:(fun (var_decl, expr) -> expr) in
              let subst_map =
                (Map.map_keys_exn (module QualIdent)) subst_map ~f:(fun ident ->
                    QualIdent.from_ident ident)
              in
              let spec_form = subst_existentials assert_expr subst_map in

              Logs.debug (fun m ->
                  m
                    "ResourceRewrites.rewriter_user_annot_elim_exists_from_exhales \
                     (assert): spec_form: %a"
                    printers.pr_expr spec_form);

              let spec = { spec with spec_form } in

              Rewriter.return { stmt with stmt_desc = Basic (Spec (Assert, spec)) }))
  | Basic _ ->
      let* () = Rewriter.set_user_state None in
      Rewriter.return stmt
  | _ ->
      (* let* () = Rewriter.set_user_state None in *)
      Rewriter.Stmt.descend stmt ~f:rewriter_user_annot_elim_exists_from_exhales
