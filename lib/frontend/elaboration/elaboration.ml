open Base
open Ast
open Util

let rec rewrite_stmt_error_msg call_id (stmt : Stmt.t) : Stmt.t Rewriter.t =
  match stmt.stmt_desc with
  | Basic (Spec (((Assert | Exhale | Cut) as kind), spec)) ->
      let error =
        ( Error.Verification Error.Assertion,
          Expr.to_loc spec.spec_form,
          match kind with
          | Assert -> "This assertion may be violated"
          | Cut -> "The cut's assertion may not hold"
          | _ -> "This assertion may not hold: insufficient permissions" )
      in
      let spec_error = spec.spec_error @ [ Stmt.mk_const_spec_error error ] in
      Rewriter.return
        { stmt with stmt_desc = Basic (Spec (kind, { spec with spec_error })) }
  | Loop loop_desc ->
      let loop_contract =
        List.map loop_desc.loop_contract ~f:(fun spec ->
            let error callee loc =
              ( Error.Verification Error.Loop_invariant_entry,
                Expr.to_loc spec.spec_form,
                if Ident.(QualIdent.unqualify callee = call_id) then
                  "This loop invariant may not hold upon loop entry"
                else "This loop invariant may not be maintained" )
            in
            { spec with spec_error = [ error ] })
      in
      let stmt = { stmt with stmt_desc = Loop { loop_desc with loop_contract } } in
      Rewriter.Stmt.descend ~f:(rewrite_stmt_error_msg call_id) stmt
  | _ -> Rewriter.Stmt.descend ~f:(rewrite_stmt_error_msg call_id) stmt

(** [spec], of the callable [name], with the error [error], its primary one unless it has
    one: its errors so far may be only related locations, such as the member it is
    inherited from. *)
let with_primary_error ~name (spec : Stmt.spec) error =
  let related_only =
    List.for_all spec.spec_error ~f:(fun e ->
        match e (QualIdent.from_ident name) (Expr.to_loc spec.spec_form) with
        | Error.RelatedLoc, _, _ -> true
        | _ -> false)
  in
  {
    spec with
    spec_error =
      (if related_only then error :: spec.spec_error else spec.spec_error @ [ error ]);
  }

let rewrite_callable_error_msg (call : Callable.t) : Callable.t Rewriter.t =
  let open Rewriter.Syntax in
  let call_decl = call |> Callable.to_decl in
  let call_decl_postcond =
    List.map call_decl.call_decl_postcond ~f:(fun spec ->
        let error _ loc =
          ( Error.Verification Error.Postcondition,
            loc,
            "A postcondition may not hold at this return point" )
        in
        (*let error_rel =
          ( Error.RelatedLoc,
            spec.spec_form |> Expr.to_loc,
            "This is the postcondition that may not hold" )
        in*)
        with_primary_error ~name:call_decl.call_decl_name spec error)
  in
  let call_decl_precond =
    List.map call_decl.call_decl_precond ~f:(fun spec ->
        let error _ loc =
          ( Error.Verification Error.Precondition,
            loc,
            "A precondition may not hold for this call" )
        in
        (*let error_rel =
          ( Error.RelatedLoc,
            spec.spec_form |> Expr.to_loc,
            "This is the precondition that may not hold" )
        in*)
        with_primary_error ~name:call_decl.call_decl_name spec error)
  in
  let call_decl = { call_decl with call_decl_postcond; call_decl_precond } in
  let+ call_def =
    match call.call_def with
    | ProcDef { proc_body = Some stmt } ->
        let+ body = rewrite_stmt_error_msg call_decl.call_decl_name stmt in
        Callable.ProcDef { proc_body = Some body }
    | _ -> Rewriter.return call.call_def
  in
  Callable.{ call_decl; call_def }

(* Eliminate extension binders before substitution and free-variable analysis. *)
let rec normalize_expr_binders (expr : expr) =
  let open Rewriter.Syntax in
  let* normalized =
    match expr with
    | App (ExprExt ext, args, attr) ->
        let* hooks = Rewriter.current_ext_hooks in
        hooks.normalize_contract_expr_ext ext args attr
    | _ -> Rewriter.return None
  in
  match normalized with
  | Some expr -> normalize_expr_binders expr
  | None ->
      begin match expr with
      | App (constr, args, attr) ->
          let+ args = Rewriter.List.map args ~f:normalize_expr_binders in
          Expr.App (constr, args, attr)
      | Binder (binder, vars, triggers, body, attr) ->
          let+ body = normalize_expr_binders body
          and+ triggers =
            Rewriter.List.map triggers ~f:(Rewriter.List.map ~f:normalize_expr_binders)
          in
          Expr.Binder (binder, vars, triggers, body, attr)
      end

(* Replaces each application of an inline predicate by its body, which keeps its locations,
   so errors in it point at the definition. [seen] holds the inline predicates being
   expanded, so that one met again is recursive. *)
let rec rewrite_inline_preds_expr seen (expr : expr) : expr Rewriter.t =
  let open Rewriter.Syntax in
  match expr with
  | App (Var qual_ident, _, _) when Set.mem seen qual_ident ->
      Error.type_error (Expr.to_loc expr)
        (Printf.sprintf !"Inline predicate %{QualIdent} cannot be recursive" qual_ident)
  | App (Var qual_ident, args, _) -> begin
      let* symbol = Rewriter.find qual_ident in
      match Rewriter.Symbol.orig_symbol symbol with
      | CallDef
          {
            call_decl = { call_decl_kind = Pred; call_decl_is_inline = true; _ };
            call_def = FuncDef { func_body = Some _ };
          } ->
          let* symbol = Rewriter.Symbol.reify symbol in
          let pred_def =
            match symbol with
            | CallDef pred_def -> pred_def
            | _ ->
                Error.type_error (QualIdent.to_loc qual_ident)
                  (Printf.sprintf "Expected callable but found %s" (Symbol.kind symbol))
          in
          let pred_decl = pred_def.call_decl in
          let body =
            match pred_def.call_def with
            | FuncDef { func_body = Some body } -> body
            | _ -> assert false
          in
          let truncated_formal_args, dropped_formal_args =
            List.split_n
              (pred_decl.call_decl_formals @ pred_decl.call_decl_returns)
              (List.length args)
          in
          let loc = Expr.to_loc expr in
          let new_dropped_args =
            List.map dropped_formal_args ~f:(fun var_decl ->
                {
                  var_decl with
                  var_name = Ident.fresh loc var_decl.var_name.ident_name;
                  var_loc = loc;
                })
          in

          let new_dropped_args_exprs = List.map new_dropped_args ~f:Expr.from_var_decl in
          let* _ =
            Rewriter.List.map new_dropped_args ~f:(fun var ->
                Rewriter.introduce_symbol
                  (Module.VarDef
                     { var_decl = var; var_init = None; var_is_free = NotFree }))
          in

          let new_renaming_map =
            List.fold2_exn
              (truncated_formal_args @ dropped_formal_args)
              (args @ new_dropped_args_exprs)
              ~init:(Map.empty (module QualIdent))
              ~f:(fun map var_decl arg_expr ->
                Map.add_exn map
                  ~key:(QualIdent.from_ident var_decl.var_name)
                  ~data:arg_expr)
          in

          let* body = normalize_expr_binders body in
          let new_body =
            Expr.mk_binder ~loc:(Expr.to_loc body) ~typ:(Expr.to_type expr) Exists
              new_dropped_args
              (Expr.freshen_bound_vars (Expr.alpha_renaming body new_renaming_map))
          in
          rewrite_inline_preds_expr (Set.add seen qual_ident) new_body
      | _ -> Rewriter.Expr.descend expr ~f:(rewrite_inline_preds_expr seen)
    end
  | _ -> Rewriter.Expr.descend expr ~f:(rewrite_inline_preds_expr seen)

(* The applications of inline predicates in [expr], with their locations. *)
let inline_applications (expr : expr) =
  let open Rewriter.Syntax in
  let rec applications found (expr : expr) =
    match expr with
    | App (Var name, args, _) ->
        List.fold args ~init:((name, Expr.to_loc expr) :: found) ~f:applications
    | App (_, args, _) -> List.fold args ~init:found ~f:applications
    | Binder (_, _, _, body, _) -> applications found body
  in
  let+ inline =
    Rewriter.List.map
      (List.rev (applications [] expr))
      ~f:(fun (name, loc) ->
        let+ resolved = Rewriter.resolve_and_find_opt ~read_only:true name in
        match
          Option.map resolved ~f:(fun (_, symbol) -> Rewriter.Symbol.orig_symbol symbol)
        with
        | Some
            (CallDef
               {
                 call_decl = { call_decl_kind = Pred; call_decl_is_inline = true; _ };
                 call_def = FuncDef { func_body = Some _ };
               }) ->
            Some (name, loc)
        | _ -> None)
  in
  List.filter_opt inline

(* [spec] with a related location at each application of an inline predicate in it, whose
   expansion reports failures in the definition, unless its error is reported there. *)
let with_inline_uses (spec : Stmt.spec) =
  let open Rewriter.Syntax in
  match spec.spec_error with
  | [] -> Rewriter.return spec
  | primary :: _ ->
      let+ uses = inline_applications spec.spec_form in
      let errors =
        List.filter_map uses ~f:(fun (name, loc) ->
            (* A location independent of where the spec is checked is the spec's own. *)
            let _, reported, _ = primary name Loc.dummy in
            Option.some_if (not (Loc.equal reported loc))
            @@ Stmt.mk_const_spec_error
                 ( Error.RelatedLoc,
                   loc,
                   Printf.sprintf
                     !"This application of inline predicate %{Ident} may not hold"
                     (QualIdent.unqualify name) ))
      in
      { spec with spec_error = spec.spec_error @ errors }

(* [callable] with [with_inline_uses] applied to its contract and statements. *)
let rewrite_inline_uses (callable : Callable.t) =
  let open Rewriter.Syntax in
  let rec stmt (s : Stmt.t) =
    match s.stmt_desc with
    | Basic (Spec (kind, spec)) ->
        let+ spec = with_inline_uses spec in
        { s with stmt_desc = Basic (Spec (kind, spec)) }
    | _ -> Rewriter.Stmt.descend s ~f:stmt
  in
  let decl = callable.call_decl in
  let* call_decl_precond = Rewriter.List.map decl.call_decl_precond ~f:with_inline_uses in
  let* call_decl_postcond =
    Rewriter.List.map decl.call_decl_postcond ~f:with_inline_uses
  in
  Rewriter.Callable.rewrite_stmts ~f:stmt
    { callable with call_decl = { decl with call_decl_precond; call_decl_postcond } }

(* Exposes inline wrappers only when their bodies retain the pointwise encoding. *)
let rec pointwise_inline_body seen variable expr =
  let open Rewriter.Syntax in
  if ProgUtils.is_pointwise_body variable expr then Rewriter.return (Some expr)
  else
    match expr with
    | Expr.App (((And | Or | Not | Impl) as constr), args, attr) ->
        let+ args = Rewriter.List.map args ~f:(pointwise_inline_body seen variable) in
        Option.map (Option.all args) ~f:(fun args -> Expr.App (constr, args, attr))
    | Expr.App (Var name, (_ :: _ as args), _) when not (Set.mem seen name) ->
        let* body = Rewriter.inline_func_body name args in
        begin match body with
        | Some body -> pointwise_inline_body (Set.add seen name) variable body
        | None -> Rewriter.return None
        end
    | _ -> Rewriter.return None

let rec rewrite_compr_expr (expr : expr) : expr Rewriter.t =
  let open Rewriter.Syntax in
  let* expr =
    match expr with
    | Expr.Binder (Compr, [ variable ], triggers, body, attr) ->
        let+ expanded =
          pointwise_inline_body (Set.empty (module QualIdent)) variable.var_name body
        in
        Option.value_map expanded ~default:expr ~f:(fun body ->
            Expr.Binder (Compr, [ variable ], triggers, body, attr))
    | _ -> Rewriter.return expr
  in
  match expr with
  | Binder (Compr, [ v ], trgs, inner_expr, expr_attr)
    when ProgUtils.is_pointwise_body v.var_name inner_expr
         || ProgUtils.is_map_application v.var_name inner_expr ->
      (* Encoded with array map combinators instead, see [SmtLibAst.pr_term]. *)
      let+ inner_expr = rewrite_compr_expr inner_expr in
      Expr.Binder (Compr, [ v ], trgs, inner_expr, expr_attr)
  | Binder (Compr, v_l, trgs, inner_expr, _expr_attr) ->
      let* _ = Rewriter.add_locals v_l and* inner_expr = rewrite_compr_expr inner_expr in

      let compr_fn_ident = Ident.fresh_member (Expr.to_loc expr) "compr" in

      let free_vars = Expr.signature inner_expr in
      let free_vars =
        Map.filter_keys free_vars ~f:(fun qual_ident ->
            not
              (List.exists v_l ~f:(fun v_l ->
                   QualIdent.(QualIdent.from_ident v_l.var_name = qual_ident))))
      in

      let formal_var_decls, actual_arg_exprs =
        Map.fold free_vars ~init:([], []) ~f:(fun ~key ~data (formals, actuals) ->
            if QualIdent.is_qualified key then (formals, actuals)
            else
              ( {
                  Type.var_name = QualIdent.unqualify key;
                  var_loc = Expr.to_loc inner_expr;
                  var_type = data;
                  var_const = true;
                  var_ghost = false;
                  var_implicit = false;
                }
                :: formals,
                Expr.set_loc (Expr.mk_var ~typ:data key) (Expr.to_loc inner_expr)
                :: actuals ))
      in

      let ret_var_decl =
        {
          Type.var_name = Ident.fresh (Expr.to_loc expr) "ret";
          var_loc = Expr.to_loc expr;
          var_type = Expr.to_type expr;
          var_const = false;
          var_ghost = false;
          var_implicit = false;
        }
      in

      let ret_typ = Expr.to_type expr in

      let postcond =
        let spec_form =
          (* Type.is_map ret_typ *)
          let var_decl = List.hd_exn v_l in
          let lookup_expr =
            Expr.mk_app ~typ:(Type.map_codom ret_typ) MapLookUp
              [ Expr.from_var_decl ret_var_decl; Expr.from_var_decl var_decl ]
          in
          Expr.mk_binder ~typ:Type.bool ~trigs:[ [ lookup_expr ] ] Forall [ var_decl ]
            (Expr.mk_app ~typ:Type.bool Eq [ inner_expr; lookup_expr ])
        in

        Stmt.mk_spec spec_form
      in

      let call_decl =
        Callable.mk_call_decl ~kind:Func ~name:compr_fn_ident ~loc:(Expr.to_loc expr)
          ~formals:formal_var_decls ~returns:[ ret_var_decl ] ~postcond:[ postcond ]
          ~status:MachineFree ()
      in

      let* current_module_name = Rewriter.current_module_name in
      let compr_fn_qual_ident = QualIdent.append current_module_name compr_fn_ident in
      let compr_fn_def =
        Module.CallDef Callable.{ call_decl; call_def = FuncDef { func_body = None } }
      in

      let* () =
        Rewriter.Logs.debug (fun printers m ->
            m "Elaboration.rewrite_compr_expr: compr_fn: %a" printers.pr_symbol
              compr_fn_def)
      in

      let new_expr =
        Expr.mk_app ~typ:ret_typ ~loc:(Expr.to_loc expr) (Expr.Var compr_fn_qual_ident)
          actual_arg_exprs
      in

      (* TODO: Change Rewriter.introduce_symbol to Rewriter.introduce_typecheck_symbol *)
      let+ _ = Rewriter.introduce_symbol compr_fn_def in
      new_expr
  | _ -> Rewriter.Expr.descend expr ~f:rewrite_compr_expr

let rewrite_compr_modules (tbl : SymbolTbl.t) (m : Module.t) =
  Rewriter.eval (Rewriter.Module.rewrite_expressions ~f:rewrite_compr_expr m) tbl

(** Rewrites loops into recursive function calls. For example, if we have the following
    while loop:
    {[
      proc p() {
        ...
        while(c)
          inv i
        {
          x = y + z
        }
        ...
      }
    ]}

    Then we rewrite it into the following, by defining a recursive function:
    {[
      proc p() {
        ...
        x = p_loop(x, y, z);
        ...
      }

      proc p_loop(x1: Int, y1: Int, z1: Int)
        returns x2
        requires i[x1\x, y1\y, z1\z]
        ensures i[x2\x, y1\y, z1\z]
        ensures !c[x2\x, y1\y, z1\z]
      {
        x2 := x1

        if(c[x1\x, y1\y, z1\z]) {
          x1 := y1 + z1;

          x2 := p_loop(x1, y1, z1);
        } else {
        }

        return x2
      }
    ]} *)

let rec conjuncts acc = function
  | Expr.App (And, args, _) -> List.fold args ~init:acc ~f:conjuncts
  | e -> e :: acc

(* A pure assertion with several conjuncts as one assertion of each, with its location as
   a related one, so a failure points at the failing conjunct. *)
let rec split_assert_conjuncts (stmt : Stmt.t) : Stmt.t Rewriter.t =
  match stmt.stmt_desc with
  | Basic (Spec (Assert, spec))
    when Type.equal (Expr.to_type spec.spec_form |> Type.set_ghost false) Type.bool ->
      begin match List.rev (conjuncts [] spec.spec_form) with
      | [] | [ _ ] -> Rewriter.return stmt
      | parts ->
          let assert_part part =
            let related =
              Stmt.mk_const_spec_error
                (Error.RelatedLoc, Expr.to_loc part, "This assertion may not hold")
            in
            {
              stmt with
              stmt_desc =
                Basic
                  (Spec
                     ( Assert,
                       {
                         spec with
                         spec_form = part;
                         spec_error = spec.spec_error @ [ related ];
                       } ));
            }
          in
          Rewriter.return
            (Stmt.mk_block_stmt ~loc:stmt.stmt_loc (List.map parts ~f:assert_part))
      end
  | _ -> Rewriter.Stmt.descend stmt ~f:split_assert_conjuncts

(* The pure conjuncts of [callable]'s preconditions on parameters its body never assigns:
   they hold throughout the body, so its loops keep them. *)
let stable_preconditions (callable : Callable.t) : Stmt.spec list Rewriter.t =
  let open Rewriter.Syntax in
  let+ ext_hooks = Rewriter.current_ext_hooks in
  match callable.call_def with
  | ProcDef { proc_body = Some body } ->
      let modified =
        Stmt.make_stmt_local_vars_modified
          ~basic_stmt_ext_local_vars_modified:ext_hooks.basic_stmt_ext_local_vars_modified
          ~stmt_ext_local_vars_modified:ext_hooks.stmt_ext_local_vars_modified body
        |> Set.of_list (module Ident)
      in
      let formals =
        List.map callable.call_decl.call_decl_formals ~f:(fun (f : Type.var_decl) ->
            f.var_name)
        |> Set.of_list (module Ident)
        |> Fn.flip Set.diff modified
      in
      List.concat_map callable.call_decl.call_decl_precond ~f:(fun spec ->
          conjuncts [] spec.spec_form
          |> List.filter ~f:(fun e ->
              Type.equal (Expr.to_type e |> Type.set_ghost false) Type.bool
              && Set.is_subset (Expr.local_vars e) ~of_:formals)
          |> List.rev_map ~f:(fun e -> { spec with spec_form = e }))
  | ProcDef { proc_body = None } | FuncDef _ -> []

let rec rewrite_loops ?(stable = []) (enclosing : Callable.call_decl) (stmt : Stmt.t) :
    Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  match stmt.stmt_desc with
  | Loop loop ->
      let* loop_prebody = rewrite_loops ~stable enclosing loop.loop_prebody in
      let* loop_postbody = rewrite_loops ~stable enclosing loop.loop_postbody in
      let loop = { loop with loop_prebody; loop_postbody } in
      let loc = Stmt.to_loc stmt in
      let* () =
        Rewriter.Logs.debug (fun printers m ->
            m "Elaboration.rewrite_loops: loop: %a" printers.pr_stmt stmt)
      in

      let* ( loop_arg_var_decls,
             loop_arg_renaming_map,
             loop_arg_renaming_qual_ident_map,
             curr_loop_arg_var_decls ) =
        (* Local variables accessed from loop body become arguments for loop procedure *)
        let curr_loop_args =
          List.fold
            ~init:(Set.empty (module Ident))
            ~f:Set.union
            (Stmt.local_vars_accessed loop.loop_postbody
            :: Expr.local_vars loop.loop_test
            :: List.map ~f:(fun s -> Expr.local_vars s.spec_form) loop.loop_contract)
          |> Set.to_list
        in
        let+ curr_loop_arg_var_decls =
          (* Not the procedure of a nested loop, which the body calls unqualified. *)
          let+ var_decls =
            Rewriter.List.map curr_loop_args ~f:(fun var ->
                let name = QualIdent.from_ident var in
                let* symbol = Rewriter.find name in
                match Rewriter.Symbol.orig_symbol symbol with
                | VarDef _ ->
                    let+ decl = Rewriter.Symbol.reify_var_decl symbol in
                    Some decl
                | _ -> Rewriter.return None)
          in
          List.filter_opt var_decls
        in

        (* redefined loop_args for uniqueness *)
        let loop_arg_var_decls =
          List.map curr_loop_arg_var_decls ~f:(fun var_decl ->
              let new_var_name = Ident.fresh stmt.stmt_loc var_decl.var_name.ident_name in
              Logs.debug (fun m -> m "Loop old_var_name: %a" Ident.pr var_decl.var_name);
              Logs.debug (fun m -> m "Loop new_var_name: %a" Ident.pr new_var_name);
              let new_new_var_name =
                Ident.fresh stmt.stmt_loc var_decl.var_name.ident_name
              in
              Logs.debug (fun m ->
                  m "Loop new_new_var_name: %a" Ident.pr new_new_var_name);
              { var_decl with var_name = new_var_name }
              (* { var_decl with var_name = Ident.fresh stmt.stmt_loc var_decl.var_name.ident_name } *))
        in

        Logs.debug (fun m ->
            m "Loop curr_loop_arg_var_decls:\n %a"
              (Print.pr_list_comma Ident.pr)
              (List.map curr_loop_arg_var_decls ~f:(fun var_decl -> var_decl.var_name)));

        Logs.debug (fun m ->
            m "Loop loop_arg_var_decls:\n %a"
              (Print.pr_list_comma Ident.pr)
              (List.map loop_arg_var_decls ~f:(fun var_decl -> var_decl.var_name)));

        let loop_arg_renaming_map =
          List.fold2_exn curr_loop_arg_var_decls loop_arg_var_decls
            ~init:(Map.empty (module QualIdent))
            ~f:(fun map old_var_decl new_var_decl ->
              Map.add_exn map
                ~key:(QualIdent.from_ident old_var_decl.var_name)
                ~data:(Expr.from_var_decl new_var_decl))
        in

        let loop_arg_renaming_qual_ident_map =
          List.fold2_exn curr_loop_arg_var_decls loop_arg_var_decls
            ~init:(Map.empty (module QualIdent))
            ~f:(fun map old_var_decl new_var_decl ->
              Map.add_exn map
                ~key:(QualIdent.from_ident old_var_decl.var_name)
                ~data:(QualIdent.from_ident new_var_decl.var_name))
        in

        ( loop_arg_var_decls,
          loop_arg_renaming_map,
          loop_arg_renaming_qual_ident_map,
          curr_loop_arg_var_decls )
      in

      let* ( loop_ret_var_decls,
             loop_ret_renaming_map,
             curr_loop_ret_var_decls,
             loop_local_var_decls ) =
        (* Local variables modified from loop body become ret vals for loop procedure *)
        let* ext_hooks = Rewriter.current_ext_hooks in
        let curr_loop_rets =
          Stmt.make_stmt_local_vars_modified
            ~basic_stmt_ext_local_vars_modified:
              ext_hooks.basic_stmt_ext_local_vars_modified
            ~stmt_ext_local_vars_modified:ext_hooks.stmt_ext_local_vars_modified
            loop.loop_postbody
        in
        let* curr_loop_ret_var_decls =
          Rewriter.List.map curr_loop_rets ~f:(fun var ->
              let name = QualIdent.from_ident var in
              let* symbol = Rewriter.find name in
              Rewriter.Symbol.reify_var_decl symbol)
        in

        (* redefined loop_rets for uniqueness *)
        let loop_ret_var_decls =
          List.map curr_loop_ret_var_decls ~f:(fun var_decl ->
              {
                var_decl with
                var_name = Ident.fresh stmt.stmt_loc var_decl.var_name.ident_name;
              })
        in

        let loop_ret_renaming_map =
          List.fold2_exn curr_loop_ret_var_decls loop_ret_var_decls
            ~init:(Map.empty (module QualIdent))
            ~f:(fun map old_var_decl new_var_decl ->
              Map.add_exn map
                ~key:(QualIdent.from_ident old_var_decl.var_name)
                ~data:(Expr.from_var_decl new_var_decl))
        in

        let loop_local_vars = Stmt.stmt_local_vars_initialized loop.loop_postbody in
        let+ loop_local_var_decls =
          Rewriter.List.map loop_local_vars ~f:(fun var ->
              let name = QualIdent.from_ident var in
              let* symbol = Rewriter.find name in
              Rewriter.Symbol.reify_var_decl symbol)
        in

        ( loop_ret_var_decls,
          loop_ret_renaming_map,
          curr_loop_ret_var_decls,
          loop_local_var_decls )
      in

      (* A loop's synthesized callable is a [Lemma] iff the loop itself is in a
         ghost scope (which also covers a loop inside an enclosing [Lemma]).
         [Rewriter.enter]'s ghost-scope check looks only at the newly-entered
         callable's own kind, not the context it was introduced in, so a
         [Proc] synthesized from a loop inside ghost code would type-check
         with ghost-scope off and reject the ghost state the loop touches. *)
      let* loop_proc_name, is_ghost_scope =
        let* proc_name = Rewriter.current_scope_id in
        let+ is_ghost_scope = Rewriter.is_ghost_scope in
        ( Ident.fresh_member ~owned:false stmt.stmt_loc
            (proc_name.qual_base.ident_name ^ "_loop"),
          is_ghost_scope )
      in

      (* Create new map which replaces loop_arg vars with loop_ret vars, for post conditions *)
      let loop_post_vars_renaming_map =
        Map.fold loop_ret_renaming_map ~init:loop_arg_renaming_map
          ~f:(fun ~key ~data map -> Map.set map ~key ~data)
      in

      let* ext_hooks = Rewriter.current_ext_hooks in

      (* A loop may open whatever its enclosing callable's [opens] clause allows. *)
      let loop_bound =
        Option.map enclosing.call_decl_bound ~f:(fun clause ->
            {
              clause with
              bound_entries =
                List.map clause.bound_entries ~f:(fun (head, args) ->
                    ( head,
                      List.map args ~f:(fun arg ->
                          Expr.alpha_renaming arg loop_arg_renaming_map) ));
            })
      in

      let new_proc_decl =
        (* Those the invariants do not already state. *)
        let carried =
          let stated =
            List.concat_map loop.loop_contract ~f:(fun spec ->
                conjuncts [] spec.spec_form)
          in
          List.filter stable ~f:(fun (spec : Stmt.spec) ->
              Set.for_all (Expr.local_vars spec.spec_form) ~f:(fun var ->
                  Map.mem loop_arg_renaming_map (QualIdent.from_ident var))
              && not
                   (List.mem stated spec.spec_form ~equal:(fun e1 e2 ->
                        Expr.compare e1 e2 = 0)))
        in
        let loop_precond =
          List.map (carried @ loop.loop_contract) ~f:(fun spec ->
              {
                spec with
                spec_form = Expr.alpha_renaming spec.spec_form loop_arg_renaming_map;
              })
        in

        let loop_postcond =
          List.map loop.loop_contract ~f:(fun spec ->
              {
                spec with
                spec_form = Expr.alpha_renaming spec.spec_form loop_post_vars_renaming_map;
              })
        in

        (* Adding negation of loop_cond to postconditions *)
        let loop_postcond =
          loop_postcond
          @ [
              Stmt.mk_spec
                (Expr.mk_not ~loc:stmt.stmt_loc
                   (Expr.alpha_renaming loop.loop_test loop_post_vars_renaming_map));
            ]
        in

        (* Transfer the loop's own decreases (or other contract-extension) clauses onto
           the synthesized recursive procedure the same way loop_contract is transferred
           above: once here, the generic recursive-call instrumentation pass picks up
           [call_decl_contract_ext] uniformly, so loop termination checking needs no
           separate code path -- see WISHLIST.md, "decreases clauses", Phase 1.
           [rewrite_contract_ext_loop_transfer] applies the same substitution used for
           [loop_contract] above and lets an extension swap in loop-specific wording
           (e.g. via a payload built on [Stmt.spec], whose [spec_error] the extension
           can override) -- without this code needing to know what any [contract_ext]
           value means. *)
        let loop_contract_ext =
          List.map loop.loop_contract_ext
            ~f:
              (ext_hooks.rewrite_contract_ext_loop_transfer ~subst:(fun e ->
                   Expr.alpha_renaming e loop_arg_renaming_map))
        in

        Callable.mk_call_decl
          ~kind:(if is_ghost_scope then Lemma else Proc)
          ~name:loop_proc_name ~loc:stmt.stmt_loc ~formals:loop_arg_var_decls
          ~returns:loop_ret_var_decls ~locals:loop_local_var_decls ~precond:loop_precond
          ~postcond:loop_postcond ~contract_ext:loop_contract_ext ?bound:loop_bound
          ~is_loop:true ()
      in

      let* loop_body =
        let set_ret_vals_to_initial_args =
          List.map (Map.to_alist loop_ret_renaming_map) ~f:(fun (old_var, new_expr) ->
              Stmt.mk_assign ~loc
                [ new_expr |> Expr.to_qual_ident ]
                (Map.find_exn loop_arg_renaming_map old_var))
        in

        let recurse_call =
          let lhs_list =
            List.map loop_ret_var_decls ~f:(fun var_decl ->
                QualIdent.from_ident var_decl.var_name)
          in

          let args_list =
            List.map loop_arg_var_decls ~f:(fun var_decl -> Expr.from_var_decl var_decl)
          in

          (* At the end of the body, where the next iteration starts. *)
          Stmt.mk_call
            ~loc:(Loc.last_char loop.loop_postbody.stmt_loc)
            ~lhs:lhs_list
            (QualIdent.from_ident loop_proc_name)
            args_list ~is_spawn:false
        in

        (* TODO: Rename variables from curr_vars to loop_vars in loop body *)
        let* loop_body =
          Rewriter.Stmt.rewrite_qual_idents loop.loop_postbody ~f:(fun qual_ident ->
              Option.value
                (Map.find loop_arg_renaming_qual_ident_map qual_ident)
                ~default:qual_ident)
        in

        let cond_stmt =
          let test = Some (Expr.alpha_renaming loop.loop_test loop_arg_renaming_map) in
          let then_stmt = Stmt.mk_block_stmt ~loc [ loop_body; recurse_call ] in
          let else_stmt = Stmt.mk_skip ~loc in

          Stmt.mk_cond ~loc test then_stmt else_stmt
        in

        let ret_stmt =
          let ret_tuple =
            Expr.mk_tuple ~loc:stmt.stmt_loc
              (List.map loop_ret_var_decls ~f:(fun var_decl ->
                   Expr.from_var_decl var_decl))
          in

          Stmt.mk_return ~loc:stmt.stmt_loc ret_tuple
        in

        Rewriter.return
          (Stmt.mk_block_stmt ~loc:stmt.stmt_loc
             (set_ret_vals_to_initial_args @ [ cond_stmt; ret_stmt ]))
      in

      let loop_proc_symbol =
        let call_def =
          Callable.
            {
              call_decl = new_proc_decl;
              call_def = ProcDef { proc_body = Some loop_body };
            }
        in
        Module.CallDef call_def
      in

      let* () =
        Rewriter.Logs.debug (fun printers m ->
            m "Elaboration.rewrite_loops: Pre-typecheck loop_proc_symbol:\n %a"
              printers.pr_symbol loop_proc_symbol)
      in

      let* _ =
        Rewriter.introduce_typecheck_symbol ~loc:stmt.stmt_loc ~f:Typing.check_symbol
          loop_proc_symbol
      in

      let* curr_state = Rewriter.__get_state in

      (* Logs.debug (fun m ->
          let open Rewriter in
          m "Elaboration.rewrite_loops: Loop curr_scope:\n %a" QualIdent.pr
            curr_state.state_table.tbl_curr.scope_id); *)
      let new_stmt =
        let lhs_list =
          List.map curr_loop_ret_var_decls ~f:(fun var_decl ->
              QualIdent.from_ident var_decl.var_name)
        in
        let args_list =
          List.map curr_loop_arg_var_decls ~f:(fun var_decl ->
              Expr.from_var_decl var_decl)
        in

        (* Stmt.mk_call ~loc ~lhs:lhs_list
          (QualIdent.from_ident loop_proc_name)
          args_list ~is_spawn:false *)
        Stmt.mk_cond ~loc (Some loop.loop_test)
          (Stmt.mk_call ~loc ~lhs:lhs_list
             (QualIdent.from_ident loop_proc_name)
             args_list ~is_spawn:false)
          (Stmt.mk_skip ~loc)
      in

      let* () =
        Rewriter.Logs.debug (fun printers m ->
            m "Loop new_stmt:\n %a" printers.pr_stmt new_stmt)
      in
      Rewriter.return new_stmt
  | _ -> Rewriter.Stmt.descend stmt ~f:(rewrite_loops ~stable enclosing)

(** Runs once per [Proc]/[Lemma] callable, before [rewrite_contract_ext_calls] below
    visits any of its statements: delegates to [ext_hooks.rewrite_callable_entry] to
    (possibly) prepend statements at the top of the body -- e.g. ghost locals snapshotting
    a decreases measure's entry-time value, needed because the callable's own formals may
    be reassigned by the body before a recursive call is reached. General-purpose, not
    tied to [contract_ext] at all (see [ExtApi.Ext.rewrite_callable_entry]'s doc comment),
    so this runs unconditionally for every [Proc]/[Lemma] rather than gating on
    [call_decl_contract_ext]; it's up to each extension's own implementation to decide
    whether it has anything to do for a given callable, and the default is to prepend
    nothing. *)
let rewrite_callable_entries (callable : Callable.t) : Callable.t Rewriter.t =
  let open Rewriter.Syntax in
  match (callable.call_decl.call_decl_kind, callable.call_def) with
  | (Proc | Lemma), ProcDef { proc_body = Some body } -> (
      let* ext_hooks = Rewriter.current_ext_hooks in
      let+ prepend_stmts = ext_hooks.rewrite_callable_entry callable.call_decl in
      match prepend_stmts with
      | [] -> callable
      | _ ->
          (* At the body's location: its end is where the callable returns. *)
          let new_body =
            Stmt.mk_block_stmt ~loc:body.stmt_loc (prepend_stmts @ [ body ])
          in
          { callable with call_def = ProcDef { proc_body = Some new_body } })
  | _ -> Rewriter.return callable

type scc_map = {
  sccs : QualIdent.t list list;
  scc_id_of : int qual_ident_map;
  self_loops : QualIdentSet.t;  (** vertices with an edge to themselves *)
}
(** The module's call graph, decomposed into strongly-connected components, computed once
    per module (see [build_scc_map]) right after [rewrite_loops] so synthesized
    tail-recursive loop-procs are graph vertices too. [sccs] is every component (in
    [CallGraph.Graph.topsort] order); [scc_id_of] maps each vertex to its component's
    index into [sccs], for a cheap "are these two in the same recursive group" check
    ([same_scc] below). A self-recursive callable with no other mutual dependencies is
    exactly a singleton component with a self-loop -- [CallGraph.Graph.topsort] doesn't
    merge it with anything else, so this subsumes Phase 1's plain self-recursion check as
    the size-1 case, with no special-casing needed. *)

let build_scc_map ~ext_hooks (tbl : SymbolTbl.t) (m : Module.t) : scc_map =
  let g = CallGraph.termination_calls ~ext_hooks tbl m in
  let sccs = CallGraph.Graph.topsort g in
  let scc_id_of =
    List.concat_mapi sccs ~f:(fun i members -> List.map members ~f:(fun v -> (v, i)))
    |> Map.of_alist_exn (module QualIdent)
  in
  let self_loops =
    Set.filter (CallGraph.Graph.vertices g) ~f:(fun v ->
        Set.mem (CallGraph.Graph.succs g v) v)
  in
  { sccs; scc_id_of; self_loops }

let same_scc (sm : scc_map) (a : QualIdent.t) (b : QualIdent.t) : bool =
  match (Map.find sm.scc_id_of a, Map.find sm.scc_id_of b) with
  | Some ia, Some ib -> Int.equal ia ib
  | _ -> false

(** Runs once per module, after [build_scc_map] and before any per-callable pass below,
    for every strongly-connected component that's actually recursive -- a self-loop
    singleton, or any >1-member (mutually-recursive) group -- delegating to
    [ext_hooks.check_contract_ext_group_compatible] with the resolved [call_decl]s. Core
    doesn't know what "compatible" means for any given [contract_ext]; it only knows this
    component is recursive, which is exactly the shape a whole-group check (as opposed to
    [type_check_contract_ext]'s single-callable view) needs -- [DecreasesExt] uses it both
    for its cross-member mixed-coverage/arity/instance checks (which no-op harmlessly when
    there's only one resolved member, so a self-loop singleton costs it nothing extra to
    handle) and, under `--strict`, for its missing-`decreases` diagnostic (self- or
    mutually-recursive alike -- see [rewrite_loops], which gives a loop's synthesized
    tail-recursive callable the same kind as whatever callable the loop came from, so a
    loop is just another self-recursive vertex here, no separate handling needed). Members
    rooted in the standard library (core or extension-supplied) are dropped before
    resolution -- diagnosing library internals isn't this hook's job, and library
    declarations don't have a real path on disk for [Loc.context] to print an excerpt
    from. Each lookup uses [SymbolTbl.goto] against the plain (non-monadic) [tbl] snapshot
    the SCC map was built from, then a throwaway, non-state-updating [Rewriter.eval] --
    exactly how [Dependencies.analyze]'s [inst_dependencies] (lib/backend/dependencies.ml)
    already resolves arbitrary graph-vertex idents found outside the scope that's
    "current" in the ambient traversal, since [Rewriter.find] resolves names relative to
    whatever scope is current, not as absolute paths. *)
let check_contract_ext_group_compatibility (tbl : SymbolTbl.t) (sm : scc_map) :
    unit Rewriter.t =
  let open Rewriter.Syntax in
  let resolve_call_decls members =
    List.filter_map members ~f:(fun qid ->
        (* `--strict` diagnostics never fire inside the standard library. *)
        if Predefs.is_library_qual_ident qid then None
        else
          let tbl1 = SymbolTbl.goto qid tbl in
          let lookup =
            let* symbol = Rewriter.find qid in
            match Rewriter.Symbol.orig_symbol symbol with
            | Module.CallDef _ ->
                let+ decl = Rewriter.Symbol.reify_callable_decl symbol in
                Some decl
            | _ -> Rewriter.return None
          in
          let _, decl = Rewriter.eval ~update:false lookup tbl1 in
          decl)
  in
  Rewriter.List.iter sm.sccs ~f:(fun members ->
      let is_recursive =
        match members with
        | [] -> false
        | [ qid ] -> Set.mem sm.self_loops qid
        | _ -> true
      in
      if not is_recursive then Rewriter.return ()
      else
        match resolve_call_decls members with
        | [] -> Rewriter.return ()
        | call_decls ->
            let* ext_hooks = Rewriter.current_ext_hooks in
            ext_hooks.check_contract_ext_group_compatible call_decls)

(* Bind omitted arguments before extensions check recursive calls. The completed call
   then uses the same witnesses when lowering exhales its precondition. *)
let rec rewrite_contract_ext_call_args (sm : scc_map) (stmt : Stmt.t) : Stmt.t Rewriter.t
    =
  let open Rewriter.Syntax in
  match stmt.stmt_desc with
  | Basic (Call call_desc) ->
      let* caller = Rewriter.current_scope_id in
      let* callee, symbol = Rewriter.resolve_and_find call_desc.call_name in
      if not (same_scc sm caller callee) then Rewriter.return stmt
      else
        let* decl = Rewriter.Symbol.reify_callable_decl symbol in
        let omitted = Callable.omitted_formals decl call_desc in
        if List.is_empty decl.call_decl_contract_ext || List.is_empty omitted then
          Rewriter.return stmt
        else
          let loc = Stmt.to_loc stmt in
          let* witnesses =
            Rewriter.List.map omitted ~f:(fun var ->
                let var =
                  {
                    var with
                    Type.var_name = Ident.fresh loc var.var_name.ident_name;
                    var_loc = loc;
                    var_implicit = false;
                  }
                in
                let+ () =
                  Rewriter.introduce_symbol
                    (Module.VarDef
                       { var_decl = var; var_init = None; var_is_free = NotFree })
                in
                var)
          in
          let completed =
            Callable.fill_implicit_args decl call_desc ~fill:(fun formal ->
                List.zip_exn omitted witnesses
                |> List.find_map ~f:(fun ((omitted : Type.var_decl), witness) ->
                    Option.some_if
                      (Ident.equal omitted.var_name formal.Type.var_name)
                      (Expr.from_var_decl witness)))
          in
          let subst =
            Callable.call_arguments decl completed
            |> List.map ~f:(fun (var, arg) ->
                (QualIdent.from_ident var.Type.var_name, arg))
            |> Map.of_alist_exn (module QualIdent)
          in
          let spec_error =
            List.find_map decl.call_decl_precond ~f:(fun spec ->
                if List.is_empty spec.Stmt.spec_error then None else Some spec.spec_error)
            |> Option.value ~default:[]
          in
          let precondition =
            List.map decl.call_decl_precond ~f:(fun spec ->
                Expr.alpha_renaming spec.Stmt.spec_form subst)
            |> Expr.mk_and ~loc |> Stmt.mk_spec ~spec_error
          in
          let bind =
            Stmt.mk_bind ~loc
              (List.map witnesses ~f:(fun var -> QualIdent.from_ident var.Type.var_name))
              precondition
          in
          Rewriter.return
            (Stmt.mk_block_stmt ~loc
               [ bind; { stmt with stmt_desc = Basic (Call completed) } ])
  | _ ->
      Rewriter.Stmt.rewrite_expressions_top ~f:Rewriter.return
        ~c:(rewrite_contract_ext_call_args sm)
        stmt

(** For every call in a [Proc]/[Lemma] body whose *callee* has a non-empty
    [call_decl_contract_ext], delegates to [ext_hooks.rewrite_contract_ext_call] to
    (possibly) insert statements (e.g. a decreases progress-check assert) immediately
    before the call. Core code here doesn't know what [call_decl_contract_ext] means -- it
    only knows that any non-empty payload means some extension may want to instrument this
    call site; the per-call [call_decl_contract_ext <> []] check keeps this a no-op
    (beyond one symbol lookup) for the overwhelming majority of calls, whose callee has no
    contract-extension clauses at all.

    Note this is *not* restricted to self-recursive calls: any call to any callable
    carrying a contract-extension clause is offered to the hook, caller and callee
    identity included, along with whether they lie in the same strongly-connected
    component of [sm] (self- or mutually-recursive alike), so an extension can filter down
    to whatever notion of "recursive"/"relevant" it needs (e.g. [DecreasesExt] only acts
    when that's [true]) without core needing to know what that notion is. This also means
    a future contract extension whose calls don't need to be recursive at all -- e.g.
    something that must hold at *every* call to a given callable -- doesn't need a
    different pass.

    Since [rewrite_loops] (which runs immediately before this pass -- see
    [elaborate_phase_1]) has already turned every loop into a self-recursive tail proc and
    transferred its [loop_contract_ext] onto that proc's [call_decl_contract_ext], loop
    termination checking falls out of this same pass with no separate code path. *)
let rec rewrite_contract_ext_calls (sm : scc_map) (caller_call_decl : Callable.call_decl)
    (stmt : Stmt.t) : Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  match stmt.stmt_desc with
  | Basic (Call call_desc) -> (
      let loc = Stmt.to_loc stmt in
      let* callee_qual_ident, symbol = Rewriter.resolve_and_find call_desc.call_name in
      let* callee_call_decl = Rewriter.Symbol.reify_callable_decl symbol in
      if List.is_empty callee_call_decl.call_decl_contract_ext then Rewriter.return stmt
      else
        let* caller_qual_ident = Rewriter.current_scope_id in
        let* ext_hooks = Rewriter.current_ext_hooks in
        let same_scc_here = same_scc sm caller_qual_ident callee_qual_ident in
        let+ extra_stmts =
          ext_hooks.rewrite_contract_ext_call caller_call_decl callee_call_decl
            same_scc_here
            (Option.value
               (Callable.complete_args callee_call_decl call_desc)
               ~default:call_desc.call_args)
            loc
        in
        match extra_stmts with
        | [] -> stmt
        | _ -> Stmt.mk_block_stmt ~loc (extra_stmts @ [ stmt ]))
  | _ ->
      Rewriter.Stmt.rewrite_expressions_top ~f:Rewriter.return
        ~c:(rewrite_contract_ext_calls sm caller_call_decl)
        stmt

let rewrite_atomic_callable_token (c : Callable.t) : Callable.t Rewriter.t =
  let open Rewriter.Syntax in
  match c.call_def with
  | ProcDef proc -> (
      match proc.proc_body with
      | None -> Rewriter.return c
      | Some body ->
          let loc = Stmt.to_loc body in
          let* curr_proc_name = Rewriter.current_scope_id in
          if not (Callable.is_atomic c.call_decl) then Rewriter.return c
          else
            let atomic_token_var =
              {
                Type.var_name =
                  ProgUtils.callable_au_token_ident ~loc c.call_decl.call_decl_name;
                var_loc = loc;
                var_type = Type.atomic_token curr_proc_name;
                var_const = false;
                var_ghost = true;
                var_implicit = false;
              }
            in

            let* _ =
              Rewriter.introduce_symbol
                (Module.VarDef
                   { var_decl = atomic_token_var; var_init = None; var_is_free = NotFree })
            in
            let committed (formal : Type.var_decl) =
              {
                formal with
                var_name = ProgUtils.au_committed_ident ~loc formal.var_name;
                var_loc = loc;
                var_implicit = false;
                var_ghost = true;
              }
            in
            let* () =
              Rewriter.List.iter (ProgUtils.committed_implicits c.call_decl)
                ~f:(fun formal ->
                  Rewriter.introduce_symbol
                    (Module.VarDef
                       {
                         var_decl = committed formal;
                         var_init = None;
                         var_is_free = NotFree;
                       }))
            in

            Rewriter.return c)
  | FuncDef func -> Rewriter.return c

(** For every [func] with a body and a non-empty [ensures] clause, synthesizes a companion
    "auto lemma" that proves the func satisfies its own postcondition, and whose body
    structurally mirrors the func's body expression: wherever the body branches on a
    condition (the [?:] ternary), the lemma's body has a matching if/else statement; and
    wherever the body calls another func that itself has such a companion lemma (including
    calling itself, or a mutually-recursive sibling func), the lemma's body invokes that
    other func's companion lemma at the same (guarded) position with the same arguments.
    Being an auto lemma, once its body is verified (which, since it is an ordinary
    recursive/mutually-recursive lemma call, is checked via the standard call-rule --
    providing the induction hypothesis needed for the recursive case) its postcondition
    becomes globally available, which is exactly the fact the func's own (otherwise
    unprovable for recursive funcs) contract needs. The original func is left untouched;
    the verification of its contract in the back-end relies solely on this generated lemma
    (see [rewrite_callable_pre_post_conds] / [Callable.call_decl_status] handling for that
    func). *)
let rec rewrite_add_func_contract_lemmas (sm : scc_map) (m : Module.t) :
    Module.t Rewriter.t =
  let open Rewriter.Syntax in
  let* _ = Rewriter.enter_module m in

  let* mod_def =
    Rewriter.List.map m.mod_def ~f:(function
      | Module.SymbolDef (ModDef mod_def) ->
          let+ mod_def = rewrite_add_func_contract_lemmas sm mod_def in
          Module.SymbolDef (Module.ModDef mod_def)
      | instr -> Rewriter.return instr)
  in
  let m = { m with mod_def } in

  (* A func needs this pass's scaffolding either to prove its own postcondition (the
     pass's original purpose) or -- even with no postcondition at all -- to give a
     contract extension (e.g. `decreases`) a lemma body to instrument, since a func's
     own body is a pure expression with no call site of its own. Without the second
     disjunct, a func with e.g. a `decreases` clause but no `ensures` clause would
     never get a companion lemma, so its self-recursive calls would never be walked by
     [gen_stmts] below, silently skipping the contract-extension check entirely.
     A free func (e.g. from the standard library) gets one only for its postcondition,
     as an unproven axiom: otherwise that postcondition would never be assumed. *)
  let eligible =
    List.filter_map m.mod_def ~f:(function
      | Module.SymbolDef
          (CallDef
             ({ call_decl; call_def = FuncDef { func_body = Some body } } : Callable.t))
        when Poly.(call_decl.call_decl_kind = Func)
             && ((not (List.is_empty call_decl.call_decl_postcond))
                || (not (List.is_empty call_decl.call_decl_contract_ext))
                   && not (is_free call_decl.call_decl_status)) ->
          Some (call_decl, body)
      | _ -> None)
  in

  match eligible with
  | [] -> Rewriter.exit_module m
  | _ ->
      let contract_lemma_ident (func_name : Ident.t) : Ident.t =
        Ident.make Loc.dummy ("$" ^ Ident.to_string func_name ^ "_contract") 0
      in

      let* module_qual_ident = Rewriter.current_module_name in

      let* eligible_tbl =
        Rewriter.List.fold_left eligible
          ~init:(Map.empty (module QualIdent))
          ~f:(fun acc (call_decl, _) ->
            let+ func_qual_ident =
              Rewriter.resolve (QualIdent.from_ident call_decl.call_decl_name)
            in
            Map.set acc ~key:func_qual_ident ~data:call_decl)
      in

      (* [current_call_decl] is the func whose companion lemma body is being generated
         (i.e. the "caller"); [callee_decl] is whichever eligible func the call
         resolves to (itself, for self-recursion, or a sibling func also eligible for
         this pass). Delegating to [ext_hooks.rewrite_contract_ext_call] here is how a
         `decreases` clause on a func gets its progress check inserted, piggybacking on
         this auto-lemma mechanism exactly as func bodies have no call-site of their
         own to instrument directly (see WISHLIST.md, "decreases clauses", Phase 1) --
         note this is called for *every* eligible-func call, not just self-recursive
         ones (mirroring [rewrite_contract_ext_calls] above); it's up to the hook
         itself to decide whether caller and callee identity matter to it. *)
      let gen_stmts (current_call_decl : Callable.call_decl) (e : expr) :
          Stmt.t list Rewriter.t =
        let* current_qual_ident =
          Rewriter.resolve (QualIdent.from_ident current_call_decl.call_decl_name)
        in
        let rec go (acc : Stmt.t list) (e : expr) : Stmt.t list Rewriter.t =
          match e with
          | App (Ite, [ cond; e1; e2 ], _) ->
              let* acc = go acc cond in
              let* then_stmts = go [] e1 in
              let+ else_stmts = go [] e2 in
              Stmt.mk_cond ~loc:(Expr.to_loc e) (Some cond)
                (Stmt.mk_block_stmt ~loc:(Expr.to_loc e1) (List.rev then_stmts))
                (Stmt.mk_block_stmt ~loc:(Expr.to_loc e2) (List.rev else_stmts))
              :: acc
          | App (Var callee, args, _) -> (
              let* acc = Rewriter.List.fold_left args ~init:acc ~f:go in
              match Map.find eligible_tbl callee with
              | None -> Rewriter.return acc
              | Some callee_decl ->
                  let lemma_qual_ident =
                    QualIdent.append module_qual_ident
                      (contract_lemma_ident callee_decl.call_decl_name)
                  in
                  let lemma_call =
                    Stmt.mk_call ~loc:(Expr.to_loc e) ~lhs:[] lemma_qual_ident args
                      ~is_spawn:false
                  in
                  let* ext_hooks = Rewriter.current_ext_hooks in
                  let same_scc_here = same_scc sm current_qual_ident callee in
                  let+ progress_checks =
                    ext_hooks.rewrite_contract_ext_call current_call_decl callee_decl
                      same_scc_here args (Expr.to_loc e)
                  in
                  lemma_call
                  :: List.fold progress_checks ~init:acc ~f:(fun acc s -> s :: acc))
          | App (_, args, _) -> Rewriter.List.fold_left args ~init:acc ~f:go
          | Binder _ -> Rewriter.return acc
        in
        let+ stmts = go [] e in
        List.rev stmts
      in

      let* lemma_symbols =
        Rewriter.List.map eligible ~f:(fun (call_decl, body) ->
            let lemma_ident = contract_lemma_ident call_decl.call_decl_name in

            let fn_call_expr =
              Expr.mk_app ~loc:call_decl.call_decl_loc
                ~typ:(Callable.return_type call_decl)
                (Var (QualIdent.from_ident call_decl.call_decl_name))
                (List.map call_decl.call_decl_formals ~f:Expr.from_var_decl)
            in

            let ret_subst_map =
              match call_decl.call_decl_returns with
              | [ r ] ->
                  Map.singleton
                    (module QualIdent)
                    (QualIdent.from_ident r.var_name)
                    fn_call_expr
              | rs ->
                  List.foldi rs
                    ~init:(Map.empty (module QualIdent))
                    ~f:(fun i acc r ->
                      Map.set acc
                        ~key:(QualIdent.from_ident r.var_name)
                        ~data:(Expr.mk_tuple_lookup fn_call_expr i))
            in

            (* Encode the func's own requires clauses as the antecedent of a single implication,
               rather than as actual requires clauses on the lemma: this way, the lemma is
               unconditionally callable (no precondition to discharge at each call site,
               including the recursive ones), and the induction hypothesis obtained from a
               recursive/mutually-recursive call is itself the implication `pre(args) ==>
               post(args, callee(args))`. *)
            let pre_conj =
              Expr.mk_and
                (List.map call_decl.call_decl_precond ~f:(fun pre -> pre.spec_form))
            in
            let post_conj =
              Expr.mk_and
                (List.map call_decl.call_decl_postcond ~f:(fun post ->
                     Expr.alpha_renaming post.spec_form ret_subst_map))
            in
            let postcond_error _ loc =
              ( Error.Verification Error.Postcondition,
                loc,
                "The postcondition of "
                ^ Ident.to_string call_decl.call_decl_name
                ^ " may not hold" )
            in
            (* Triggered by the call of the func. *)
            let lemma_postconds =
              if List.is_empty call_decl.call_decl_postcond then []
              else
                [
                  {
                    (Stmt.mk_spec ~spec_error:[ postcond_error ]
                       (Expr.mk_impl pre_conj post_conj))
                    with
                    spec_trigs = [ [ fn_call_expr ] ];
                  };
                ]
            in

            let lemma_call_decl =
              Callable.mk_call_decl ~kind:Lemma ~name:lemma_ident
                ~loc:call_decl.call_decl_loc ~formals:call_decl.call_decl_formals
                ~postcond:lemma_postconds ~status:call_decl.call_decl_status ~is_auto:true
                ()
            in

            (* A free func's contract is trusted, so its lemma is an axiom. *)
            let+ proc_body =
              if is_free call_decl.call_decl_status then Rewriter.return None
              else
                let+ lemma_body_stmts = gen_stmts call_decl body in
                Some (Stmt.mk_block_stmt ~loc:call_decl.call_decl_loc lemma_body_stmts)
            in

            Module.CallDef
              Callable.{ call_decl = lemma_call_decl; call_def = ProcDef { proc_body } })
      in

      let* _ =
        Rewriter.introduce_typecheck_symbols ~loc:m.mod_decl.mod_decl_loc
          ~f:Typing.check_symbol lemma_symbols
      in

      Rewriter.exit_module m

let print_intermediate_state m log_file_name : unit =
  let front_end_out_chan = Stdio.Out_channel.create log_file_name in

  let formatter_out_chan = Stdlib.Format.formatter_of_out_channel front_end_out_chan in

  Stdlib.Format.fprintf formatter_out_chan "%a\n %!" Ast.Module.pr m

let rec elaborate_phase_1 (m : Module.t) : (Module.t * scc_map) Rewriter.t =
  let open Rewriter.Syntax in
  Logs.debug (fun m -> m "Elaboration.elaborate_phase_1: Starting elaboration");

  Logs.debug (fun m1 ->
      m1 "Elaboration.elaborate_phase_1: Starting rewrite_callable_error_msg on module %a"
        Ident.pr m.mod_decl.mod_decl_name);
  let* m = Rewriter.Module.rewrite_callables ~f:rewrite_callable_error_msg m in

  let* m = Rewriter.Module.rewrite_expressions ~f:normalize_expr_binders m in

  Logs.debug (fun m1 ->
      m1 "Elaboration.elaborate_phase_1: Starting rewrite_compr_expr on module %a"
        Ident.pr m.mod_decl.mod_decl_name);
  let* m = Rewriter.Module.rewrite_expressions ~f:rewrite_compr_expr m in

  Logs.debug (fun m1 ->
      m1 "Elaboration.elaborate_phase_1: Starting rewrite_loops on module %a" Ident.pr
        m.mod_decl.mod_decl_name);
  let* m =
    Rewriter.Module.rewrite_callables
      ~f:(fun callable ->
        let* stable = stable_preconditions callable in
        Rewriter.Callable.rewrite_stmts
          ~f:(rewrite_loops ~stable callable.call_decl)
          callable)
      m
  in

  Logs.debug (fun m1 ->
      m1 "Elaboration.elaborate_phase_1: Starting rewrite_inline_preds_expr on module %a"
        Ident.pr m.mod_decl.mod_decl_name);
  let* m = Rewriter.Module.rewrite_callables ~f:rewrite_inline_uses m in
  let* m =
    Rewriter.Module.rewrite_expressions
      ~f:(rewrite_inline_preds_expr (Set.empty (module QualIdent)))
      m
  in
  let* m = Rewriter.Module.rewrite_stmts ~f:split_assert_conjuncts m in

  Logs.debug (fun m1 ->
      m1 "Elaboration.elaborate_phase_1: Computing call-graph SCCs on module %a" Ident.pr
        m.mod_decl.mod_decl_name);
  (* Computed after loop rewrites and inline-predicate expansion, so loop
     recursion and calls through predicate macros are visible; threaded explicitly (not via
     [Rewriter]'s monadic state) all the way to [rewrite_add_func_contract_lemmas], since
     that runs as a separate [Rewriter.eval] call in [elaborate_module] and monadic
     state does not survive across those. *)
  let* tbl_for_calls = Rewriter.get_table in
  let* ext_hooks = Rewriter.current_ext_hooks in
  let scc_map = build_scc_map ~ext_hooks tbl_for_calls m in
  let* () = check_contract_ext_group_compatibility tbl_for_calls scc_map in

  let* m = Rewriter.Module.rewrite_stmts ~f:(rewrite_contract_ext_call_args scc_map) m in
  let* ext_hooks = Rewriter.current_ext_hooks in
  let* m = ext_hooks.rewrite_module ~same_scc:(same_scc scc_map) m in

  Logs.debug (fun m1 ->
      m1 "Elaboration.elaborate_phase_1: Starting rewrite_callable_entries on module %a"
        Ident.pr m.mod_decl.mod_decl_name);
  let* m = Rewriter.Module.rewrite_callables ~f:rewrite_callable_entries m in

  Logs.debug (fun m1 ->
      m1 "Elaboration.elaborate_phase_1: Starting rewrite_contract_ext_calls on module %a"
        Ident.pr m.mod_decl.mod_decl_name);
  let* m =
    Rewriter.Module.rewrite_callables
      ~f:(fun callable ->
        Rewriter.Callable.rewrite_stmts
          ~f:(rewrite_contract_ext_calls scc_map callable.call_decl)
          callable)
      m
  in

  Rewriter.return (m, scc_map)

let elaborate_phase_2 (m : Module.t) : Module.t Rewriter.t =
  let open Rewriter.Syntax in
  Logs.debug (fun m1 ->
      m1
        "Elaboration.elaborate_phase_2: Starting rewrite_atomic_callable_token on module \
         %a"
        Ident.pr m.mod_decl.mod_decl_name);
  let* m = Rewriter.Module.rewrite_callables ~f:rewrite_atomic_callable_token m in

  Logs.debug (fun m1 ->
      m1 "Elaboration.elaborate_phase_2: Starting rewrite_atomicity_analysis on module %a"
        Ident.pr m.mod_decl.mod_decl_name);
  let* collected = NamespaceClosure.collect m in
  let* draft = NamespaceClosure.close collected in
  let* m = NamespaceClosure.freeze draft collected.program in
  let* m, obligations = NamespaceRealization.validate ~draft m in
  if List.is_empty obligations then Rewriter.return m
  else
    let* () = Rewriter.enter_module m in
    let* lemmas =
      Rewriter.List.map obligations ~f:NamespaceRealization.obligation_lemma
    in
    let* _ =
      Rewriter.introduce_typecheck_symbols ~loc:m.mod_decl.mod_decl_loc
        ~f:Typing.check_symbol lemmas
    in
    Rewriter.exit_module m

let rewrites_type_ext (m : Module.t) : Module.t Rewriter.t =
  Logs.debug (fun m1 ->
      m1 "Elaboration.rewrites_expr_ext: Starting rewrites_type_ext on module %a" Ident.pr
        m.mod_decl.mod_decl_name);

  let open Rewriter.Syntax in
  let rec rewrite_type_ext (type_expr : type_expr) : type_expr Rewriter.t =
    match type_expr with
    | App (TypeExt type_ext, args, _) ->
        let* args = Rewriter.List.map args ~f:rewrite_type_ext in
        let* ext_hooks = Rewriter.current_ext_hooks in
        ext_hooks.rewrite_type_ext type_ext args (Type.to_loc type_expr)
    | _ -> Rewriter.Type.descend type_expr ~f:rewrite_type_ext
  in
  let* m = Rewriter.Module.rewrite_types ~f:rewrite_type_ext m in

  Rewriter.return m

let rewrites_expr_ext (m : Module.t) : Module.t Rewriter.t =
  let open Rewriter.Syntax in
  let rec rewrite_expr_ext (expr : expr) : expr Rewriter.t =
    match expr with
    | App (ExprExt expr_ext, args, expr_attr) ->
        let* args = Rewriter.List.map args ~f:rewrite_expr_ext in
        let* ext_hooks = Rewriter.current_ext_hooks in
        ext_hooks.rewrite_expr_ext expr_ext args expr_attr
    | _ -> Rewriter.Expr.descend expr ~f:rewrite_expr_ext
  in

  Logs.debug (fun m1 ->
      m1 "Elaboration.rewrites_expr_ext: Starting rewrites_expr_ext on module %a" Ident.pr
        m.mod_decl.mod_decl_name);

  let* m = Rewriter.Module.rewrite_expressions ~f:rewrite_expr_ext m in

  Rewriter.return m

let rewrites_stmt_ext (m : Module.t) : Module.t Rewriter.t =
  Logs.debug (fun m1 ->
      m1 "Elaboration.rewrites_stmt_ext: Starting rewrites_stmt_ext on module %a" Ident.pr
        m.mod_decl.mod_decl_name);

  let open Rewriter.Syntax in
  let rec rewrite_stmt_ext (stmt : Stmt.t) : Stmt.t Rewriter.t =
    match stmt.stmt_desc with
    | Basic (BasicStmtExt (stmt_ext, args)) ->
        let* ext_hooks = Rewriter.current_ext_hooks in
        ext_hooks.rewrite_basic_stmt_ext stmt_ext args (Stmt.to_loc stmt)
    | StmtExt stmt_ext ->
        let* ext_hooks = Rewriter.current_ext_hooks in
        ext_hooks.rewrite_stmt_ext stmt_ext (Stmt.to_loc stmt)
    | _ -> Rewriter.Stmt.descend stmt ~f:rewrite_stmt_ext
  in
  let* m = Rewriter.Module.rewrite_stmts ~f:rewrite_stmt_ext m in

  Rewriter.return m

(** Elaborates [m] into the core language and adds the proof obligations of its funcs'
    contracts. Every compilation unit goes through these before any is lowered (see
    [Lowering.lower_module]): lowering rewrites the types of fields, while the front end
    of a later unit still type-checks code that uses an earlier unit's fields, e.g. when
    it turns loops into procedures. *)
let elaborate_module ?(tbl = SymbolTbl.create ()) ?ext_hooks ?cli_config ?diagnostics
    (m : Module.t) =
  assert (SymbolTbl.curr_is_root tbl);

  (* assert Ident.(m.mod_decl.mod_decl_name = QualIdent.to_ident (SymbolTbl.root_ident tbl)); *)
  let tbl, (m, scc_map) =
    Rewriter.eval ?ext_hooks ?cli_config ?diagnostics (elaborate_phase_1 m) tbl
  in

  let tbl, m =
    Rewriter.eval ?ext_hooks ?cli_config ?diagnostics (elaborate_phase_2 m) tbl
  in

  let tbl, m =
    Rewriter.eval ?ext_hooks ?cli_config ?diagnostics (rewrites_type_ext m) tbl
  in
  let tbl, m =
    Rewriter.eval ?ext_hooks ?cli_config ?diagnostics (rewrites_expr_ext m) tbl
  in
  let tbl, m =
    Rewriter.eval ?ext_hooks ?cli_config ?diagnostics (rewrites_stmt_ext m) tbl
  in

  (* Logs.debug (fun m -> m "Elaboration.process_module: whoop-di-doo, here we go again"); *)
  let tbl, m =
    Rewriter.eval ?ext_hooks ?cli_config ?diagnostics (rewrites_type_ext m) tbl
  in
  let tbl, m =
    Rewriter.eval ?ext_hooks ?cli_config ?diagnostics (rewrites_expr_ext m) tbl
  in
  let tbl, m =
    Rewriter.eval ?ext_hooks ?cli_config ?diagnostics (rewrites_stmt_ext m) tbl
  in

  let tbl, m =
    Rewriter.eval ?ext_hooks ?cli_config ?diagnostics
      (rewrite_add_func_contract_lemmas scc_map m)
      tbl
  in

  (tbl, m)

module ProgStats = struct
  let variable_is_ghost qi =
    let open Rewriter.Syntax in
    let+ symbol = Rewriter.find qi in
    match Rewriter.Symbol.orig_symbol symbol with
    | VarDef var -> var.var_decl.var_ghost
    | symbol ->
        Error.type_error (QualIdent.to_loc qi)
          (Printf.sprintf "Expected var or val but found %s" (Symbol.kind symbol))

  let field_is_ghost qi =
    let open Rewriter.Syntax in
    let+ symbol = Rewriter.find qi in
    match Rewriter.Symbol.orig_symbol symbol with
    | FieldDef field -> field.field_is_ghost
    | symbol ->
        Error.type_error (QualIdent.to_loc qi)
          (Printf.sprintf "Expected field but found %s" (Symbol.kind symbol))

  let callable_kind qi =
    let open Rewriter.Syntax in
    let+ symbol = Rewriter.find qi in
    match Rewriter.Symbol.orig_symbol symbol with
    | CallDef callable -> callable.call_decl.call_decl_kind
    | symbol ->
        Error.type_error (QualIdent.to_loc qi)
          (Printf.sprintf "Expected callable but found %s" (Symbol.kind symbol))

  type prog_stats = {
    prog_decls : int;
    proof_decls : int;
    prog_instr : int;
    proof_pred_instr : int;
    proof_inv_instr : int;
    proof_au_instr : int;
    proof_remaining_instr : int;
    spec_count : int;
  }

  let pr ppf prog_stats =
    let open Stdlib.Format in
    fprintf ppf
      "Program Declarations: %d\n\
       Proof Declarations: %d\n\
       Program Instructions: %d\n\
       Proof Instructions: %d\n\
      \    Proof Predicate Instructions: %d\n\
      \    Proof Invariant Instructions: %d\n\
      \    Proof Atomicity Instructions: %d\n\
      \    Proof Remaining Instructions: %d\n\
       Specification Count: %d"
      prog_stats.prog_decls prog_stats.proof_decls prog_stats.prog_instr
      (prog_stats.proof_pred_instr + prog_stats.proof_inv_instr
     + prog_stats.proof_au_instr + prog_stats.proof_remaining_instr)
      prog_stats.proof_pred_instr prog_stats.proof_inv_instr prog_stats.proof_au_instr
      prog_stats.proof_remaining_instr prog_stats.spec_count

  let init_prog_stats =
    {
      prog_decls = 0;
      proof_decls = 0;
      prog_instr = 0;
      proof_pred_instr = 0;
      proof_inv_instr = 0;
      proof_au_instr = 0;
      proof_remaining_instr = 0;
      spec_count = 0;
    }

  let merge_prog_stats ps1 ps2 =
    {
      prog_decls = ps1.prog_decls + ps2.prog_decls;
      proof_decls = ps1.proof_decls + ps2.proof_decls;
      prog_instr = ps1.prog_instr + ps2.prog_instr;
      proof_pred_instr = ps1.proof_pred_instr + ps2.proof_pred_instr;
      proof_inv_instr = ps1.proof_inv_instr + ps2.proof_inv_instr;
      proof_au_instr = ps1.proof_au_instr + ps2.proof_au_instr;
      proof_remaining_instr = ps1.proof_remaining_instr + ps2.proof_remaining_instr;
      spec_count = ps1.spec_count + ps2.spec_count;
    }

  let rec computeStats md : prog_stats Rewriter.t =
    let open Rewriter.Syntax in
    let* _ = Rewriter.enter_module md in
    let* prog_stats =
      Rewriter.List.fold_left md.Module.mod_def ~init:init_prog_stats ~f:(fun ps instr ->
          match instr with
          | Import _ -> Rewriter.return ps
          | SymbolDef s ->
              let+ symbolStats = computeSymbolStats s in
              merge_prog_stats ps symbolStats)
    in
    let+ _ = Rewriter.exit_module md in

    prog_stats

  and computeSymbolStats s : prog_stats Rewriter.t =
    match s with
    | ModDef md ->
        if is_free md.mod_decl.mod_decl_status then Rewriter.return init_prog_stats
        else computeStats md
    | ModInst _ | TypeDef _ -> Rewriter.return { init_prog_stats with proof_decls = 1 }
    | VarDef _ ->
        Rewriter.return
          {
            init_prog_stats with
            (* prog_decls = 1;  *)
            proof_decls = 1;
          }
    | FieldDef f ->
        Rewriter.return
        @@
        if f.field_is_ghost then { init_prog_stats with proof_decls = 1 }
        else { init_prog_stats with prog_decls = 1 }
    | CallDef c -> computeCallableStats c
    | _ -> Rewriter.return init_prog_stats

  and computeCallableStats c : prog_stats Rewriter.t =
    let open Rewriter.Syntax in
    if is_free c.call_decl.call_decl_status || Option.is_some c.call_decl.call_decl_alias
    then Rewriter.return init_prog_stats
    else
      let callable_prog_stats =
        let call_kind = c.call_decl.call_decl_kind in

        match call_kind with
        | Proc ->
            {
              init_prog_stats with
              prog_decls = 1;
              (* spec_count = List.length (c.call_decl.call_decl_precond @ c.call_decl.call_decl_postcond); *)
              spec_count =
                (if
                   List.is_empty
                     (c.call_decl.call_decl_precond @ c.call_decl.call_decl_postcond)
                 then 0
                 else 1);
            }
        | Lemma ->
            {
              init_prog_stats with
              proof_decls = 1;
              spec_count =
                (if
                   List.is_empty
                     (c.call_decl.call_decl_precond @ c.call_decl.call_decl_postcond)
                 then 0
                 else 1);
            }
        | Func ->
            {
              init_prog_stats with
              (* prog_decls = 1; *)
              proof_decls = 1;
              (* spec_count = List.length (c.call_decl.call_decl_precond @ c.call_decl.call_decl_postcond); *)
              spec_count =
                (if
                   List.is_empty
                     (c.call_decl.call_decl_precond @ c.call_decl.call_decl_postcond)
                 then 0
                 else 1);
            }
        | Pred | Invariant -> { init_prog_stats with proof_decls = 1; spec_count = 0 }
      in

      match c.call_def with
      | FuncDef _ -> Rewriter.return callable_prog_stats
      | ProcDef pr -> (
          match pr.proc_body with
          | None -> Rewriter.return callable_prog_stats
          | Some s ->
              let+ stmt_stats = computeStmtStats s c.call_decl in
              merge_prog_stats callable_prog_stats stmt_stats)

  and computeStmtStats s proc_decl : prog_stats Rewriter.t =
    let open Rewriter.Syntax in
    match s.Stmt.stmt_desc with
    | Stmt.Block block_desc ->
        Rewriter.List.fold_left block_desc.block_body ~init:init_prog_stats
          ~f:(fun ps s ->
            let+ stmt_stats = computeStmtStats s proc_decl in
            merge_prog_stats ps stmt_stats)
    | Basic b -> computeBasicStmtStats b proc_decl
    | Loop loop_desc ->
        let loop_stats =
          {
            init_prog_stats with
            prog_instr = 1;
            (* spec_count = List.length loop_desc.loop_contract; *)
            spec_count = (if List.is_empty loop_desc.loop_contract then 0 else 1);
          }
        in

        let+ body_stats = computeStmtStats loop_desc.loop_postbody proc_decl in
        merge_prog_stats loop_stats body_stats
    | Cond cond_desc ->
        let* cond_if_stats = computeStmtStats cond_desc.cond_then proc_decl in
        let+ cond_else_stats = computeStmtStats cond_desc.cond_else proc_decl in

        let cond_stats =
          {
            init_prog_stats with
            prog_instr =
              (if cond_if_stats.prog_instr > 0 || cond_else_stats.prog_instr > 0 then 1
               else 0);
          }
        in

        merge_prog_stats cond_stats (merge_prog_stats cond_if_stats cond_else_stats)
    | StmtExt _ -> Rewriter.return init_prog_stats

  and computeBasicStmtStats b proc_decl : prog_stats Rewriter.t =
    let open Rewriter.Syntax in
    let* printers = Rewriter.current_printers in

    (* Logs.debug (fun m ->m 
      "ProgStats: basic_stmt: %a"
      Stmt.pr_basic_stmt b
    ); *)
    match b with
    | Stmt.VarDef _ | Havoc _ | Snapshot _ | AUAction { auaction_kind = BindAU _ } ->
        Rewriter.return init_prog_stats
    | Assign assign_desc ->
        let+ is_ghost =
          Rewriter.List.fold_left ~init:false assign_desc.assign_lhs ~f:(fun b qi ->
              let local_vars = proc_decl.call_decl_locals @ proc_decl.call_decl_returns in
              let local_vd_optn =
                List.find local_vars ~f:(fun vd ->
                    Ident.(vd.var_name = QualIdent.to_ident qi))
              in

              let+ is_ghost =
                match local_vd_optn with
                | Some vd -> Rewriter.return vd.var_ghost
                | None -> variable_is_ghost qi
              in
              b || is_ghost)
        in

        if is_ghost then { init_prog_stats with proof_remaining_instr = 1 }
        else
          let _ = Logs.debug (fun m -> m "prog_instr: %a" printers.pr_stmt_basic b) in
          { init_prog_stats with prog_instr = 1 }
    | New new_desc ->
        let+ is_ghost, is_concrete =
          Rewriter.List.fold_left ~init:(false, false) new_desc.new_args
            ~f:(fun (b1, b2) (qi, _) ->
              Logs.debug (fun m ->
                  m "Elaboration.ProgStats.computeBasicStmtStats: new_desc field = %a"
                    QualIdent.pr qi);
              let+ is_ghost = field_is_ghost qi in
              (b1 || is_ghost, b2 || not is_ghost))
        in

        if is_ghost && is_concrete then
          let _ = Logs.debug (fun m -> m "prog_instr: %a" printers.pr_stmt_basic b) in
          { init_prog_stats with prog_instr = 1; proof_remaining_instr = 1 }
        else if is_ghost then { init_prog_stats with proof_remaining_instr = 1 }
        else
          let _ = Logs.debug (fun m -> m "prog_instr: %a" printers.pr_stmt_basic b) in
          { init_prog_stats with prog_instr = 1 }
    | FieldRead field_read_desc ->
        let+ is_ghost = field_is_ghost field_read_desc.field_read_field in

        if is_ghost then { init_prog_stats with proof_remaining_instr = 1 }
        else
          let _ = Logs.debug (fun m -> m "prog_instr: %a" printers.pr_stmt_basic b) in
          { init_prog_stats with prog_instr = 1 }
    | FieldWrite field_write_desc ->
        let+ is_ghost = field_is_ghost field_write_desc.field_write_field in

        if is_ghost then { init_prog_stats with proof_remaining_instr = 1 }
        else
          let _ = Logs.debug (fun m -> m "prog_instr: %a" printers.pr_stmt_basic b) in
          { init_prog_stats with prog_instr = 1 }
    | Call call_desc ->
        let+ kind = callable_kind call_desc.call_name in

        begin match kind with
        | Lemma -> { init_prog_stats with proof_remaining_instr = 1 }
        | Proc ->
            let _ = Logs.debug (fun m -> m "prog_instr: %a" printers.pr_stmt_basic b) in
            { init_prog_stats with prog_instr = 1 }
        | _ -> { init_prog_stats with proof_remaining_instr = 1 }
        end
    | Return _ ->
        let _ = Logs.debug (fun m -> m "prog_instr: %a" printers.pr_stmt_basic b) in
        Rewriter.return { init_prog_stats with prog_instr = 1 }
    | Spec _ | Bind _ | Fpu _ ->
        Rewriter.return { init_prog_stats with proof_remaining_instr = 1 }
    | Use use_desc ->
        let+ kind = callable_kind use_desc.use_name in

        begin match kind with
        | Pred -> { init_prog_stats with proof_pred_instr = 1 }
        | Invariant -> { init_prog_stats with proof_inv_instr = 1 }
        | _ -> { init_prog_stats with proof_remaining_instr = 1 }
        end
    | AUAction _ -> Rewriter.return { init_prog_stats with proof_au_instr = 1 }
    | BasicStmtExt (stmt_ext, args) ->
        Rewriter.return { init_prog_stats with prog_instr = 1 }
end

let compute_stats ?ext_hooks tbl m =
  assert (SymbolTbl.curr_is_root tbl);

  let tbl, prog_stats = Rewriter.eval ?ext_hooks (ProgStats.computeStats m) tbl in

  prog_stats
