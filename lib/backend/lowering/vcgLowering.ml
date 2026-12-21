(** Lowering from resource statements to the VCG's explicit-heap SSA encoding. *)

open Base
open Ast
open Util

let rec rewrite_expand_types (tp_expr : type_expr) : type_expr Rewriter.t =
  !Rewriter.expand_type_expr_ref tp_expr

let rewrite_introduce_heaps (c : Callable.t) : Callable.t Rewriter.t =
  let open Rewriter.Syntax in
  Logs.debug (fun m ->
      m "Lowering.rewrite_introduce_heaps: Introducing heaps in callable: %a" Ident.pr
        c.call_decl.call_decl_name);
  match c.call_def with
  | FuncDef _ -> Rewriter.return c
  | ProcDef { proc_body = None } -> Rewriter.return c
  | ProcDef { proc_body = Some body } ->
      let* preds_list = ProgUtils.stmt_preds_mentioned body in
      let* ext_hooks = Rewriter.current_ext_hooks in
      let fields_list =
        Stmt.make_stmt_fields_accessed
          ~basic_stmt_ext_fields_accessed:ext_hooks.basic_stmt_ext_fields_accessed
          ~stmt_ext_fields_accessed:ext_hooks.stmt_ext_fields_accessed body
      in
      let au_preds_list = Set.to_list (Stmt.stmt_au_preds_referenced body) in

      Logs.debug (fun m ->
          m "Lowering.rewrite_introduce_heaps: Predicates mentioned in the body");

      let* body =
        HeapsExplicitTrnsl.introduce_heaps_in_stmts ~loc:c.call_decl.call_decl_loc
          ~fields_list ~preds_list ~au_preds_list body
      in
      let perm_vars, locals =
        List.partition_tf c.call_decl.call_decl_locals ~f:(fun var ->
            Type.equal (Type.set_ghost false var.var_type) Type.perm)
      in
      let+ body =
        match perm_vars with
        | [] -> Rewriter.return body
        | _ :: _ ->
            HeapsExplicitTrnsl.eliminate_perm_vars ~loc:c.call_decl.call_decl_loc
              ~fields_list ~preds_list ~au_preds_list perm_vars body
      in
      Callable.
        {
          call_decl = { c.call_decl with call_decl_locals = locals };
          call_def = ProcDef { proc_body = Some body };
        }

(** The current version of each variable in [var_map], one per source name. A loop's
    procedure has its variables twice, as parameters and as returns; the version that was
    assigned is the current one, or, if neither was, the one declared first. *)
let current_versions (var_map : var_decl ident_map) : var_decl list =
  Map.to_alist var_map
  |> List.sort_and_group ~compare:(fun (v1, _) (v2, _) ->
      String.compare (Ident.name v1) (Ident.name v2))
  |> List.map ~f:(fun versions ->
      let assigned =
        List.find versions ~f:(fun (source, (current : var_decl)) ->
            not (Ident.equal source current.var_name))
      in
      snd (Option.value assigned ~default:(List.hd_exn versions)))

type ssa_state = {
  ssa_versions : var_decl ident_map;
  ssa_substitutions : expr qual_ident_map;
}

let empty_ssa_state =
  {
    ssa_versions = Map.empty (module Ident);
    ssa_substitutions = Map.empty (module QualIdent);
  }

let set_ssa_version state source current =
  {
    ssa_versions = Map.set state.ssa_versions ~key:source ~data:current;
    ssa_substitutions =
      Map.set state.ssa_substitutions ~key:(QualIdent.from_ident source)
        ~data:(Expr.from_var_decl current);
  }

let declare_ssa_version state source =
  let open Rewriter.Syntax in
  let old = Map.find_exn state.ssa_versions source in
  let current = { old with var_name = Ident.fresh old.var_loc old.var_name.ident_name } in
  let+ () =
    Rewriter.introduce_symbol
      (VarDef { var_decl = current; var_init = None; var_is_free = NotFree })
  in
  (set_ssa_version state source current, current)

let fresh_ssa_version source =
  let open Rewriter.Syntax in
  let* state = Rewriter.current_user_state in
  let* state, current = declare_ssa_version state source in
  let+ () = Rewriter.set_user_state state in
  QualIdent.from_ident current.var_name

let rec rewrite_ssa_stmts (s : Stmt.t) : (Stmt.t, ssa_state) Rewriter.t_ext =
  let open Rewriter.Syntax in
  let* entry = Rewriter.current_user_state in
  let subst_map = entry.ssa_substitutions in
  match s.stmt_desc with
  | Basic basic_stmt -> (
      match basic_stmt with
      | Spec (spec_kind, spec) ->
          let spec_form = Expr.alpha_renaming spec.spec_form subst_map in
          (* Where an assertion is checked, the current versions of the variables, which a
             counterexample is read from. *)
          let spec_state =
            match spec_kind with
            | Assert -> current_versions entry.ssa_versions
            | _ -> spec.spec_state
          in
          Rewriter.return
            Stmt.
              {
                s with
                stmt_desc = Basic (Spec (spec_kind, { spec with spec_form; spec_state }));
              }
      | Reveal _ -> Rewriter.return s
      | Assign assign_stmt ->
          let assign_rhs = Expr.alpha_renaming assign_stmt.assign_rhs subst_map in
          let* assign_lhs =
            if assign_stmt.assign_is_init then Rewriter.return assign_stmt.assign_lhs
            else
              Rewriter.List.map assign_stmt.assign_lhs ~f:(fun qual_ident ->
                  let local_var = QualIdent.to_ident qual_ident in
                  let* () =
                    Rewriter.Logs.debug (fun printers m ->
                        m
                          "Lowering.rewrite_ssa_stmts: Assigning to local variable %a; \
                           for stmt %a"
                          Ident.pr local_var printers.pr_stmt s)
                  in
                  fresh_ssa_version local_var)
          in
          Rewriter.return
            Stmt.
              {
                s with
                stmt_desc = Basic (Assign { assign_stmt with assign_lhs; assign_rhs });
              }
      | Havoc hvc ->
          if not (QualIdent.is_local hvc.havoc_var) then assert false
          else if hvc.havoc_is_init then Rewriter.return (Stmt.mk_skip ~loc:s.stmt_loc)
          else
            let local_var = QualIdent.to_ident hvc.havoc_var in
            Logs.debug (fun m ->
                m "Lowering.rewrite_ssa_stmts: Havocing local variable %a" Ident.pr
                  local_var);
            let+ _ = fresh_ssa_version local_var in
            Stmt.mk_block_stmt ~loc:s.stmt_loc []
      | Bind bind_stmt ->
          let* bind_lhs =
            Rewriter.List.map bind_stmt.bind_lhs ~f:(fun qual_ident ->
                fresh_ssa_version (QualIdent.unqualify qual_ident))
          in
          let* state = Rewriter.current_user_state in
          let spec_form =
            Expr.alpha_renaming bind_stmt.bind_rhs.spec_form state.ssa_substitutions
          in
          let bind_rhs = { bind_stmt.bind_rhs with spec_form } in
          Rewriter.return Stmt.{ s with stmt_desc = Basic (Bind { bind_lhs; bind_rhs }) }
      | _ ->
          let* () =
            Rewriter.Logs.debug (fun printers m ->
                m "Lowering.rewrite_ssa_stmts: Skipping statement %a" printers.pr_stmt s)
          in
          assert false)
  | Block block_stmt ->
      let+ block_body = Rewriter.List.map block_stmt.block_body ~f:rewrite_ssa_stmts in
      Stmt.mk_block_stmt ~kind:block_stmt.block_kind ~loc:s.stmt_loc block_body
  | Cond cond_stmt when not cond_stmt.cond_if_assumes_false ->
      let cond_test =
        Option.map ~f:(fun test -> Expr.alpha_renaming test subst_map) cond_stmt.cond_test
      in
      let* cond_then = rewrite_ssa_stmts cond_stmt.cond_then in
      let* then_state = Rewriter.current_user_state in
      let* () = Rewriter.set_user_state entry in
      let* cond_else = rewrite_ssa_stmts cond_stmt.cond_else in
      let* else_state = Rewriter.current_user_state in
      let updated_vals =
        Map.fold2 then_state.ssa_versions else_state.ssa_versions ~init:[]
          ~f:(fun ~key ~data acc ->
            match data with
            | `Both (then_var_decl, else_var_decl) ->
                if Ident.equal then_var_decl.var_name else_var_decl.var_name then acc
                else key :: acc
            | `Left _ | `Right _ ->
                Error.error s.stmt_loc
                  "Mismatched variable declarations in then and else branches.")
      in
      let* merged =
        Rewriter.List.fold_left updated_vals ~init:entry ~f:(fun state var ->
            let+ state, _ = declare_ssa_version state var in
            state)
      in
      let join_assignments state =
        List.map updated_vals ~f:(fun var ->
            let old = Map.find_exn state.ssa_versions var in
            let current = Map.find_exn merged.ssa_versions var in
            Stmt.mk_assign ~loc:s.stmt_loc
              [ QualIdent.from_ident current.var_name ]
              (Expr.from_var_decl old))
      in
      let cond_then =
        Stmt.mk_block_stmt ~loc:s.stmt_loc (cond_then :: join_assignments then_state)
      in
      let cond_else =
        Stmt.mk_block_stmt ~loc:s.stmt_loc (cond_else :: join_assignments else_state)
      in
      let+ () = Rewriter.set_user_state merged in
      Stmt.
        {
          s with
          stmt_desc =
            Cond { cond_test; cond_then; cond_else; cond_if_assumes_false = false };
        }
  | Cond cond_stmt ->
      assert cond_stmt.cond_if_assumes_false;
      assert (
        Poly.(
          cond_stmt.cond_else.stmt_desc = Block { block_kind = Regular; block_body = [] }));
      let cond_test =
        Option.map ~f:(fun test -> Expr.alpha_renaming test subst_map) cond_stmt.cond_test
      in
      let* cond_then = rewrite_ssa_stmts cond_stmt.cond_then in
      let* cond_else = rewrite_ssa_stmts cond_stmt.cond_else in
      let+ () = Rewriter.set_user_state entry in
      Stmt.
        {
          s with
          stmt_desc =
            Cond { cond_test; cond_then; cond_else; cond_if_assumes_false = true };
        }
  | Loop _ | StmtExt _ -> assert false

let rewrite_ssa_transform (c : Callable.t) : (Callable.t, ssa_state) Rewriter.t_ext =
  let open Rewriter.Syntax in
  match c.call_def with
  | FuncDef _ | ProcDef { proc_body = None } -> Rewriter.return c
  | ProcDef { proc_body = Some body } ->
      let* () =
        Rewriter.Logs.debug (fun printers m ->
            m "rewrite_ssa_transform: init_map: %a"
              (Util.Print.pr_list_comma printers.pr_type_var_decl)
              (c.call_decl.call_decl_formals @ c.call_decl.call_decl_returns
             @ c.call_decl.call_decl_locals))
      in
      let versions =
        List.fold
          (c.call_decl.call_decl_formals @ c.call_decl.call_decl_returns
         @ c.call_decl.call_decl_locals)
          ~init:(Map.empty (module Ident))
          ~f:(fun map var_decl -> Map.add_exn map ~key:var_decl.var_name ~data:var_decl)
      in
      let substitutions =
        Map.fold versions
          ~init:(Map.empty (module QualIdent))
          ~f:(fun ~key ~data map ->
            Map.add_exn map ~key:(QualIdent.from_ident key)
              ~data:(Expr.from_var_decl data))
      in
      let* () =
        Rewriter.set_user_state
          { ssa_versions = versions; ssa_substitutions = substitutions }
      in
      let* () =
        Rewriter.Logs.debug (fun printers m ->
            m "Lowering.rewrite_ssa_transform: Starting rewrites on callable %a"
              printers.pr_callable c)
      in
      let+ body = rewrite_ssa_stmts body in
      { c with call_def = ProcDef { proc_body = Some body } }

let rec rewrite_assign_stmts (s : Stmt.t) : Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  let* () =
    Rewriter.Logs.debug (fun printers m ->
        m "Lowering.rewrite_assign_stmts: Starting rewrites on statement %a"
          printers.pr_stmt s)
  in

  match s.stmt_desc with
  | Basic (Assign assign_stmt) ->
      let+ assign_lhs =
        Rewriter.List.map assign_stmt.assign_lhs ~f:(fun qual_ident ->
            let* qual_ident, symbol = Rewriter.resolve_and_find qual_ident in
            let+ typ = Rewriter.Symbol.reify_type s.stmt_loc symbol in
            Expr.mk_var ~typ qual_ident)
      in
      (* Cuts keep the definitions of variables' values, which the checker takes as
         assignments, but not those of heaps. *)
      if
        List.exists assign_lhs ~f:(fun x ->
            HeapNames.is_heap (QualIdent.unqualify (Expr.to_qual_ident x)))
      then
        Stmt.mk_assume_expr ~loc:s.stmt_loc
          (Expr.mk_eq (Expr.mk_tuple assign_lhs) assign_stmt.assign_rhs)
      else
        {
          s with
          stmt_desc =
            Basic
              (Assign
                 {
                   assign_stmt with
                   assign_lhs = List.map assign_lhs ~f:Expr.to_qual_ident;
                 });
        }
  | _ -> let* s = Rewriter.Stmt.descend s ~f:rewrite_assign_stmts in

         Rewriter.return s

(* Resource aliases have no declarations or heaps of their own. *)
let rec without_resource_aliases (m : Module.t) =
  let mod_def =
    List.filter_map m.mod_def ~f:(function
      | Module.SymbolDef (CallDef { call_decl = { call_decl_alias = Some _; _ }; _ }) ->
          None
      | SymbolDef (ModDef nested) ->
          Some (Module.SymbolDef (ModDef (without_resource_aliases nested)))
      | member -> Some member)
  in
  { m with mod_def }

let lower ~counterexamples (program : ResourceProgram.t) : Module.t Rewriter.t =
  let open Rewriter.Syntax in
  let* m = VcgHeapUtils.add (ResourceProgram.module_def program) in

  Logs.debug (fun m1 ->
      m1 "Lowering.lower: Starting rewrite_introduce_heaps on module %a" Ident.pr
        m.mod_decl.mod_decl_name);
  let* m = Rewriter.Module.rewrite_callables ~f:rewrite_introduce_heaps m in
  let* m =
    Rewriter.Module.rewrite_expressions ~f:HeapsExplicitTrnsl.lower_resource_views m
  in

  let* m =
    Rewriter.Module.rewrite_callables
      ~f:HeapsExplicitTrnsl.separate_exclusive_keys_in_callable m
  in
  Logs.debug (fun m1 ->
      m1 "Lowering.lower: Starting rewrite_make_heaps_explicit on module %a" Ident.pr
        m.mod_decl.mod_decl_name);
  let* m =
    Rewriter.Module.rewrite_stmts ~f:HeapsExplicitTrnsl.rewrite_make_heaps_explicit m
  in
  let* m =
    Rewriter.Module.rewrite_stmts ~f:HeapsExplicitTrnsl.drop_unchanged_frame_checks m
  in
  let* m =
    Rewriter.Module.rewrite_stmts ~f:HeapsExplicitTrnsl.drop_repeated_injectivity_checks m
  in
  let* m = Rewriter.Module.rewrite_stmts ~f:HeapUpdateMerging.merge_heap_updates m in

  Logs.debug (fun m1 ->
      m1 "Lowering.lower: Starting rewrite_expand_types on module %a" Ident.pr
        m.mod_decl.mod_decl_name);
  let* m = Rewriter.Module.rewrite_types ~f:rewrite_expand_types m in

  let* () =
    Rewriter.Logs.debug (fun printers m1 ->
        m1 "Lowering.lower: Starting rewrite_ssa_transform on module %a: %a" Ident.pr
          m.mod_decl.mod_decl_name printers.pr_module m)
  in
  let* m =
    Rewriter.eval_with_user_state ~init:empty_ssa_state
      (Rewriter.Module.rewrite_callables ~f:rewrite_ssa_transform m)
  in

  let* m =
    Rewriter.Module.rewrite_callables
      ~f:(HeapScalarization.rewrite_callable ~keep_state:counterexamples)
      m
  in
  let* m = Rewriter.Module.rewrite_callables ~f:DisjSetSingleton.rewrite_callable m in

  Logs.debug (fun m1 ->
      m1 "Lowering.lower: Starting rewrite_assign_stmts on module %a" Ident.pr
        m.mod_decl.mod_decl_name);
  let+ m = Rewriter.Module.rewrite_stmts ~f:rewrite_assign_stmts m in
  without_resource_aliases m
