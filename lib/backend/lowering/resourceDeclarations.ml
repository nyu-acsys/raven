(** Declares the resource algebras of predicates, invariants and atomic updates. *)

open Base
open Ast

let declare_ra ~loc ~name ~interface ~implementation args =
  Rewriter.introduce_typecheck_symbol ~loc ~f:Typing.check_symbol
    (Module.ModInst
       (Module.mk_mod_inst ~name ~typ:interface ~def:(implementation, args) ~loc ()))

let add_predicate (callable : Callable.t) : Callable.t Rewriter.t =
  let open Rewriter.Syntax in
  let decl = callable.call_decl in
  let loc = decl.call_decl_loc in
  let name = ProgUtils.pred_to_ra_mod_ident ~loc decl.call_decl_name in
  match decl.call_decl_kind with
  | Pred | Invariant ->
      let+ _ =
        match (decl.call_decl_kind, decl.call_decl_returns) with
        | Invariant, [] ->
            (* Preserve presence with a nullary chunk. *)
            let implementation = Predefs.lowering_unit_agree_mod_qual_ident in
            declare_ra ~loc ~name ~interface:implementation ~implementation []
        | Pred, [] ->
            (* Count folds without wrapping an empty output tuple. *)
            declare_ra ~loc ~name ~interface:Predefs.lib_cancellative_ra_mod_qual_ident
              ~implementation:Predefs.lib_nat_mod_qual_ident []
        | kind, returns ->
            let ret_type =
              Type.mk_prod loc (List.map returns ~f:(fun vd -> vd.var_type))
            in
            let* ret_module =
              ProgUtils.intros_type_module ~loc ~f:Typing.check_symbol ret_type
            in
            let interface, implementation =
              match kind with
              | Pred ->
                  ( Predefs.lib_cancellative_ra_mod_qual_ident,
                    Predefs.lib_countAgreeRA_mod_qual_ident )
              | Invariant ->
                  (Predefs.lib_lattice_ra_mod_qual_ident, Predefs.lib_agree_mod_qual_ident)
              | _ -> Util.Error.internal_error loc "Expected a predicate or invariant"
            in
            declare_ra ~loc ~name ~interface ~implementation [ Module.ModArg ret_module ]
      in
      callable
  | _ -> Rewriter.return callable

let add_predicate_alias (symbol : Module.symbol) : Module.symbol Rewriter.t =
  let open Rewriter.Syntax in
  match symbol with
  | CallDef
      {
        call_decl =
          {
            call_decl_alias = Some target;
            call_decl_kind = Pred | Invariant;
            call_decl_name;
            call_decl_loc = loc;
            _;
          };
        _;
      } ->
      let* ra = ProgUtils.pred_get_ra_qual_iden target in
      let name = ProgUtils.pred_to_ra_mod_ident ~loc call_decl_name in
      let+ _ =
        Rewriter.introduce_typecheck_symbol ~loc ~f:Typing.check_symbol
          (Module.ModInst
             (Module.mk_mod_binding ~name ~typ:ra ~definition:(Module.Alias ra) ~loc ()))
      in
      symbol
  | _ -> Rewriter.return symbol

let add_atomic_update (callable : Callable.t) : Callable.t Rewriter.t =
  let open Rewriter.Syntax in
  let decl = callable.call_decl in
  match decl.call_decl_kind with
  | Proc when Callable.is_atomic decl ->
      let loc = decl.call_decl_loc in
      let input_type =
        Type.mk_prod loc
          (List.filter_map decl.call_decl_formals ~f:(fun vd ->
               Option.some_if (not vd.var_implicit) vd.var_type))
      in
      let* input_module =
        ProgUtils.intros_type_module ~loc ~f:Typing.check_symbol input_type
      in
      let ret_type =
        Type.mk_prod loc (List.map decl.call_decl_returns ~f:(fun vd -> vd.var_type))
      in
      let* ret_module =
        ProgUtils.intros_type_module ~loc ~f:Typing.check_symbol ret_type
      in
      let name = ProgUtils.au_to_ra_mod_ident ~loc decl.call_decl_name in
      let+ _ =
        declare_ra ~loc ~name ~interface:Predefs.lib_ra_mod_qual_ident
          ~implementation:Predefs.lowering_atomic_token_ra_mod_qual_ident
          [ Module.ModArg input_module; Module.ModArg ret_module ]
      in
      callable
  | _ -> Rewriter.return callable

let add m =
  let open Rewriter.Syntax in
  let* m = Rewriter.Module.rewrite_callables ~f:add_predicate m in
  let* m = Rewriter.Module.rec_rewrite_symbols ~f:add_predicate_alias m in
  Rewriter.Module.rewrite_callables ~f:add_atomic_update m
