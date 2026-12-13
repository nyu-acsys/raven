(** Declares the VCG's map utilities over the prepared resource algebras. *)

open Ast

let declare ~loc ~name ~key_type ~fractional ra =
  let open Rewriter.Syntax in
  let* implementation, args =
    if fractional then
      Rewriter.return
        (Predefs.lowering_frac_heap_utils_mod_qual_ident, [ Module.ModArg ra ])
    else
      let+ key_module =
        ProgUtils.intros_type_module ~loc ~f:Typing.check_symbol key_type
      in
      ( Predefs.lowering_heap_utils_mod_qual_ident,
        [ Module.ModArg ra; Module.ModArg key_module ] )
  in
  Rewriter.introduce_typecheck_symbol ~loc ~f:Typing.check_symbol
    (Module.ModInst
       (Module.mk_mod_inst ~name ~typ:implementation ~def:(implementation, args) ~loc ()))

let add_field (symbol : Module.symbol) : Module.symbol Rewriter.t =
  let open Rewriter.Syntax in
  match symbol with
  | FieldDef ({ field_alias = None; _ } as field) ->
      let* resource = ResourceDescriptor.field (QualIdent.from_ident field.field_name) in
      let name = ProgUtils.field_utils_module_ident field.field_name in
      let+ _ =
        declare ~loc:field.field_loc ~name ~key_type:resource.key_type
          ~fractional:resource.null_is_identity resource.ra
      in
      symbol
  | _ -> Rewriter.return symbol

let add_predicate (callable : Callable.t) : Callable.t Rewriter.t =
  let open Rewriter.Syntax in
  let decl = callable.call_decl in
  match decl.call_decl_kind with
  | Pred | Invariant ->
      let loc = decl.call_decl_loc in
      let* predicate = Rewriter.current_scope_id in
      let* resource = ResourceDescriptor.predicate predicate in
      let name = ProgUtils.pred_utils_module_ident decl.call_decl_name in
      let+ _ =
        declare ~loc ~name ~key_type:resource.key_type ~fractional:false resource.ra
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
      let* utils = ProgUtils.get_pred_utils_module target in
      let name = ProgUtils.pred_utils_module_ident call_decl_name in
      let+ _ =
        Rewriter.introduce_typecheck_symbol ~loc ~f:Typing.check_symbol
          (Module.ModInst
             (Module.mk_mod_binding ~name ~typ:utils ~definition:(Module.Alias utils) ~loc
                ()))
      in
      symbol
  | _ -> Rewriter.return symbol

let add_atomic_update (callable : Callable.t) : Callable.t Rewriter.t =
  let open Rewriter.Syntax in
  let decl = callable.call_decl in
  match decl.call_decl_kind with
  | Proc when Callable.is_atomic decl ->
      let loc = decl.call_decl_loc in
      let* procedure = Rewriter.current_scope_id in
      let* ra = ProgUtils.au_get_ra_qual_iden procedure in
      let key_type = Type.atomic_token (QualIdent.from_ident decl.call_decl_name) in
      let name = ProgUtils.au_utils_module_ident decl.call_decl_name in
      let+ _ = declare ~loc ~name ~key_type ~fractional:false ra in
      callable
  | _ -> Rewriter.return callable

let add m =
  let open Rewriter.Syntax in
  let* m = Rewriter.Module.rec_rewrite_symbols ~f:add_field m in
  let* m = Rewriter.Module.rewrite_callables ~f:add_predicate m in
  let* m = Rewriter.Module.rec_rewrite_symbols ~f:add_predicate_alias m in
  Rewriter.Module.rewrite_callables ~f:add_atomic_update m
