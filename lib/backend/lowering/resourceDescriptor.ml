(** The key and element of a resource, independently of its heap representation. *)

open Base
open Ast
open Expr
open Util

type t = {
  family : resource_family;
  key_type : type_expr;
  element_type : type_expr;
  ra : qual_ident;
  id : qual_ident;
  comp : qual_ident;
  frame : qual_ident;
  valid : qual_ident;
  fpu_allowed : qual_ident;
  null_is_identity : bool;
}

let make ?(null_is_identity = false) family key_type element_type ra =
  {
    family;
    key_type;
    element_type;
    ra;
    id = ProgUtils.get_ra_id ra;
    comp = ProgUtils.get_ra_comp_fn_qual_ident ra;
    frame = ProgUtils.get_ra_frame_fn_qual_ident ra;
    valid = ProgUtils.get_ra_valid_fn_qual_ident ra;
    fpu_allowed = ProgUtils.get_ra_fpu_allowed_qual_ident ra;
    null_is_identity;
  }

let field name =
  let open Rewriter.Syntax in
  let* name = Rewriter.resolve name in
  let* field = Rewriter.find_and_reify_field name in
  let+ printers = Rewriter.current_printers in
  let null_is_identity = ProgUtils.is_field_def_real_heap ~printers field in
  make ~null_is_identity (FieldResource name) Type.ref
    (Type.field_val field.field_type)
    (ProgUtils.field_get_ra_qual_iden field)

let predicate name =
  let open Rewriter.Syntax in
  let* name = Rewriter.resolve name in
  let* inputs = ProgUtils.pred_in_types name in
  let+ ra = ProgUtils.pred_get_ra_qual_iden name in
  let key_type = Type.mk_prod (QualIdent.to_loc name) inputs in
  make (PredicateResource name) key_type (ProgUtils.get_ra_rep_type ra) ra

let atomic_update name =
  let open Rewriter.Syntax in
  let* name = Rewriter.resolve name in
  let+ ra = ProgUtils.au_get_ra_qual_iden name in
  make (AtomicUpdateResource name) (Type.atomic_token name)
    (ProgUtils.get_ra_rep_type ra)
    ra

let view ~loc resource =
  let typ = Type.mk_map loc resource.key_type resource.element_type in
  Expr.mk_app ~typ (ResourceView resource.family) []

type payload =
  | Field of expr
  | Predicate of {
      kind : Callable.call_kind;
      constructor : qual_ident;
      outputs : expr list;
    }
  | Atomic_update of { constructor : qual_ident; arguments : expr list }

type atom = { resource : t; key : expr; payload : payload }

(* UnitAgree uses a nullary presence chunk for invariants without outputs. Ordinary
   predicates count folds even when the output tuple is empty. *)
let predicate_chunk ~loc (kind : Callable.call_kind) typ constructor outputs =
  match (kind, outputs) with
  | Invariant, [] ->
      let constructor =
        QualIdent.append Predefs.lowering_unit_agree_mod_qual_ident
          Predefs.lib_agree_constr_ident
      in
      Expr.mk_app ~loc ~typ (DataConstr constructor) []
  | Pred, [] -> Expr.set_type (Expr.mk_int ~loc 1) typ
  | Pred, _ ->
      Expr.mk_app ~loc ~typ (DataConstr constructor)
        [ Expr.mk_int 1; Expr.mk_tuple outputs ]
  | Invariant, _ ->
      Expr.mk_app ~loc ~typ (DataConstr constructor) [ Expr.mk_tuple outputs ]
  | _ -> Error.internal_error loc "Expected a predicate or invariant definition"

let chunk ~loc ?typ atom =
  let typ = Option.value typ ~default:atom.resource.element_type in
  match atom.payload with
  | Field chunk -> chunk
  | Predicate { kind; constructor; outputs } ->
      predicate_chunk ~loc kind typ constructor outputs
  | Atomic_update { constructor; arguments } ->
      Expr.mk_app ~loc ~typ (DataConstr constructor) arguments

let decode expr =
  let open Rewriter.Syntax in
  let loc = Expr.to_loc expr in
  match expr with
  | App (Own, [ key; name; chunk ], _) ->
      let+ resource = field (Expr.to_qual_ident name) in
      Some { resource; key; payload = Field chunk }
  | App (AUPred name, [ key; args ], _) ->
      let* resource = atomic_update name in
      let+ constructor = ProgUtils.au_ra_uncommitted_constr_qual_ident loc name in
      Some
        { resource; key; payload = Atomic_update { constructor; arguments = [ args ] } }
  | App (AUPredCommit name, [ key; args; ret ], _) ->
      let* resource = atomic_update name in
      let+ constructor = ProgUtils.au_ra_committed_constr_qual_ident loc name in
      Some
        {
          resource;
          key;
          payload = Atomic_update { constructor; arguments = [ args; ret ] };
        }
  | App ((AUPred _ | AUPredCommit _), _ :: _, _) ->
      Error.error loc
        ("Unsupported expression under inhale/exhale: " ^ Expr.to_source_string expr)
  | App (Var name, args, _) -> (
      let* symbol = Rewriter.find name in
      match Rewriter.Symbol.orig_symbol symbol with
      | CallDef
          {
            call_decl =
              { call_decl_kind = (Pred | Invariant) as kind; call_decl_formals; _ };
            _;
          } ->
          let* resource = predicate name in
          let+ constructor = ProgUtils.pred_ra_constr_qual_ident loc name in
          let inputs, outputs = List.split_n args (List.length call_decl_formals) in
          let key = Expr.mk_tuple ~loc inputs in
          Some { resource; key; payload = Predicate { kind; constructor; outputs } }
      | _ -> Rewriter.return None)
  | _ -> Rewriter.return None
