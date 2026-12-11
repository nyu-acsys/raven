(** Transfers of a resource at one key, encoded by the shape of its chunks where that is
    known: as arithmetic on a fraction or count, or as equalities, instead of through the
    composition and frame of the resource's RA. *)

open Base
open Ast
open Util

type counted = {
  constructor : qual_ident;
  value_projection : qual_ident;
  amount_projection : qual_ident;
  value : expr;
  amount : expr;
  empty : expr;
  zero : expr;
  limit : expr option;
  amount_first : bool;
}

type t = Generic | Lattice | Counted of counted | Counter | Persistent of expr

type classified = {
  encoding : t;
  cancellative : bool;
  exclusive : bool;
  chunk : expr;  (** The atom's chunk, at the type the encoding works with. *)
}

(** How transfers of [atom] are encoded. A predicate's or atomic update's chunk has the
    [element_type] given, else that of its RA utilities. *)
let classify ~loc ?element_type (atom : ResourceDescriptor.atom) : classified Rewriter.t =
  let open Rewriter.Syntax in
  let resource = atom.resource in
  let chunk_type rep_type =
    match element_type with
    | Some typ -> Rewriter.return typ
    | None ->
        let+ rep = rep_type in
        Type.mk_var rep
  in
  let empty chunk = Expr.mk_app ~loc ~typ:(Expr.to_type chunk) (Var resource.id) [] in
  match (resource.family, atom.payload) with
  | FieldResource _, Field chunk ->
      let ra = resource.ra in
      let+ symbol = Rewriter.find ra in
      let origin, _, _ = symbol in
      let implements interface =
        Rewriter.Symbol.extract symbol ~f:(fun _ _ -> function
          | ModDef m ->
              Set.mem m.mod_decl.mod_decl_interfaces interface
              || QualIdent.(origin = interface)
          | _ -> false)
      in
      let lattice = implements Predefs.lib_lattice_ra_mod_qual_ident in
      let cancellative = implements Predefs.lib_cancellative_ra_mod_qual_ident in
      let encoding =
        match chunk with
        | App (DataConstr constructor, [ value; amount ], _)
          when Predefs.is_lib_frac_mod origin
               && Ident.(
                    QualIdent.unqualify constructor = Predefs.lib_frac_chunk_constr_ident)
          ->
            Counted
              {
                constructor;
                value_projection = QualIdent.append ra Predefs.lib_frac_chunk_destr1_ident;
                amount_projection =
                  QualIdent.append ra Predefs.lib_frac_chunk_destr2_ident;
                value;
                amount;
                empty = empty chunk;
                zero = Expr.mk_real ~loc 0.;
                limit = Some (Expr.mk_real ~loc 1.);
                amount_first = false;
              }
        | _ -> if lattice then Lattice else Generic
      in
      (* A full fraction, or an exclusive chunk: two at one key are invalid. *)
      let exclusive =
        match (encoding, chunk) with
        | Counted { amount = App (Real q, [], _); _ }, _ -> Float.equal q 1.
        | _, App (DataConstr ctor, [ _ ], _) ->
            QualIdent.equal origin Predefs.lib_excl_mod_qual_ident
            && String.equal (Ident.name (QualIdent.unqualify ctor)) "excl"
        | _ -> false
      in
      { encoding; cancellative; exclusive; chunk }
  | PredicateResource name, Predicate { kind; constructor; outputs } ->
      let* typ = chunk_type (ProgUtils.get_pred_utils_rep_type name) in
      let chunk = ResourceDescriptor.chunk ~loc ~typ atom in
      let+ encoding =
        match (kind, outputs) with
        | Invariant, _ -> Rewriter.return (Persistent (empty chunk))
        | Pred, [] -> Rewriter.return Counter
        | Pred, _ ->
            let* amount_projection = ProgUtils.pred_ra_count_destr_qual_ident loc name in
            let+ value_projection = ProgUtils.pred_ra_val_destr_qual_ident loc name in
            Counted
              {
                constructor;
                value_projection;
                amount_projection;
                value = Expr.mk_tuple ~loc outputs;
                amount = Expr.mk_int ~loc 1;
                empty = empty chunk;
                zero = Expr.mk_int ~loc 0;
                limit = None;
                amount_first = true;
              }
        | _ -> Rewriter.return Generic
      in
      { encoding; cancellative = false; exclusive = false; chunk }
  | AtomicUpdateResource name, Atomic_update _ ->
      let+ typ = chunk_type (ProgUtils.get_au_utils_rep_type name) in
      let chunk = ResourceDescriptor.chunk ~loc ~typ atom in
      { encoding = Generic; cancellative = false; exclusive = false; chunk }
  | _ -> Error.internal_error loc "Mismatched resource family and payload"

(** [encoding] with [f] applied to the terms of a counted chunk. *)
let map_terms encoding ~f =
  match encoding with
  | Counted c -> Counted { c with value = f c.value; amount = f c.amount }
  | Persistent empty -> Persistent (f empty)
  | Generic | Lattice | Counter -> encoding

let apply ~loc fn args = Expr.mk_app ~loc ~typ:Type.bool (Var fn) args
let arithmetic ~loc op a b = Expr.mk_app ~loc ~typ:(Expr.to_type a) op [ a; b ]
let relation ~loc op a b = Expr.mk_app ~loc ~typ:Type.bool op [ a; b ]

let construct ~loc c value amount =
  Expr.mk_app ~loc ~typ:(Expr.to_type c.empty) (DataConstr c.constructor)
    (if c.amount_first then [ amount; value ] else [ value; amount ])

let projections ~loc c entry =
  ( Expr.mk_app ~loc ~typ:(Expr.to_type c.value) (DataDestr c.value_projection) [ entry ],
    Expr.mk_app ~loc ~typ:(Expr.to_type c.amount) (DataDestr c.amount_projection)
      [ entry ] )

let amount_valid ~loc c amount =
  Expr.mk_and ~loc
    (relation ~loc Gt amount c.zero
    :: Option.to_list
         (Option.map c.limit ~f:(fun limit -> relation ~loc Leq amount limit)))

(** That the valid [entry] holds [chunk], which a transfer takes out; [generic] gives it
    for an RA without a known chunk shape. *)
let consumption ~loc ~generic ~chunk encoding entry =
  match encoding with
  | Generic | Lattice -> generic ()
  | Persistent _ -> Expr.mk_eq ~loc entry chunk
  | Counter ->
      Expr.mk_and ~loc
        [ relation ~loc Geq entry chunk; relation ~loc Geq chunk (Expr.mk_int ~loc 0) ]
  | Counted c ->
      let value, amount = projections ~loc c entry in
      Expr.mk_and ~loc
        [
          Expr.mk_eq ~loc entry (construct ~loc c value amount);
          amount_valid ~loc c amount;
          amount_valid ~loc c c.amount;
          Expr.mk_eq ~loc value c.value;
          relation ~loc Geq amount c.amount;
        ]

(** What remains of [entry] once [chunk] is taken out; [generic] gives it for an RA
    without a known chunk shape. *)
let remainder ~loc ~generic ~chunk encoding entry =
  match encoding with
  | Generic -> generic ()
  | Lattice | Persistent _ -> entry
  | Counter -> arithmetic ~loc Minus entry chunk
  | Counted c ->
      let value, amount = projections ~loc c entry in
      Expr.mk_ite ~loc
        (Expr.mk_eq ~loc amount c.amount)
        c.empty
        (construct ~loc c value (arithmetic ~loc Minus amount c.amount))

(** When [chunk] can be added to [entry], and their composition; [generic] gives it for an
    RA without a known chunk shape. *)
let composition ~loc ~generic ~chunk encoding entry =
  match encoding with
  | Generic | Lattice -> (Expr.mk_bool ~loc true, generic ())
  | Persistent empty ->
      (Expr.mk_or ~loc [ Expr.mk_eq ~loc entry empty; Expr.mk_eq ~loc entry chunk ], chunk)
  | Counter ->
      ( Expr.mk_and ~loc
          [
            relation ~loc Geq entry (Expr.mk_int ~loc 0);
            relation ~loc Geq chunk (Expr.mk_int ~loc 0);
          ],
        arithmetic ~loc Plus entry chunk )
  | Counted c ->
      let value, amount = projections ~loc c entry in
      let empty = Expr.mk_eq ~loc entry c.empty in
      let total = arithmetic ~loc Plus (Expr.mk_ite ~loc empty c.zero amount) c.amount in
      ( Expr.mk_and ~loc
          [
            amount_valid ~loc c c.amount;
            amount_valid ~loc c total;
            Expr.mk_or ~loc
              [
                empty;
                Expr.mk_and ~loc
                  [
                    Expr.mk_eq ~loc entry (construct ~loc c value amount);
                    amount_valid ~loc c amount;
                    Expr.mk_eq ~loc value c.value;
                  ];
              ];
          ],
        construct ~loc c c.value total )

(** Whether [expr] reads no heap, so that it evaluates alike wherever its variables do. *)
let rec stable : expr -> bool = function
  | App ((Read | Own | AUPred _ | AUPredCommit _ | ExprExt _ | ResourceView _), _, _)
  | Binder _ ->
      false
  | App (Var name, args, _) ->
      let ident = QualIdent.unqualify name in
      (* FPU lowering can expose a heap lookup directly in a chunk. *)
      (not
         (String.is_suffix ident.ident_name ~suffix:"$Heap"
         || String.is_suffix ident.ident_name ~suffix:"$Heap2"))
      && List.for_all args ~f:stable
  | App (_, args, _) -> List.for_all args ~f:stable

(** An exhale of [old_chunk] fused with the inhale of a different [new_chunk] at the same
    key, which holds the valid [held]: the condition to assume, and the chunk that
    replaces [held] unless it stays. [rest] is [held] without [old_chunk], and [compose]
    gives the condition and result of adding [new_chunk] to a chunk. *)
let exchange ~loc ~rest ~compose ~old_chunk ~new_chunk old_encoding new_encoding held =
  match (old_encoding, new_encoding) with
  | Counted old, Counted incoming ->
      (* A changed value must agree with any unconsumed chunk. *)
      let value, amount = projections ~loc old held in
      let total =
        if Expr.alpha_equal old.amount incoming.amount then amount
        else
          arithmetic ~loc Plus (arithmetic ~loc Minus amount old.amount) incoming.amount
      in
      ( Expr.mk_and ~loc
          [
            amount_valid ~loc incoming incoming.amount;
            amount_valid ~loc incoming total;
            Expr.mk_or ~loc
              [ Expr.mk_eq ~loc amount old.amount; Expr.mk_eq ~loc value incoming.value ];
          ],
        Some (construct ~loc incoming incoming.value total) )
  | Persistent _, Persistent _ -> (Expr.mk_eq ~loc old_chunk new_chunk, None)
  | _ ->
      let condition, chunk = compose rest in
      (condition, Some chunk)
