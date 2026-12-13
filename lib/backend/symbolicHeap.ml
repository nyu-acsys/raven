(** The symbolic heap: ordered resource updates, and lookups of a key in them. *)

open Base
open Ast
open Expr
open Stmt

(* Use the same reified declaration as the SMT checker. A resource's nominal
   representation can differ from the sort used by its instantiated RA operations. *)
let with_declared_element_type (resource : ResourceDescriptor.t) =
  let open Rewriter.Syntax in
  let+ id = Rewriter.find_and_reify_var resource.id in
  { resource with element_type = id.var_decl.var_type }

let resource_view family =
  let open Rewriter.Syntax in
  let* resource =
    match family with
    | FieldResource field -> ResourceDescriptor.field field
    | PredicateResource pred -> ResourceDescriptor.predicate pred
    | AtomicUpdateResource proc -> ResourceDescriptor.atomic_update proc
  in
  with_declared_element_type resource

let is_permission_type typ = Type.equal (Type.set_ghost false typ) Type.perm
let is_permission expr = is_permission_type (Expr.to_type expr)

let decode_atom expr =
  let open Rewriter.Syntax in
  let* atom =
    match expr with
    | App ((Own | AUPred _ | AUPredCommit _), _, _) -> ResourceDescriptor.decode expr
    | App (Var name, _, _) when QualIdent.is_qualified name && is_permission expr ->
        ResourceDescriptor.decode expr
    | _ -> Rewriter.return None
  in
  Rewriter.Option.map atom ~f:(fun (atom : ResourceDescriptor.atom) ->
      let+ resource = with_declared_element_type atom.resource in
      { atom with resource })

let prepare_field_write ~loc field_write =
  let open Rewriter.Syntax in
  let* write = FieldAccess.prepare_write ~loc field_write in
  let+ resource = with_declared_element_type write.resource in
  { write with resource; chunk = Expr.set_type write.chunk resource.element_type }

(* Point writes replace an aggregate. An iterated transfer contributes a chunk at
   each key. A snapshot exhale frames by the saved aggregate at each key. *)
type update =
  | Point of { key : expr; value : expr; origin : expr option; exclusive : bool }
      (** [exclusive]: [value] is an exclusive chunk, so no other exclusive chunk of the
          family can be added at [key]. *)
  | Iterated of {
      operation : qual_ident;
      delta : qual_ident;
      definition : (var_decl * expr) option;
    }
  | Framed of entry list
      (** Only abort paths exhale a snapshot, and they end right after, so lookups never
          walk through a frame. *)
  | Version of { version : qual_ident; replaced : entry list }
      (** The family's chunk at each key is [version] there, defined by the [replaced]
          entries, which are kept for counterexamples only. *)

and entry = { family : resource_family; update : update }

type heap = entry list

let identity (resource : ResourceDescriptor.t) =
  Expr.mk_var ~typ:resource.element_type resource.id

let apply_ra ~loc (resource : ResourceDescriptor.t) op args =
  Expr.mk_app ~loc ~typ:resource.element_type (Var op) args

let valid_chunk ~loc (resource : ResourceDescriptor.t) chunk =
  Expr.mk_app ~loc ~typ:Type.bool (Var resource.valid) [ chunk ]

let rec lookup ~equality ~loc (resource : ResourceDescriptor.t) key = function
  | [] -> identity resource
  | entry :: rest when not (Expr.equal_resource_family resource.family entry.family) ->
      lookup ~equality ~loc resource key rest
  | { update = Point { key = at; value; _ }; _ } :: _ when Expr.alpha_equal key at ->
      value
  | { update = Point { key = at; value; _ }; _ } :: rest -> (
      match TermEquality.relate equality key at with
      | Equal -> value
      | Distinct -> lookup ~equality ~loc resource key rest
      | Unknown ->
          let previous = lookup ~equality ~loc resource key rest in
          Expr.mk_ite ~loc (Expr.mk_eq ~loc key at) value previous)
  | { update = Iterated { operation; delta; _ }; _ } :: rest ->
      apply_ra ~loc resource operation
        [ lookup ~equality ~loc resource key rest; apply_ra ~loc resource delta [ key ] ]
  | { update = Framed saved; _ } :: rest ->
      frame_at ~equality ~loc resource key rest saved
  | { update = Version { version; _ }; _ } :: _ -> apply_ra ~loc resource version [ key ]

and frame_at ~equality ~loc (resource : ResourceDescriptor.t) key current saved =
  apply_ra ~loc resource resource.frame
    [
      lookup ~equality ~loc resource key current; lookup ~equality ~loc resource key saved;
    ]

(** The updates [heap] was built from, with each version replaced by its entries. *)
let rec updates heap =
  List.concat_map heap ~f:(function
    | { update = Version { replaced; _ }; _ } -> updates replaced
    | entry -> [ entry ])

let family_entries family =
  List.filter ~f:(fun entry -> Expr.equal_resource_family family entry.family)

(** The keys of [family] whose chunk in [heap] is known to be exclusive: the latest point
    entry at the key is, and every later entry at a key not known distinct is too. *)
let exclusive_keys ~equality family heap =
  let rec collect keys shadowing = function
    | { update = Point { key; exclusive; _ }; _ } :: rest ->
        let shadowed =
          List.exists shadowing ~f:(fun (at, at_exclusive) ->
              Expr.alpha_equal key at
              || ((not at_exclusive) && not (TermEquality.distinct equality key at)))
        in
        let keys = if exclusive && not shadowed then key :: keys else keys in
        collect keys ((key, exclusive) :: shadowing) rest
    | { update = Iterated _ | Framed _ | Version _; _ } :: _ | [] -> keys
  in
  collect [] [] (family_entries family heap)

type support = Finite of expr list | Indexed of qual_ident

(* Outside finite support the aggregate is the identity. *)
let support heap =
  let rec collect keys = function
    | [] -> Finite keys
    | { update = Point { key; _ }; _ } :: rest -> collect (key :: keys) rest
    | { update = Iterated { delta; _ }; _ } :: _ -> Indexed delta
    | { update = Version { version; _ }; _ } :: _ -> Indexed version
    | { update = Framed saved; _ } :: rest -> (
        match collect keys saved with
        | Finite keys -> collect keys rest
        | Indexed _ as indexed -> indexed)
  in
  match collect [] heap with
  | Finite keys -> Finite (List.dedup_and_sort keys ~compare:Expr.compare)
  | Indexed _ as indexed -> indexed
