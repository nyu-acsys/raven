(** Whether two field names can denote the same field, now or in an instance of the
    enclosing modules. The answers are conservative: fields count as distinct only if they
    are in every instance. *)

open Base
open Ast

(** Whether no instantiation makes the expanded types [left] and [right] equal. *)
let rec distinct_types table (left : Type.t) (right : Type.t) =
  (* Expansion leaves the names of datatypes. *)
  let head : Type.t -> Type.constr = function
    | App ((Var name as constr), _, _) ->
        begin match SymbolTbl.resolve_and_find ~read_only:true name table with
        | Some
            (_, _, TypeDef { type_def_expr = Some (App ((Data _ as data), _, _)); _ }, _)
          ->
            data
        | _ -> constr
        end
    | App (constr, _, _) -> constr
  in
  let is_rigid : Type.constr -> bool = function
    | Int | Real | Bool | BitVec _ | Ref | Map | FinSet | Data _ | AtomicToken _ | Prod ->
        true
    | Num | Perm | Bot | Any | Var _ | Fld | TypeExt _ -> false
  in
  let variant_names = List.map ~f:(fun v -> Ident.name v.Type.variant_name) in
  let distinct_args () =
    let (Type.App (_, left_args, _)) = left and (Type.App (_, right_args, _)) = right in
    match List.exists2 left_args right_args ~f:(distinct_types table) with
    | Ok distinct -> distinct
    | Unequal_lengths -> true
  in
  let left_head = head left and right_head = head right in
  is_rigid left_head && is_rigid right_head
  &&
  match (left_head, right_head) with
  | Data (_, left), Data (_, right) ->
      not (List.equal String.equal (variant_names left) (variant_names right))
  | AtomicToken _, AtomicToken _ -> false
  | Int, Int | Real, Real | Bool, Bool | Ref, Ref -> false
  | BitVec left, BitVec right -> left <> right
  | Map, Map | FinSet, FinSet | Prod, Prod -> distinct_args ()
  | _ -> true

(** The name of the module or field that [name] denotes, also behind seals: a sealed
    module can rename a field, and offer lemmas that rely on it. *)
let canonical table name =
  SymbolTbl.identity ~preserve_abstract_owners:true ~implementation:true name table

(** The functor that [name] is an instance of, with its arguments. *)
let origin table name =
  SymbolTbl.application_origin name table
  |> Option.map ~f:(fun (functor_, args) -> (canonical table functor_, args))

let rec prefixes name =
  if QualIdent.is_qualified name then
    let parent = QualIdent.pop name in
    parent :: prefixes parent
  else []

(** What an instance or implementation of the enclosing modules can choose about a module
    or the fields in it. *)
type owner =
  | Declared
  | Chosen of QualIdent.t
      (** In this parameter, or abstract member of an interface, for which any module can
          stand. *)
  | Interface of QualIdent.t
      (** In this interface, whose implementations can rename its fields. *)

(* The members of an instance belong to whatever its functor does. *)
let rec owner table name =
  let owner_at name =
    match SymbolTbl.module_binding name table with
    | Some ({ mod_inst_def = None; _ }, _) -> Some (Chosen name)
    | Some _ -> None
    | None ->
        begin match SymbolTbl.resolve_and_find ~read_only:true name table with
        | Some (declared, target, ModDef module_, _)
          when module_.mod_decl.mod_decl_is_interface ->
            (* A parameter resolves to its interface. *)
            Some (if QualIdent.equal declared target then Interface name else Chosen name)
        | _ -> None
        end
  in
  let rec go = function
    | [] -> Declared
    | name :: enclosing ->
        begin match origin table name with
        | Some (functor_, _) -> owner table functor_
        | None ->
            begin match owner_at name with Some owner -> owner | None -> go enclosing
            end
        end
  in
  go (name :: prefixes name)

let is_generated name =
  let name = Ident.name (QualIdent.unqualify name) in
  List.exists [ ProgUtils.tp_mod_ident_prefix; ProgUtils.field_mod_ident_prefix ]
    ~f:(fun prefix -> String.is_prefix name ~prefix)

(* An instance made in a functor, whose arguments in the functor's own instances are not
   known. *)
let is_unknown_instance table name =
  String.is_prefix
    (Ident.name (QualIdent.unqualify name))
    ~prefix:ProgUtils.inst_mod_ident_prefix
  && Option.is_none (origin table name)

(** Whether the modules [left] and [right] differ in every instance. *)
let rec distinct_modules table left right =
  let left = canonical table left and right = canonical table right in
  let may_be_equal =
    match (owner table left, owner table right) with
    (* An implementation cannot replace the concrete modules in its interface. *)
    | Chosen left, Chosen right -> not (QualIdent.equal left right)
    | Chosen _, _ | _, Chosen _ -> true
    | (Declared | Interface _), (Declared | Interface _) -> false
  in
  (not
     (QualIdent.equal left right || may_be_equal
     || is_unknown_instance table left
     || is_unknown_instance table right))
  &&
  match (origin table left, origin table right) with
  | Some (left, left_args), Some (right, right_args) ->
      if QualIdent.equal left right then
        match
          List.exists2 left_args right_args ~f:(fun (_, left) (_, right) ->
              distinct_modules table left right)
        with
        | Ok distinct -> distinct
        | Unequal_lengths -> false
      else distinct_declarations table left right
  | Some _, None -> not (is_generated right)
  | None, Some _ -> not (is_generated left)
  | None, None ->
      if is_generated left && is_generated right then distinct_adapters table left right
      else distinct_declarations table left right

and distinct_declarations table left right =
  (not (Ident.equal (QualIdent.unqualify left) (QualIdent.unqualify right)))
  || QualIdent.is_qualified left && QualIdent.is_qualified right
     && distinct_modules table (QualIdent.pop left) (QualIdent.pop right)

(** Modules generated for arguments that are types, which differ if the types do. *)
and distinct_adapters table left right =
  let represented name =
    match SymbolTbl.resolve_and_find ~read_only:true name table with
    | Some (_, _, ModDef { mod_decl = { mod_decl_rep = Some rep; _ }; mod_def }, _) ->
        List.find_map mod_def ~f:(function
          | SymbolDef (TypeDef { type_def_name; type_def_expr; _ })
            when Ident.equal type_def_name rep ->
              type_def_expr
          | _ -> None)
    | _ -> None
  in
  match (represented left, represented right) with
  | Some left, Some right -> distinct_types table left right
  | _ -> false

(** Whether [name] is declared in [scope], through plain modules only. *)
let declared_within table scope name =
  let rec go name =
    QualIdent.equal name scope
    || QualIdent.is_qualified name
       && (not (is_generated name))
       && Option.is_none (SymbolTbl.module_binding name table)
       && Option.is_none (origin table name)
       && go (QualIdent.pop name)
  in
  go name

type relation = Same | Possibly_same | Distinct

(** How the fields [left] and [right] relate, given with their expanded types. The fields
    of one module, and those of the concrete modules in it, are distinct, see
    [Interfaces.check_renamed_fields]. *)
let relate table (left, left_type) (right, right_type) =
  let left = canonical table left and right = canonical table right in
  let module_of field =
    if QualIdent.is_qualified field then Some (QualIdent.pop field) else None
  in
  let owner_of field =
    Option.value_map (module_of field) ~default:Declared ~f:(owner table)
  in
  let is_within scope field =
    Option.exists (module_of field) ~f:(declared_within table scope)
  in
  let distinct_owners () =
    match (owner_of left, owner_of right) with
    | Declared, Declared -> distinct_declarations table left right
    (* The arguments of a module exist without its instance, so their fields are not the
       instance's own. *)
    | Chosen parameter, Declared ->
        QualIdent.is_qualified parameter && is_within (QualIdent.pop parameter) right
    | Declared, Chosen parameter ->
        QualIdent.is_qualified parameter && is_within (QualIdent.pop parameter) left
    | Chosen left_owner, Chosen right_owner | Interface left_owner, Interface right_owner
      ->
        QualIdent.equal left_owner right_owner && distinct_declarations table left right
    | Chosen _, Interface _ | Interface _, (Declared | Chosen _) | Declared, Interface _
      ->
        false
  in
  if QualIdent.equal left right then Same
  else if
    Option.equal QualIdent.equal (module_of left) (module_of right)
    || distinct_types table left_type right_type
    || distinct_owners ()
  then Distinct
  else Possibly_same

(** Whether the field [name] is, or may be chosen to be, one in a member of the module
    [scope] that satisfies [is_member]. *)
let may_be_nested table ~scope ~is_member name =
  let name = canonical table name in
  let rec is_nested name =
    match origin table name with
    | Some (functor_, _) -> is_nested functor_
    | None ->
        QualIdent.is_qualified name
        &&
        let parent = QualIdent.pop name in
        if QualIdent.equal parent scope then is_member (QualIdent.unqualify name)
        else is_nested parent
  in
  QualIdent.is_qualified name
  &&
  let module_ = QualIdent.pop name in
  is_nested module_
  ||
  match owner table module_ with
  (* An implementation can choose an abstract member, but not a parameter. *)
  | Chosen chosen -> Option.is_some (SymbolTbl.module_binding chosen table)
  | Declared | Interface _ -> false

(** The first two of [fields] that may be the same, in order, with how they relate. *)
let find_overlap table fields =
  let rec go earlier = function
    | [] -> None
    | field :: rest ->
        let overlap =
          List.find_map (List.rev earlier) ~f:(fun other ->
              match relate table other field with
              | Distinct -> None
              | (Same | Possibly_same) as relation -> Some (fst other, fst field, relation))
        in
        if Option.is_some overlap then overlap else go (field :: earlier) rest
  in
  go [] fields
