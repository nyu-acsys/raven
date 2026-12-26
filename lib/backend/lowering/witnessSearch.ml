(** Candidate witnesses of the existentials of an assertion, from its equalities and from
    matching its resources against what the heap holds at their keys. *)

open Base
open Ast
open Ast.Expr
open Util
open GuardConditions

(** Choose a matching element without assuming the set contains one. *)
let singleton_choice (exists : var_decl list) concrete_set pattern =
  let open Rewriter.Syntax in
  let loc = Expr.to_loc pattern in
  let variable name typ =
    {
      Type.var_name = Ident.fresh loc name;
      var_loc = loc;
      var_type = typ;
      var_const = true;
      var_ghost = true;
      var_implicit = false;
    }
  in
  let* element_type = !Rewriter.expand_type_expr_ref (Expr.to_type pattern) in
  let result = variable "$set_element" element_type in
  let set_arg = variable "$set" (Type.set_typed element_type) in
  let existential id = List.exists exists ~f:(fun vd -> Ident.equal vd.var_name id) in
  let rec constraints selected pattern (arguments, occurrences, facts) =
    if not (Set.exists (Expr.local_vars pattern) ~f:existential) then
      let arg = variable "$known" (Expr.to_type pattern) in
      Some
        ( (arg, pattern) :: arguments,
          occurrences,
          Expr.mk_eq selected (Expr.from_var_decl arg) :: facts )
    else
      match pattern with
      | App (Var id, [], _) when existential (QualIdent.unqualify id) ->
          let id = QualIdent.unqualify id in
          begin match Map.find occurrences id with
          | None -> Some (arguments, Map.set occurrences ~key:id ~data:selected, facts)
          | Some previous ->
              Some (arguments, occurrences, Expr.mk_eq selected previous :: facts)
          end
      | App (Tuple, parts, _) ->
          List.foldi parts
            ~init:(Some (arguments, occurrences, facts))
            ~f:(fun index state part ->
              Option.bind state ~f:(fun state ->
                  constraints (Expr.mk_tuple_lookup selected index) part state))
      | _ -> None
  in
  match
    constraints (Expr.from_var_decl result) pattern ([], Map.empty (module Ident), [])
  with
  | None -> Rewriter.return None
  | Some (arguments, _, facts) ->
      let condition =
        Expr.mk_and
          (Expr.mk_eq
             (Expr.mk_maplookup (Expr.from_var_decl set_arg) (Expr.from_var_decl result))
             (Expr.mk_bool true)
          :: facts)
      in
      let existence = Expr.mk_binder ~loc Exists [ result ] condition in
      let arguments = (set_arg, concrete_set) :: List.rev arguments in
      let name = Ident.fresh_member loc HeapNames.set_choice_name in
      (* Funcs have total contracts, so that an element exists is a premise. *)
      let call_decl =
        Callable.mk_call_decl ~kind:Func ~name ~loc ~formals:(List.map arguments ~f:fst)
          ~returns:[ result ]
          ~postcond:[ Stmt.mk_spec (Expr.mk_impl existence condition) ]
          ()
      in
      let* module_name = Rewriter.current_module_name in
      let+ _ =
        Rewriter.introduce_typecheck_symbol ~loc ~f:Typing.check_symbol
          (Module.CallDef Callable.{ call_decl; call_def = FuncDef { func_body = None } })
      in
      Some
        (Expr.mk_app ~typ:element_type
           (Expr.Var (QualIdent.append module_name name))
           (List.map arguments ~f:snd))

(** A variable for the entries of an existential map [map_var], if it is one. *)
let entry_var (map_var : var_decl) : var_decl option =
  match map_var.var_type with
  | App (Map, [ _; value_type ], _) ->
      Some
        {
          map_var with
          var_name = Ident.fresh map_var.var_loc map_var.var_name.ident_name;
          var_type = value_type;
        }
  | _ -> None

(** [e] with each [map_var[key]] replaced by [entry], and whether there was one. *)
let read_entries ~(map_var : var_decl) ~(key : Ident.t) ~(entry : var_decl) (e : expr) :
    expr * bool =
  let rec replace e =
    match e with
    | Expr.App (MapLookUp, [ App (Var m, [], _); App (Var k, [], _) ], _)
      when QualIdent.(equal m (from_ident map_var.var_name) && equal k (from_ident key))
      ->
        (Expr.from_var_decl entry, true)
    | App (c, args, attr) ->
        let args, replaced = List.unzip (List.map args ~f:replace) in
        (App (c, args, attr), List.exists replaced ~f:Fn.id)
    | Binder _ -> (e, false)
  in
  replace e

let add_candidates conds found candidates =
  Map.fold found ~init:candidates ~f:(fun ~key ~data candidates ->
      Map.add_multi candidates ~key ~data:(conds, data))

(** The [candidates] for the existentials [exist_vars] extended with those that equalities
    and resources in [expr], which is required where [conds] hold, give them.
    [resource_fallback] adds guesses to the values that must match exactly. *)
let rec collect_candidates ~resource_fallback (exist_vars : var_decl list)
    (conds : conditions) (expr : expr) (candidates : (conditions * expr) list ident_map) :
    (conditions * expr) list ident_map Rewriter.t =
  let open Rewriter.Syntax in
  let collect = collect_candidates ~resource_fallback exist_vars in
  match expr with
  | App (And, es, _) ->
      Rewriter.List.fold_left es ~init:candidates ~f:(fun candidates e ->
          collect conds e candidates)
  | App (Impl, [ c; e ], _) -> collect (c :: conds) e candidates
  | App (Ite, [ c; e1; e2 ], _) ->
      let* candidates = collect (c :: conds) e1 candidates in
      collect (Expr.mk_not ~loc:(Expr.to_loc c) c :: conds) e2 candidates
  | App (Eq, [ left; right ], _) ->
      let* from_right = match_value ~resource_fallback exist_vars right left in
      let+ from_left = match_value ~resource_fallback exist_vars left right in
      candidates |> add_candidates conds from_right |> add_candidates conds from_left
  | App ((Var _ | Own | AUPred _ | AUPredCommit _), _ :: _, _) -> (
      match%bind ResourceDescriptor.decode expr with
      | None -> Rewriter.return candidates
      | Some atom ->
          let loc = Expr.to_loc expr in
          let held =
            Expr.mk_maplookup ~loc (ResourceDescriptor.view ~loc atom.resource) atom.key
          in
          let chunk = ResourceDescriptor.chunk ~loc atom in
          let+ found =
            match atom.payload with
            | Field _ ->
                match_fragment ~resource_fallback ~ra:atom.resource.ra exist_vars held
                  chunk
            | Predicate _ | Atomic_update _ ->
                match_value ~resource_fallback exist_vars held chunk
          in
          add_candidates conds found candidates)
  | _ -> Rewriter.return candidates

(** The values of [exists] for which [pattern], an element of a resource algebra, can be
    part of the element [held]. The type of [pattern] names the algebra, or else [ra]
    does: an algebra represented by a primitive type, such as [Int], leaves no name in it.
*)
and match_fragment ?ra ~resource_fallback (exists : var_decl list) (held : expr)
    (pattern : expr) : expr ident_map Rewriter.t =
  let open Rewriter.Syntax in
  let none = Map.empty (module Ident) in
  let* expanded =
    match pattern with
    | App (Var f, (_ :: _ as args), _) -> Rewriter.inline_func_body f args
    | _ -> Rewriter.return None
  in
  let ra =
    match Expr.to_type pattern with
    | App ((Var name | Data (name, _)), [], _) -> Some (QualIdent.pop name)
    | _ -> ra
  in
  match (expanded, pattern, ra) with
  | Some body, _, _ -> match_fragment ?ra ~resource_fallback exists held body
  | None, Binder (Compr, [ key ], _, body, _), _ ->
      comprehension_witnesses ~resource_fallback exists held key body
  | None, App ((DataConstr constr | Var constr), args, _), Some ra -> (
      (* Resolve before destructors are named after it: [ra] can name the algebra through a
         manifest field's module, and the backend keys on the name it is given. *)
      let* ra = Rewriter.resolve ra in
      let* origin, _, _ = Rewriter.find ra in
      let is_constr name = Ident.equal (QualIdent.unqualify constr) name in
      let project destr arg =
        Expr.mk_app ~typ:(Expr.to_type arg)
          (Expr.DataDestr (QualIdent.append ra destr))
          [ held ]
      in
      match args with
      | [ elements ]
        when QualIdent.(origin = Predefs.lib_auth_mod_qual_ident)
             && is_constr Predefs.lib_auth_fragment_constr_ident ->
          let is_fragment =
            Expr.mk_app ~typ:Type.bool
              (Expr.DataTest (QualIdent.append ra Predefs.lib_auth_fragment_constr_ident))
              [ held ]
          in
          match_fragment ~resource_fallback
            ~ra:(QualIdent.append ra Predefs.lib_auth_param_ident)
            exists
            (Expr.mk_ite is_fragment
               (project Predefs.lib_auth_fragment_destr1_ident elements)
               (project Predefs.lib_auth_frag_destr2_ident elements))
            elements
      | authority :: _
        when QualIdent.(origin = Predefs.lib_auth_mod_qual_ident)
             && List.exists ~f:is_constr
                  Predefs.
                    [
                      lib_auth_frag_constr_ident;
                      lib_auth_fun_ident;
                      lib_auth_full_fun_ident;
                    ] ->
          match_value ~resource_fallback exists
            (project Predefs.lib_auth_frag_destr1_ident authority)
            authority
      | [ value; fraction ]
        when Predefs.is_lib_frac_mod origin
             && is_constr Predefs.lib_frac_chunk_constr_ident ->
          (* The value must match exactly; the available fraction is only a guess. *)
          match_values ~resource_fallback exists
            ((project Predefs.lib_frac_chunk_destr1_ident value, value)
            ::
            (if resource_fallback then
               [ (project Predefs.lib_frac_chunk_destr2_ident fraction, fraction) ]
             else []))
      | _
        when QualIdent.(
               origin = Predefs.lib_agree_mod_qual_ident
               || origin = Predefs.lib_set_ra_mod_qual_ident) ->
          (* The held element itself is a candidate for any part of it. *)
          match_value ~resource_fallback exists held pattern
      | _ -> Rewriter.return none)
  | _ -> Rewriter.return none

(** The values of [exists] that make each pattern equal the value it is paired with; the
    first pair that determines one does. *)
and match_values ~resource_fallback exists (pairs : (expr * expr) list) :
    expr ident_map Rewriter.t =
  let open Rewriter.Syntax in
  Rewriter.List.fold_left pairs
    ~init:(Map.empty (module Ident))
    ~f:(fun found (value, pattern) ->
      let+ found' = match_value ~resource_fallback exists value pattern in
      Map.merge_skewed found found' ~combine:(fun ~key:_ first _ -> first))

(** The values of [exists] that make [pattern] equal [concrete_expr]. *)
and match_value ~resource_fallback (exists : var_decl list) (concrete_expr : expr)
    (pattern : expr) : expr ident_map Rewriter.t =
  let open Rewriter.Syntax in
  let none = Map.empty (module Ident) in
  let mentions_existential pattern =
    let vars = Expr.local_vars pattern in
    List.exists exists ~f:(fun vd -> Set.mem vars vd.var_name)
  in
  let match_singleton element =
    let* chosen = singleton_choice exists concrete_expr element in
    match chosen with
    | None -> Rewriter.return none
    | Some chosen -> match_value ~resource_fallback exists chosen element
  in
  match pattern with
  | App (((Plus | Minus) as operator), [ left; right ], attr)
    when Type.is_num (Expr.to_type concrete_expr) && Type.is_num attr.expr_type ->
      let invert target other operator first second =
        let target_vars = Expr.local_vars target in
        let other_vars = Expr.local_vars other in
        (* Invert only targets that occur on one side of this operation. *)
        let vars =
          List.filter exists ~f:(fun var ->
              Set.mem target_vars var.var_name && not (Set.mem other_vars var.var_name))
        in
        let typ = Type.join (Expr.to_type first) (Expr.to_type second) in
        if List.is_empty vars || not (Type.subtype_of typ (Expr.to_type target)) then
          Rewriter.return none
        else
          let inverse = Expr.mk_app ~loc:attr.expr_loc ~typ operator [ first; second ] in
          match_value ~resource_fallback vars inverse target
      in
      let* from_left =
        match operator with
        | Plus -> invert left right Minus concrete_expr right
        | _ -> invert left right Plus concrete_expr right
      in
      let+ from_right =
        match operator with
        | Plus -> invert right left Minus concrete_expr left
        | _ -> invert right left Minus left concrete_expr
      in
      Map.merge_skewed from_left from_right ~combine:(fun ~key:_ left _ -> left)
  | App (Uminus, [ operand ], attr)
    when Type.is_num (Expr.to_type concrete_expr)
         && Type.subtype_of (Expr.to_type concrete_expr) (Expr.to_type operand) ->
      match_value ~resource_fallback exists
        (Expr.mk_app ~loc:attr.expr_loc ~typ:(Expr.to_type concrete_expr) Uminus
           [ concrete_expr ])
        operand
  | App (Var x, [], _) ->
      Rewriter.return
        (if
           List.exists exists ~f:(fun vd ->
               QualIdent.equal (QualIdent.from_ident vd.var_name) x)
         then Map.singleton (module Ident) (QualIdent.unqualify x) concrete_expr
         else none)
  | App (Var singleton, [ element ], _)
    when resource_fallback
         && String.equal
              (Ident.name (QualIdent.unqualify singleton))
              (Expr.enumeration_name "{" ~singleton:true)
         && Type.is_set (Expr.to_type concrete_expr)
         && mentions_existential element ->
      let* original, _, _ = Rewriter.find singleton in
      if QualIdent.(pop original = Predefs.lib_sets_mod_qual_ident) then
        match_singleton element
      else Rewriter.return none
  | App (Enumeration "{", [ element ], _)
    when resource_fallback
         && Type.is_set (Expr.to_type concrete_expr)
         && mentions_existential element ->
      match_singleton element
  | App (Tuple, [ part ], _) -> match_value ~resource_fallback exists concrete_expr part
  | App (Tuple, parts, _) ->
      let* concrete_type = !Rewriter.expand_type_expr_ref (Expr.to_type concrete_expr) in
      let concrete_expr = Expr.set_type concrete_expr concrete_type in
      match_values ~resource_fallback exists
        (List.mapi parts ~f:(fun i part -> (Expr.mk_tuple_lookup concrete_expr i, part)))
  | App (DataConstr constr, (_ :: _ as args), _) ->
      let* destrs = ProgUtils.get_data_destrs_from_constr constr in
      let* selected =
        Rewriter.List.map destrs ~f:(fun destr ->
            let+ symbol = Rewriter.find_and_reify destr in
            match symbol with
            | DestrDef { destr_return_type; _ } ->
                Expr.mk_app ~typ:destr_return_type (Expr.DataDestr destr)
                  [ concrete_expr ]
            | _ ->
                Error.internal_error (Expr.to_loc pattern)
                  "expected a destructor definition")
      in
      match_values ~resource_fallback exists (List.zip_exn selected args)
  | _ -> Rewriter.return none

and comprehension_witnesses ~resource_fallback (exists : var_decl list)
    (concrete_expr : expr) (key : var_decl) (body : expr) : expr ident_map Rewriter.t =
  let open Rewriter.Syntax in
  let* map_type = !Rewriter.expand_type_expr_ref (Expr.to_type concrete_expr) in
  let concrete_expr = Expr.set_type concrete_expr map_type in
  let loc = Expr.to_loc body in
  let is_key = function
    | Expr.App (Var x, [], _) -> QualIdent.equal x (QualIdent.from_ident key.var_name)
    | _ -> false
  in
  let mentions_key e = Set.mem (Expr.local_vars e) key.var_name in
  let entry_at i = Expr.mk_maplookup ~loc concrete_expr i in
  match body with
  | App (Ite, [ App (Eq, [ l; r ], _); pattern; _ ], _)
    when (is_key l && not (mentions_key r)) || (is_key r && not (mentions_key l)) ->
      let i = if is_key l then r else l in
      let pattern =
        Expr.alpha_renaming pattern
          (Map.singleton (module QualIdent) (QualIdent.from_ident key.var_name) i)
      in
      match_fragment ~resource_fallback exists (entry_at i) pattern
  | App (Ite, [ _; pattern; _ ], _) ->
      Rewriter.List.fold_left exists
        ~init:(Map.empty (module Ident))
        ~f:(fun witnesses map_var ->
          match entry_var map_var with
          | Some entry ->
              let replaced, changed =
                read_entries ~map_var ~key:key.var_name ~entry pattern
              in
              if not changed then Rewriter.return witnesses
              else
                let* inner =
                  match_fragment ~resource_fallback [ entry ]
                    (entry_at (Expr.from_var_decl key))
                    replaced
                in
                begin match Map.find inner entry.var_name with
                | Some witness
                  when not
                         (List.exists exists ~f:(fun vd ->
                              Set.mem (Expr.local_vars witness) vd.var_name)) ->
                    let map =
                      Expr.mk_binder ~loc ~typ:map_var.var_type Compr [ key ] witness
                    in
                    Rewriter.return (Map.set witnesses ~key:map_var.var_name ~data:map)
                | _ -> Rewriter.return witnesses
                end
          | None -> Rewriter.return witnesses)
  | _ -> Rewriter.return (Map.empty (module Ident))
