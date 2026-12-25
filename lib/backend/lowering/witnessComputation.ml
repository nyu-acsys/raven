(** Computes witnesses and eliminates existential resource assertions. *)

open Base
open Ast
open Ast.Stmt
open Ast.Expr
open Util

type conditions = Expr.t list

(** The prefix of the variables that an unfold binds the existentials of a predicate
    instance to. A later fold of the instance uses them as its witnesses where the user
    gives none; witness computation replaces them by computed witnesses where it finds
    some. *)
let fallback_prefix = "$unfolded$"

let is_fallback (x : Ident.t) = String.is_prefix x.ident_name ~prefix:fallback_prefix

(** The prefix of the variables that a call binds the existentials of its callee's
    postconditions to. A later exhale or assertion uses them as witnesses, see
    [held_fallbacks]. *)
let returned_prefix = "$returned$"

(** The witness [guard ? a : b]. Witnesses of one existential may spell its type
    differently, as an alias and its definition, whose join is [Any]: it then has [b]'s
    type. *)
let witness_ite ?loc guard a b =
  let ite = Expr.mk_ite ?loc guard a b in
  if Type.equal (Expr.to_type ite) Type.any then Expr.set_type ite (Expr.to_type b)
  else ite

type fallback = { existential : Ident.t; value : expr; origin : string }
(** A witness of [existential] for where none is computed: [value], described by [origin].
*)

(** The prefix of the existentials that a fold's fallback witnesses become again, apart
    from every name of the program. *)
let abstracted_prefix = "$abstracted$"

(** The name of the existential [x], as the user wrote it. *)
let source_name (x : Ident.t) =
  Option.value
    (String.chop_prefix (Ident.name x) ~prefix:abstracted_prefix)
    ~default:(Ident.name x)

(** [expr] with the existentials [vds] bound where the original existentials were: around
    the smallest part of it, through conjunctions, conditionals and implications, that
    contains all occurrences of each. *)
let rec requantify ~loc (vds : var_decl list) (expr : expr) : expr =
  let occurs e (vd : var_decl) = Set.mem (Expr.local_vars e) vd.var_name in
  let here vds e = match vds with [] -> e | _ -> Expr.mk_binder ~loc Exists vds e in
  let vds = List.filter vds ~f:(occurs expr) in
  match (vds, expr) with
  | [], _ -> expr
  | _, App (Ite, [ c; a; b ], attr) ->
      let shared, rest =
        List.partition_tf vds ~f:(fun vd -> occurs c vd || (occurs a vd && occurs b vd))
      in
      here shared
        (App
           ( Ite,
             [
               c;
               requantify ~loc (List.filter rest ~f:(occurs a)) a;
               requantify ~loc (List.filter rest ~f:(occurs b)) b;
             ],
             attr ))
  | _, App (And, args, attr) ->
      let shared, rest =
        List.partition_tf vds ~f:(fun vd -> List.count args ~f:(fun a -> occurs a vd) > 1)
      in
      here shared
        (Expr.mk_and ~loc:attr.expr_loc
           (List.map args ~f:(fun a -> requantify ~loc (List.filter rest ~f:(occurs a)) a)))
  | _, App (Impl, [ c; b ], attr) ->
      let shared, rest = List.partition_tf vds ~f:(occurs c) in
      here shared (App (Impl, [ c; requantify ~loc rest b ], attr))
  | _ -> here vds expr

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

(** Normalized guard literals, with contradictory paths removed syntactically. *)
let normalize_conditions conditions =
  let rec flatten positive expr =
    match (positive, expr) with
    | _, App (Not, [ expr ], _) -> flatten (not positive) expr
    | true, App (And, args, _) | false, App (Or, args, _) ->
        List.concat_map args ~f:(flatten positive)
    | _, App (Bool value, [], _) ->
        if Bool.equal positive value then [] else [ (true, Expr.mk_bool false) ]
    | _ -> [ (positive, expr) ]
  in
  let literals = List.concat_map conditions ~f:(flatten true) in
  let same (positive, expr) (other_positive, other) =
    Bool.equal positive other_positive && Expr.alpha_equal expr other
  in
  let literals =
    List.fold literals ~init:[] ~f:(fun distinct literal ->
        if List.exists distinct ~f:(same literal) then distinct else literal :: distinct)
    |> List.rev
  in
  let known expr =
    Option.map
      (List.find literals ~f:(fun (_, other) -> Expr.alpha_equal expr other))
      ~f:fst
  in
  let rec truth expr =
    let computed =
      match expr with
      | App (Bool value, [], _) -> Some value
      | App (Not, [ expr ], _) -> Option.map (truth expr) ~f:not
      | App (And, args, _) -> combine false args
      | App (Or, args, _) -> combine true args
      | _ -> None
    in
    Option.first_some computed (known expr)
  and combine decisive args =
    let values = List.map args ~f:truth in
    if List.exists values ~f:(Option.value_map ~default:false ~f:(Bool.equal decisive))
    then Some decisive
    else if List.for_all values ~f:Option.is_some then Some (not decisive)
    else None
  in
  let inconsistent =
    List.exists literals ~f:(fun (positive, expr) ->
        List.exists literals ~f:(fun (other_positive, other) ->
            (not (Bool.equal positive other_positive)) && Expr.alpha_equal expr other)
        || Option.value_map (truth expr) ~default:false ~f:(fun value ->
            not (Bool.equal positive value)))
  in
  if inconsistent then None
  else
    Some
      (List.map literals ~f:(fun (positive, expr) ->
           if positive then expr else Expr.mk_not ~loc:(Expr.to_loc expr) expr))

let conditions_imply context conditions =
  match normalize_conditions context with
  | None -> true
  | Some context ->
      List.for_all conditions ~f:(fun condition ->
          match normalize_conditions [ condition ] with
          | None -> false
          | Some literals ->
              List.for_all literals ~f:(fun literal ->
                  List.exists context ~f:(Expr.alpha_equal literal)))

(** Rewrites the tests of a condition for the second of a data type's two constructors to
    negated tests for the first, so that either test decides the other. *)
let current_test_normalizer : (expr -> expr) Rewriter.t =
  let open Rewriter.Syntax in
  let+ tbl = Rewriter.get_table in
  let find name = SymbolTbl.resolve_and_find ~read_only:true name tbl in
  let other_constructor constr =
    match find constr with
    | Some (_, _, Module.ConstrDef { constr_return_type = App (Var typ, _, _); _ }, _) ->
        let sibling = QualIdent.append (QualIdent.pop constr) in
        begin match find (sibling (QualIdent.unqualify typ)) with
        | Some
            ( _,
              _,
              Module.TypeDef
                { type_def_expr = Some (App (Data (_, [ first; second ]), _, _)); _ },
              _ )
          when Ident.equal second.variant_name (QualIdent.unqualify constr) ->
            Some (sibling first.variant_name)
        | _ -> None
        end
    | _ -> None
  in
  let rec normalize expr =
    match expr with
    | App (DataTest constr, [ arg ], attr) ->
        Option.value_map (other_constructor constr) ~default:expr ~f:(fun other ->
            Expr.mk_not ~loc:(Expr.to_loc expr) (App (DataTest other, [ arg ], attr)))
    | App (((Not | And | Or | Impl) as c), args, attr) ->
        App (c, List.map args ~f:normalize, attr)
    | _ -> expr
  in
  normalize

let resolve_dependencies (vars : var_decl list) (outer_conds : conditions)
    (candidates : (conditions * expr) list ident_map) =
  let existential_vars =
    Set.of_list (module Ident) (List.map vars ~f:(fun v -> v.Type.var_name))
  in
  let dependencies (conds, witness) =
    List.fold conds ~init:(Expr.local_vars witness) ~f:(fun vars cond ->
        Set.union vars (Expr.local_vars cond))
    |> Set.inter existential_vars
  in
  let same_choice (conditions, value) (other_conditions, other_value) =
    Expr.alpha_equal value other_value
    && List.length conditions = List.length other_conditions
    && conditions_imply conditions other_conditions
  in
  let deduplicate choices =
    List.fold choices ~init:[] ~f:(fun distinct choice ->
        if List.exists distinct ~f:(same_choice choice) then distinct
        else choice :: distinct)
    |> List.rev
  in
  (* Expand each branch independently so opposite dependency orders cannot form a
     cycle through the global skolem substitution. *)
  let rec resolve visiting context var =
    if Set.mem visiting var then []
    else
      match Map.find candidates var with
      | None ->
          let vd = List.find_exn vars ~f:(fun vd -> Ident.equal vd.var_name var) in
          [ ([], Expr.from_var_decl vd) ]
      | Some choices ->
          let visiting = Set.add visiting var in
          let covered, conditional =
            List.partition_tf choices ~f:(fun (conds, _) ->
                conditions_imply context conds)
          in
          let expanded =
            List.concat_map covered ~f:(expand visiting context) |> deduplicate
          in
          let total =
            List.filter expanded ~f:(fun (conds, _) -> conditions_imply context conds)
          in
          if not (List.is_empty total) then total
          else
            deduplicate
              (expanded @ List.concat_map conditional ~f:(expand visiting context))
  and expand visiting context (conds, witness) =
    match normalize_conditions (outer_conds @ conds) with
    | None -> []
    | Some conds ->
        let vars = Set.to_list (dependencies (conds, witness)) in
        let rec substitute conds witness = function
          | [] -> [ (conds, witness) ]
          | var :: rest ->
              begin match normalize_conditions (context @ conds) with
              | None -> []
              | Some active ->
                  begin match resolve visiting active var with
                  | [] -> []
                  | choices ->
                      (* A piecewise dependency avoids enumerating products of
                         independent branch choices. Its guard retains coverage. *)
                      let value =
                        let default = snd (List.last_exn choices) in
                        List.fold_right choices ~init:default
                          ~f:(fun (guard, value) rest ->
                            witness_ite (Expr.mk_and guard) value rest)
                      in
                      let required =
                        if
                          List.exists choices ~f:(fun (guard, _) ->
                              conditions_imply active guard)
                        then []
                        else
                          [
                            Expr.mk_or
                              (List.map choices ~f:(fun (guard, _) -> Expr.mk_and guard));
                          ]
                      in
                      let substitution =
                        Map.singleton (module QualIdent) (QualIdent.from_ident var) value
                      in
                      let conds =
                        List.map (conds @ required) ~f:(fun condition ->
                            Expr.alpha_renaming condition substitution)
                      in
                      let witness = Expr.alpha_renaming witness substitution in
                      begin match normalize_conditions conds with
                      | None -> []
                      | Some conds -> substitute conds witness rest
                      end
                  end
              end
        in
        substitute conds witness vars
  in
  Map.filter_mapi candidates ~f:(fun ~key ~data:_ ->
      match resolve (Set.empty (module Ident)) outer_conds key with
      | [] -> None
      | choices -> Some choices)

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

(** [e] with the existential map [map_var] moved into the one quantifier [forall k] that
    reads it, if it reads it only as [map_var[k]]: [exists m :: A && forall k :: P(m[k])]
    is [A && forall k :: exists v :: P(v)], whose witnesses are those of the entries. *)
let push_map_existential (map_var : var_decl) (e : expr) : expr option =
  let occurs e = Set.mem (Expr.local_vars e) map_var.var_name in
  match entry_var map_var with
  | Some entry ->
      let rec under_guards key body =
        match body with
        | Expr.App (Impl, [ c; b ], attr) when not (occurs c) ->
            Expr.App (Impl, [ c; under_guards key b ], attr)
        (* Another map's entries, moved here before: this one's join them. *)
        | Expr.Binder (Exists, entries, trgs, b, attr)
          when not (List.exists (List.concat trgs) ~f:occurs) ->
            let b, _ = read_entries ~map_var ~key ~entry b in
            Expr.Binder (Exists, entries @ [ entry ], trgs, b, attr)
        | _ ->
            let body, _ = read_entries ~map_var ~key ~entry body in
            Expr.mk_binder ~loc:(Expr.to_loc body) Exists [ entry ] body
      in
      (* Moves the existential into the first quantifier that mentions it. *)
      let rec push moved e =
        match e with
        | _ when moved || not (occurs e) -> (moved, e)
        | Expr.Binder (Forall, [ key ], trgs, body, attr)
          when not (List.exists (List.concat trgs) ~f:occurs) ->
            (true, Binder (Forall, [ key ], trgs, under_guards key.var_name body, attr))
        | App (((And | Impl | Ite) as c), args, attr) ->
            let moved, args = List.fold_map args ~init:moved ~f:push in
            (moved, App (c, args, attr))
        | _ -> (moved, e)
      in
      let moved, e = push false e in
      Option.some_if (moved && not (occurs e)) e
  | None -> None

type witness = {
  value : expr;  (** The variable that stands for the existential. *)
  definition : expr option;  (** Its value, if the candidates determine it. *)
}

type elimination = {
  expr : expr;  (** The expression without its existentials. *)
  definitions : expr list;  (** Assumptions that define the witnesses in it. *)
  notes : Error.t list;
      (** On existentials whose witnesses are unknown or fall back, for the error reported
          if the expression does not hold. *)
  witnesses : witness ident_map;  (** Of the existentials outside universal quantifiers. *)
}

let no_elimination expr =
  { expr; definitions = []; notes = []; witnesses = Map.empty (module Ident) }

(** The eliminations [parts] of the parts of [expr]. *)
let combine_eliminations expr parts =
  {
    expr;
    definitions = List.concat_map parts ~f:(fun part -> part.definitions);
    notes = List.concat_map parts ~f:(fun part -> part.notes);
    witnesses =
      List.fold parts
        ~init:(Map.empty (module Ident))
        ~f:(fun witnesses part ->
          Map.merge_skewed witnesses part.witnesses ~combine:(fun ~key:_ first _ -> first));
  }

(** [expr] with nested existentials, also those in conjunctions, conditionals and
    implications below it, bound at once if it is an existential. *)
let flatten_existentials (expr : expr) : expr =
  let rec flatten expr =
    match expr with
    | Expr.Binder (Exists, vds, trgs, e, _) ->
        let vds', trgs', e = flatten e in
        (vds @ vds', trgs @ trgs', e)
    | App (And, exprs, attr) ->
        let vds, trgs, exprs = List.unzip3 (List.map exprs ~f:flatten) in
        (List.concat vds, List.concat trgs, Expr.mk_and ~loc:attr.expr_loc exprs)
    | App (Impl, [ c; e ], attr) ->
        let vds, trgs, e = flatten e in
        (vds, trgs, Expr.mk_impl ~loc:attr.expr_loc c e)
    | App (Ite, [ c; e1; e2 ], attr) ->
        let vds1, trgs1, e1 = flatten e1 in
        let vds2, trgs2, e2 = flatten e2 in
        (vds1 @ vds2, trgs1 @ trgs2, Expr.mk_ite ~loc:attr.expr_loc c e1 e2)
    | _ -> ([], [], expr)
  in
  match expr with
  | Binder (Exists, _, _, _, attr) ->
      let vds, trgs, e = flatten expr in
      Binder (Exists, vds, trgs, e, attr)
  | _ -> expr

(** Whether [choices], candidate values with the conditions they apply under, leave a
    witness undetermined. *)
let undetermined choices =
  List.for_all choices ~f:(fun (conds, _) -> not (List.is_empty conds))

(** [choices] and the lower-ranking choices [others], which apply only where none of
    [choices] does. *)
let add_lower_ranking ~loc choices others =
  let uncovered =
    List.map choices ~f:(fun (conds, _) -> Expr.mk_not ~loc (Expr.mk_and ~loc conds))
  in
  choices @ List.map others ~f:(fun (conds, value) -> (uncovered @ conds, value))

(** The value that [choices] give a witness, [default] where none applies or two that do
    differ. The latter leaves both sides of a conflict to be reported as failing. *)
let choose_value ~loc ~default choices =
  let rec conflicts = function
    | [] -> []
    | (conds, value) :: rest ->
        List.filter_map rest ~f:(fun (conds', value') ->
            if Expr.alpha_equal value value' then None
            else
              Option.map
                (normalize_conditions (conds @ conds'))
                ~f:(fun both ->
                  Expr.mk_impl ~loc (Expr.mk_and ~loc both) (Expr.mk_eq ~loc value value')))
        @ conflicts rest
  in
  (* [failed]: the negated conditions of the choices before. *)
  let rec first_applicable failed = function
    | [] -> default
    | (conds, value) :: _ when conditions_imply failed conds -> value
    | (conds, value) :: rest ->
        let cond = Expr.mk_and ~loc conds in
        witness_ite ~loc cond value
          (first_applicable (Expr.mk_not ~loc cond :: failed) rest)
  in
  let value = first_applicable [] choices in
  match conflicts choices with
  | [] -> value
  | agreements -> witness_ite ~loc (Expr.mk_and ~loc agreements) value default

let add_candidates conds found candidates =
  Map.fold found ~init:candidates ~f:(fun ~key ~data candidates ->
      Map.add_multi candidates ~key ~data:(conds, data))

(** [expr] with its existentials replaced by witnesses. [fallbacks] are witnesses of
    existentials outside any universal quantifier, used where none is computed. *)
let rec eliminate_existentials ?(fallbacks = []) (expr : expr) : elimination Rewriter.t =
  eliminate ~fallbacks [] [] expr

(** [eliminate_existentials] below the universally quantified variables [univ_vars] and
    where [conds] hold. *)
and eliminate ?(fallbacks = []) (univ_vars : var_decl list) (conds : conditions)
    (expr : expr) : elimination Rewriter.t =
  let open Rewriter.Syntax in
  if%bind ProgUtils.is_expr_pure expr then Rewriter.return (no_elimination expr)
  else
    match expr with
    | App (Ite, [ c; e1; e2 ], attr) ->
        let* e1 = eliminate ~fallbacks univ_vars (c :: conds) e1 in
        let not_c = Expr.mk_not ~loc:(Expr.to_loc c) c in
        let+ e2 = eliminate ~fallbacks univ_vars (not_c :: conds) e2 in
        combine_eliminations (Expr.App (Ite, [ c; e1.expr; e2.expr ], attr)) [ e1; e2 ]
    | App (Impl, [ c; e ], attr) ->
        let+ e = eliminate ~fallbacks univ_vars (c :: conds) e in
        { e with expr = App (Impl, [ c; e.expr ], attr) }
    | App (And, es, attr) ->
        let+ es = Rewriter.List.map es ~f:(eliminate ~fallbacks univ_vars conds) in
        combine_eliminations
          (Expr.mk_and ~loc:attr.expr_loc (List.map es ~f:(fun e -> e.expr)))
          es
    | Binder (Forall, vds, trgs, e, attr) ->
        let+ e = eliminate (univ_vars @ vds) conds e in
        { e with expr = Binder (Forall, vds, trgs, e.expr, attr) }
    | _ -> eliminate_exists ~fallbacks univ_vars conds expr

and eliminate_exists ~fallbacks (univ_vars : var_decl list) (univ_conds : conditions)
    (expr : expr) : elimination Rewriter.t =
  let fallback (vd : var_decl) =
    List.find fallbacks ~f:(fun f -> Ident.equal f.existential vd.var_name)
  in
  (* Existential maps without fallbacks move into the quantifiers that read them. *)
  let expr =
    match flatten_existentials expr with
    | Binder (Exists, vds, trgs, e, attr) ->
        let vds, e =
          List.fold vds ~init:([], e) ~f:(fun (kept, e) vd ->
              match
                if Option.is_some (fallback vd) then None else push_map_existential vd e
              with
              | Some e -> (kept, e)
              | None -> (vd :: kept, e))
        in
        if List.is_empty vds then e else Binder (Exists, List.rev vds, trgs, e, attr)
    | expr -> expr
  in
  match expr with
  | Binder (Forall, _, _, _, _) | App ((And | Impl | Ite), _, _) ->
      (* All existentials moved into quantifiers *)
      eliminate ~fallbacks univ_vars univ_conds expr
  | Binder (Exists, vds, _, e, attr) ->
      let fallbacks =
        if List.is_empty univ_vars then
          List.filter_map vds ~f:(fun vd ->
              Option.map (fallback vd) ~f:(fun f -> (vd, f)))
        else []
      in
      replace_existentials ~loc:attr.expr_loc ~fallbacks univ_vars univ_conds vds e
  | _ -> Rewriter.return (no_elimination expr)

(** [exists vds :: e] with [vds] replaced by witnesses, falling back to [fallbacks]. *)
and replace_existentials ~loc ~fallbacks univ_vars univ_conds (vds : var_decl list)
    (e : expr) : elimination Rewriter.t =
  let open Rewriter.Syntax in
  let search ~resource_fallback vars =
    collect_candidates ~resource_fallback vars [] e (Map.empty (module Ident))
  in
  let choices candidates (vd : var_decl) = Map.find_multi candidates vd.var_name in
  let unsolved candidates vd = undetermined (choices candidates vd) in
  let* exact = search ~resource_fallback:false vds in
  let exact = resolve_dependencies vds univ_conds exact in
  (* Set-member choices and available permissions are guesses, unlike exact values, and
     fallbacks rank below both. *)
  let* candidates =
    match List.filter vds ~f:(unsolved exact) with
    | [] -> Rewriter.return exact
    | vars ->
        let+ guesses = search ~resource_fallback:true vars in
        Map.merge_skewed exact guesses ~combine:(fun ~key:_ -> add_lower_ranking ~loc)
  in
  let fallen_back = List.filter fallbacks ~f:(fun (vd, _) -> unsolved candidates vd) in
  let candidates =
    List.fold fallen_back ~init:candidates ~f:(fun candidates (vd, { value; _ }) ->
        Map.set candidates ~key:vd.var_name
          ~data:(add_lower_ranking ~loc (choices candidates vd) [ ([], value) ]))
  in
  let candidates = resolve_dependencies vds univ_conds candidates in
  let selected = Set.of_list (module Ident) (Map.keys candidates) in
  let* () =
    let dependent (conds, value) =
      List.exists (value :: conds) ~f:(fun e ->
          not (Set.are_disjoint selected (Expr.local_vars e)))
    in
    if Map.exists candidates ~f:(List.exists ~f:dependent) then
      Error.internal_error loc "Witness resolution left dependent selected witnesses"
    else Rewriter.return ()
  in
  (* Each existential becomes a variable, or, under quantifiers, an entry of a map. *)
  let* values =
    Rewriter.List.map vds ~f:(fun vd ->
        let name = Ident.fresh loc ("$witness$" ^ Ident.to_string vd.var_name) in
        let var_type, value =
          match univ_vars with
          | [] -> (vd.var_type, Expr.from_var_decl)
          | _ ->
              let key = Expr.mk_tuple (List.map univ_vars ~f:Expr.from_var_decl) in
              let key_type =
                Type.mk_prod loc (List.map univ_vars ~f:(fun vd -> vd.Type.var_type))
              in
              ( Type.mk_map loc key_type vd.var_type,
                fun map -> Expr.mk_maplookup (Expr.from_var_decl map) key )
        in
        let var_decl = { vd with var_name = name; var_type; var_const = true } in
        let+ _ =
          Rewriter.introduce_typecheck_symbol ~loc ~f:Typing.check_symbol
            (Module.VarDef { var_decl; var_init = None; var_is_free = MachineFree })
        in
        value var_decl)
  in
  let substitution =
    List.fold2_exn vds values
      ~init:(Map.empty (module QualIdent))
      ~f:(fun map vd value ->
        Map.set map ~key:(QualIdent.from_ident vd.var_name) ~data:value)
  in
  let substitute expr = Expr.alpha_renaming expr substitution in
  let definitions =
    List.map2_exn vds values ~f:(fun vd default ->
        (* Values can still mention existentials that have no candidates. *)
        choices candidates vd
        |> List.map ~f:(fun (conds, value) ->
            (List.map conds ~f:substitute, substitute value))
        |> choose_value ~loc ~default)
  in
  let notes =
    let occurring = Expr.local_vars e in
    List.filter_map vds ~f:(fun vd ->
        (* The value of an existential that does not occur has no influence. *)
        Option.some_if
          (List.is_empty (choices candidates vd) && Set.mem occurring vd.var_name)
          ( Error.RelatedLoc,
            vd.var_loc,
            Printf.sprintf
              "No witness could be computed for %s, so it was treated as an arbitrary \
               value"
              (Ident.name vd.var_name) ))
    @ List.map fallen_back ~f:(fun (vd, { origin; _ }) ->
        ( Error.RelatedLoc,
          vd.var_loc,
          Printf.sprintf "No witness could be computed for %s, so %s was used"
            (source_name vd.var_name) origin ))
  in
  let equations =
    List.filter_map (List.zip_exn values definitions) ~f:(fun (value, definition) ->
        if Expr.alpha_equal value definition then None
        else
          let equation = Expr.mk_eq ~loc value definition in
          Some
            (if List.is_empty univ_vars then equation
             else Expr.mk_binder ~loc Forall univ_vars equation))
  in
  let witnesses =
    if not (List.is_empty univ_vars) then Map.empty (module Ident)
    else
      List.map3_exn vds values definitions ~f:(fun vd value definition ->
          let names_itself =
            not (Set.are_disjoint (Expr.local_vars value) (Expr.local_vars definition))
          in
          ( vd.var_name,
            { value; definition = Option.some_if (not names_itself) definition } ))
      |> Map.of_alist_reduce (module Ident) ~f:(fun first _ -> first)
  in
  let+ rest = eliminate univ_vars univ_conds (substitute e) in
  combine_eliminations rest.expr
    [ { expr = e; definitions = equations; notes; witnesses }; rest ]

(** The [candidates] for the existentials [exist_vars] extended with those that equalities
    and resources in [expr], which is required where [conds] hold, give them.
    [resource_fallback] adds guesses to the values that must match exactly. *)
and collect_candidates ~resource_fallback (exist_vars : var_decl list)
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

(** The statement [spec] of [kind] with its existentials eliminated as [elimination] says,
    after the definitions of their witnesses. Notes on the witnesses are added to the
    errors [spec] reports if it fails, or are warnings if it reports none of its own. *)
let eliminated_stmt ~loc kind (spec : Stmt.spec) (elimination : elimination) :
    Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  let { expr; definitions; notes; _ } = elimination in
  let+ () =
    if List.is_empty spec.spec_error then
      Rewriter.List.iter notes ~f:(fun (_, loc, msg) -> Rewriter.warning loc msg)
    else Rewriter.return ()
  in
  let spec_error =
    match spec.spec_error with
    | [] -> []
    | errors -> errors @ List.map notes ~f:Stmt.mk_const_spec_error
  in
  let definitions =
    List.map definitions
      ~f:
        (Stmt.mk_assume_expr ~loc
           ~cmnt:"Witness binding `assume`, for existentials of the next statement.")
  in
  let stmt =
    {
      Stmt.stmt_desc = Basic (Spec (kind, { spec with spec_form = expr; spec_error }));
      stmt_loc = loc;
    }
  in
  Stmt.mk_block_stmt ~loc (definitions @ [ stmt ])

(** What a resource comes from: a statement, a resource in it, and that one's position. *)
module Origin = struct
  module T = struct
    type t = Loc.t * Loc.t * int [@@deriving compare, sexp_of]
  end

  include T
  include Comparator.Make (T)
end

type resource = {
  atom : expr;
  guards : expr list;
  quantified : var_decl list;
  inner : expr list;
  bound : var_decl list;
  inner_bound : var_decl list;
}
(** A resource of an assertion: if [guards] hold, [atom] for all values of the variables
    [quantified], if any, where [inner] holds. [bound] are the existentials outside the
    quantifier that these mention, and [inner_bound] those inside it. *)

type held = { resource : resource; held_loc : Loc.t; origin : Origin.t }
(** A resource without existentials inhaled at [held_loc], by a precondition, a call or an
    unfold. Entries with the same [origin] name the same resource, such as through a
    copied variable. *)

let has_existentials (r : resource) =
  not (List.is_empty r.bound && List.is_empty r.inner_bound)

let resource_exprs (r : resource) = (r.atom :: r.guards) @ r.inner

let map_resource (r : resource) ~f =
  { r with atom = f r.atom; guards = List.map r.guards ~f; inner = List.map r.inner ~f }

let map_held (h : held) ~f = { h with resource = map_resource h.resource ~f }

(** [r] without its guards as one expression, to compare resources up to the names of
    their variables. *)
let resource_form (r : resource) =
  if List.is_empty r.quantified then r.atom
  else
    let loc = Expr.to_loc r.atom in
    Expr.mk_binder ~loc Forall r.quantified
      (Expr.mk_impl ~loc (Expr.mk_and ~loc r.inner) r.atom)

let is_resource (expr : expr) =
  Type.equal (Expr.to_type expr |> Type.set_ghost false) Type.perm

(** The resources of [expr] under at most one universal quantifier. Of those under one,
    only predicate instances: field resources are left to the witnesses computed entry by
    entry, from the heap. *)
let resources (expr : expr) : resource list =
  let rec collect (context : resource) (expr : expr) =
    let plain = List.is_empty context.quantified in
    let under guard =
      if plain then { context with guards = guard :: context.guards }
      else { context with inner = guard :: context.inner }
    in
    match expr with
    | Binder (Exists, vds, _, e, _) ->
        collect
          (if plain then { context with bound = vds @ context.bound }
           else { context with inner_bound = vds @ context.inner_bound })
          e
    | Binder (Forall, vds, _, e, _) when plain ->
        collect { context with quantified = vds } e
    | Binder _ -> []
    | App (constr, _ :: _, _)
      when is_resource expr
           &&
           match constr with
           | Var _ -> true
           | Own | AUPredCommit _ -> plain
           | _ -> false ->
        let r = { context with atom = expr } in
        let mentioned =
          Set.union_list (module Ident) (List.map (resource_exprs r) ~f:Expr.local_vars)
        in
        let mentioned = List.filter ~f:(fun vd -> Set.mem mentioned vd.Type.var_name) in
        [ { r with bound = mentioned r.bound; inner_bound = mentioned r.inner_bound } ]
    | App (Ite, [ c; a; b ], _) -> collect (under c) a @ collect (under (Expr.mk_not c)) b
    | App (Impl, [ c; a ], _) -> collect (under c) a
    | App (_, es, _) -> List.concat_map es ~f:(collect context)
  in
  collect
    {
      atom = expr;
      guards = [];
      quantified = [];
      inner = [];
      bound = [];
      inner_bound = [];
    }
    expr

(** Whether [value] stays the value of what it names: it reads no resource, which may have
    changed since, and has no binders, such as comprehensions, whose copies the encoding
    need not prove equal. *)
let rec stable = function
  | Expr.Binder _ | App (ResourceView _, _, _) -> false
  | App (_, args, _) -> List.for_all args ~f:stable

(** [e] with the variables in [pinned] replaced by their values, which may name other
    pinned variables, such as a bound argument of an earlier call. *)
let named_by (pinned : (QualIdent.t * expr) list) (e : expr) : expr =
  let pinned = List.filter pinned ~f:(fun (_, value) -> stable value) in
  let values = Map.of_alist_reduce (module QualIdent) pinned ~f:(fun v _ -> v) in
  let rec named fuel e =
    let e' = Expr.alpha_renaming e values in
    if fuel = 0 || Expr.alpha_equal e e' then e' else named (fuel - 1) e'
  in
  named (List.length pinned) e

(** The resources held after [stmt], a basic statement, given those [held] before it: a
    cut ends them all, an inhale adds its resources, an assignment ends those that mention
    the assigned variables and copies those that mention a variable it copies. *)
let track_held (stmt : Stmt.t) (held : held list) : held list =
  match stmt.stmt_desc with
  | Basic (Spec (Cut _, _)) -> []
  | Basic (Spec (Inhale, spec)) ->
      List.filter_mapi (resources spec.spec_form) ~f:(fun i resource ->
          Option.some_if
            (not (has_existentials resource))
            {
              resource;
              held_loc = stmt.stmt_loc;
              origin = (stmt.stmt_loc, Expr.to_loc resource.atom, i);
            })
      @ held
  | _ ->
      let assigned = StructuredFlow.assigned_vars stmt in
      let mentions_any vars h =
        List.exists (resource_exprs h.resource) ~f:(fun e ->
            List.exists vars ~f:(Set.mem (Expr.local_vars e)))
      in
      let copies =
        match stmt.stmt_desc with
        | Basic (Assign { assign_lhs; assign_rhs; _ }) -> begin
            let rhs = match assign_rhs with App (Tuple, es, _) -> es | e -> [ e ] in
            match List.zip assign_lhs rhs with
            | Ok pairs ->
                List.fold pairs
                  ~init:(Map.empty (module QualIdent))
                  ~f:(fun renaming (x, e) ->
                    match e with
                    | App (Var y, [], _) when List.is_empty (QualIdent.path y) ->
                        Map.set renaming ~key:y
                          ~data:(Expr.mk_var ~typ:(Expr.to_type e) x)
                    | _ -> renaming)
            | Unequal_lengths -> Map.empty (module QualIdent)
          end
        | _ -> Map.empty (module QualIdent)
      in
      let copied =
        List.filter_map held ~f:(fun h ->
            Option.some_if
              (mentions_any (List.map (Map.keys copies) ~f:QualIdent.unqualify) h)
              (map_held h ~f:(fun e -> Expr.alpha_renaming e copies)))
      in
      copied @ List.filter held ~f:(fun h -> not (mentions_any assigned h))

(** The resources held after a branch on [test] whose arms leave [a] and [b] held: those
    of each arm, guarded by its condition, or, without a condition, those of both. *)
let join_held (test : expr option) (a : held list) (b : held list) : held list =
  let same h h' =
    Expr.alpha_equal (resource_form h.resource) (resource_form h'.resource)
    && List.equal Expr.alpha_equal h.resource.guards h'.resource.guards
  in
  let common = List.filter a ~f:(fun h -> List.exists b ~f:(same h)) in
  let only arm other guard =
    List.filter_map arm ~f:(fun h ->
        Option.some_if
          (not (List.exists other ~f:(same h)))
          { h with resource = { h.resource with guards = guard :: h.resource.guards } })
  in
  match test with
  | None -> common
  | Some test -> only a b test @ only b a (Expr.mk_not test) @ common

(** Witnesses of the existentials [vds] in the arguments of [atom] from the resource
    [held], with the conditions under which it is the same instance: that its other
    arguments are equal. [None] if it is another predicate or the arguments do not fit. *)
let held_witnesses ~expand ~printers (atom : expr) (vds : var_decl list) (held : expr) :
    ((Ident.t * expr) list * expr list) option =
  (* Tuples, such as an update's results, are matched by component. *)
  let rec arguments args1 args2 acc =
    List.fold2_exn args1 args2 ~init:acc ~f:(fun acc a h ->
        Option.bind acc ~f:(fun (binds, conds) ->
            let mentioned =
              List.filter vds ~f:(fun vd -> Set.mem (Expr.local_vars a) vd.var_name)
            in
            match (a, h) with
            | _ when List.is_empty mentioned ->
                if Expr.alpha_equal a h then Some (binds, conds)
                else Some (binds, Expr.mk_eq ~loc:(Expr.to_loc a) a h :: conds)
            | App (Tuple, parts1, _), App (Tuple, parts2, _)
              when List.length parts1 = List.length parts2 ->
                arguments parts1 parts2 (Some (binds, conds))
            | _ ->
                Option.map
                  (ExpressionMatching.match_up_expr ~expand ~printers a h mentioned)
                  ~f:(fun matched ->
                    ( Map.fold matched ~init:binds ~f:(fun ~key ~data:(_, value) binds ->
                          (key, value) :: binds),
                      conds ))))
  in
  match (atom, held) with
  | App (c1, args1, _), App (c2, args2, _)
    when Expr.equal_constr c1 c2 && List.length args1 = List.length args2 ->
      arguments args1 args2 (Some ([], []))
  | _ -> None

(** Witnesses of the existentials of [expr] outside universal quantifiers that are
    arguments of its resources, from the resources [held] before it: the values in the
    same arguments of the latest instance of the same predicate that is held, as its
    guards say, and whose other arguments are equal to the resource's. *)
let held_fallbacks ~expand ~printers (held : held list) (expr : expr) : fallback list =
  (* From a resource held under a quantifier over the same types: its variables renamed to
     those of [r], where no value depends on them. *)
  let candidate (r : resource) (h : held) =
    match List.zip h.resource.quantified r.quantified with
    | Unequal_lengths -> None
    | Ok pairs ->
        let same_types =
          List.for_all pairs ~f:(fun ((v : var_decl), (w : var_decl)) ->
              Type.equal v.var_type w.var_type)
        in
        let renaming =
          List.fold pairs
            ~init:(Map.empty (module QualIdent))
            ~f:(fun map ((v : var_decl), w) ->
              Map.set map
                ~key:(QualIdent.from_ident v.var_name)
                ~data:(Expr.from_var_decl w))
        in
        let names = List.map r.quantified ~f:(fun vd -> vd.var_name) in
        let independent e = not (List.exists names ~f:(Set.mem (Expr.local_vars e))) in
        Option.bind (Option.some_if same_types ()) ~f:(fun () ->
            held_witnesses ~expand ~printers r.atom r.bound
              (Expr.alpha_renaming h.resource.atom renaming))
        |> Option.bind ~f:(fun (binds, conds) ->
            Option.some_if
              (List.for_all conds ~f:independent
              && List.for_all binds ~f:(fun (_, value) -> independent value))
              (binds, h.resource.guards @ conds, h.held_loc))
  in
  let candidates =
    List.concat_map ~f:(fun r ->
        if List.is_empty r.bound then [] else List.filter_map held ~f:(candidate r))
  in
  (* Per existential, the latest unconditional candidate, which is held, or else its
     candidate values, the latest first. *)
  let by_existential candidates =
    List.fold candidates
      ~init:(Map.empty (module Ident))
      ~f:(fun map (binds, conds, held_loc) ->
        List.fold binds ~init:map ~f:(fun map (x, value) ->
            Map.update map x ~f:(fun choices ->
                match Option.value choices ~default:[] with
                | [ ([], _, _) ] as choices -> choices
                | _ when List.is_empty conds -> [ (conds, value, held_loc) ]
                | choices -> choices @ [ (conds, value, held_loc) ])))
  in
  let fallbacks candidates =
    Map.fold (by_existential candidates) ~init:[] ~f:(fun ~key ~data:choices fallbacks ->
        match List.rev choices with
        | [] -> fallbacks
        | (_, last, _) :: earlier ->
            let value =
              List.fold earlier ~init:last ~f:(fun value (conds, v, _) ->
                  witness_ite ~loc:(Expr.to_loc v) (Expr.mk_and conds) v value)
            in
            let lines =
              List.map choices ~f:(fun (_, _, loc) -> Int.to_string (Loc.start_line loc))
              |> List.dedup_and_sort ~compare:String.compare
            in
            {
              existential = key;
              value;
              origin =
                Printf.sprintf "the value of the instance held since line %s"
                  (String.concat ~sep:" or " lines);
            }
            :: fallbacks)
  in
  (* Instances held without a quantifier take precedence. *)
  let plain, quantified =
    List.partition_tf (resources expr) ~f:(fun r -> List.is_empty r.quantified)
  in
  let plain = fallbacks (candidates plain) in
  plain
  @ List.filter
      (fallbacks (candidates quantified))
      ~f:(fun f ->
        not (List.exists plain ~f:(fun p -> Ident.equal p.existential f.existential)))

(** The variables of [expr] outside the implicit arguments of predicate instances, which
    the heap encoding fixes. *)
let rec pinnable_vars (expr : expr) : (Ident.t, Ident.comparator_witness) Set.t Rewriter.t
    =
  let open Rewriter.Syntax in
  let union exprs =
    let+ sets = Rewriter.List.map exprs ~f:pinnable_vars in
    Set.union_list (module Ident) sets
  in
  match expr with
  | App (Var qual_ident, (_ :: _ as args), _) -> (
      let* symbol = Rewriter.find qual_ident in
      match Rewriter.Symbol.orig_symbol symbol with
      | CallDef
          { call_decl = { call_decl_kind = Pred | Invariant; call_decl_formals; _ }; _ }
        ->
          union (List.take args (List.length call_decl_formals))
      | _ -> union args)
  | App (_, [], _) -> Rewriter.return (Expr.local_vars expr)
  | App (_, args, _) -> union args
  | Binder (_, vds, _, body, _) ->
      let+ vars = pinnable_vars body in
      List.fold vds ~init:vars ~f:(fun vars vd -> Set.remove vars vd.var_name)

(** The variables of the existentials in [expr]. *)
let rec existentials (expr : expr) =
  match expr with
  | Binder (Exists, vds, _, e, _) -> vds @ existentials e
  | Binder (_, _, _, e, _) -> existentials e
  | App (_, es, _) -> List.concat_map es ~f:existentials

(** [expr] with the existentials that share a name with a variable of the resources [held]
    renamed apart, since their values may become the existentials' witnesses. *)
let rename_existentials_apart ~(held : held list) (expr : expr) : expr Rewriter.t =
  let open Rewriter.Syntax in
  let avoid =
    List.concat_map held ~f:(fun h ->
        List.map (resource_exprs h.resource) ~f:Expr.local_vars)
    |> Set.union_list (module Ident)
  in
  let rename_decl (vd : var_decl) =
    if not (Set.mem avoid vd.var_name) then Rewriter.return (vd, None)
    else
      let fresh = { vd with var_name = Ident.fresh vd.var_loc vd.var_name.ident_name } in
      let+ _ =
        Rewriter.introduce_symbol
          (Module.VarDef { var_decl = fresh; var_init = None; var_is_free = NotFree })
      in
      (fresh, Some (QualIdent.from_ident vd.var_name, Expr.from_var_decl fresh))
  in
  let rec rename (expr : expr) =
    match expr with
    | Binder (Exists, vds, trgs, e, attr) ->
        let* renamed = Rewriter.List.map vds ~f:rename_decl in
        let substitution =
          Map.of_alist_exn (module QualIdent) (List.filter_map renamed ~f:snd)
        in
        let+ e = rename e in
        let trgs =
          List.map trgs ~f:(List.map ~f:(fun t -> Expr.alpha_renaming t substitution))
        in
        Binder
          (Exists, List.map renamed ~f:fst, trgs, Expr.alpha_renaming e substitution, attr)
    | Binder (b, vds, trgs, e, attr) ->
        let+ e = rename e in
        Binder (b, vds, trgs, e, attr)
    | App (c, es, attr) ->
        let+ es = Rewriter.List.map es ~f:rename in
        App (c, es, attr)
  in
  if Set.is_empty avoid then Rewriter.return expr else rename expr

(** [stmt], a basic statement, with the witnesses of its existentials computed if it is an
    exhale or assertion, where [follows_assert] is the assertion right before it, if any,
    and [held] the resources held before it. *)
let rec rewrite_one ~follows_assert ~held (stmt : Stmt.t) : Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  let loc = Stmt.to_loc stmt in
  match stmt.stmt_desc with
  | Basic (Spec (Exhale, spec)) ->
      (* The fallback witnesses of a fold become existentials again, which keep them
         where no witness is computed. *)
      let* exhale_expr, fallbacks =
        let fallback_vars =
          Set.to_list (Set.filter (Expr.local_vars spec.spec_form) ~f:is_fallback)
        in
        if List.is_empty fallback_vars then Rewriter.return (spec.spec_form, [])
        else
          let* abstracted =
            Rewriter.List.map fallback_vars ~f:(fun x ->
                let* symbol = Rewriter.find (QualIdent.from_ident x) in
                let+ fallback = Rewriter.Symbol.reify_var_decl symbol in
                let name = String.chop_prefix_exn x.ident_name ~prefix:fallback_prefix in
                let existential =
                  {
                    fallback with
                    var_name = Ident.fresh loc (abstracted_prefix ^ name);
                    var_loc = loc;
                  }
                in
                (x, fallback, existential))
          in
          (* Declared, as the bound variables of predicate bodies are. *)
          let+ () =
            Rewriter.List.iter abstracted ~f:(fun (_, _, var_decl) ->
                let+ _ =
                  Rewriter.introduce_symbol
                    (Module.VarDef { var_decl; var_init = None; var_is_free = NotFree })
                in
                ())
          in
          let renaming =
            List.fold abstracted
              ~init:(Map.empty (module QualIdent))
              ~f:(fun map (x, _, existential) ->
                Map.set map ~key:(QualIdent.from_ident x)
                  ~data:(Expr.from_var_decl existential))
          in
          ( requantify ~loc
              (List.map abstracted ~f:(fun (_, _, e) -> e))
              (Expr.alpha_renaming spec.spec_form renaming),
            List.map abstracted ~f:(fun (_, fallback, existential) ->
                {
                  existential = existential.var_name;
                  value = Expr.from_var_decl fallback;
                  origin =
                    Printf.sprintf "the value from the unfold at line %d"
                      (Loc.start_line fallback.var_loc);
                }) )
      in
      let* exhale_expr = rename_existentials_apart ~held exhale_expr in
      (* An exhale that matches up with the assertion before it takes the assertion's
         values for its existentials. *)
      let* printers = Rewriter.current_printers in
      let* expand = Rewriter.current_type_expander in
      let exhale_expr =
        match
          Option.bind follows_assert ~f:(fun assertion ->
              ExpressionMatching.match_up_expr ~expand ~printers exhale_expr assertion
                (existentials exhale_expr))
        with
        | None -> exhale_expr
        | Some matched ->
            let values =
              Map.fold matched
                ~init:(Map.empty (module QualIdent))
                ~f:(fun ~key ~data:(_, value) map ->
                  Map.set map ~key:(QualIdent.from_ident key) ~data:value)
            in
            Expr.supply_witnesses values exhale_expr
      in
      let fallbacks = fallbacks @ held_fallbacks ~expand ~printers held exhale_expr in
      let* elimination = eliminate_existentials ~fallbacks exhale_expr in
      eliminated_stmt ~loc Exhale spec elimination
  | Basic (Spec (Assert, spec)) ->
      let* spec_form = rename_existentials_apart ~held spec.spec_form in
      let+ stmt, _ = rewrite_assert ~loc ~held { spec with spec_form } in
      stmt
  | Basic (Bind bind_desc) ->
      let+ stmt, _ = rewrite_bind ~held stmt bind_desc in
      stmt
  | _ -> Rewriter.return stmt

(** The assertion of [spec] with the witnesses of its existentials computed, given the
    resources [held] before it, and these witnesses. *)
and rewrite_assert ~loc ~held (spec : Stmt.spec) : (Stmt.t * witness ident_map) Rewriter.t
    =
  let open Rewriter.Syntax in
  let* printers = Rewriter.current_printers in
  let* expand = Rewriter.current_type_expander in
  let fallbacks = held_fallbacks ~expand ~printers held spec.spec_form in
  let* elimination = eliminate_existentials ~fallbacks spec.spec_form in
  let+ stmt = eliminated_stmt ~loc Assert spec elimination in
  (stmt, elimination.witnesses)

(** The bind [stmt] of [bind_desc] lowered: the assertion that values satisfy its
    right-hand side, with witnesses computed, then the bound variables take these
    witnesses. Choosing their values is sound since bound variables, implicit arguments
    included, are ghost. Also the values that bound variables are known to have. *)
and rewrite_bind ~held (stmt : Stmt.t) (bind_desc : Stmt.bind_desc) :
    (Stmt.t * (QualIdent.t * expr) list) Rewriter.t =
  let open Rewriter.Syntax in
  let loc = Stmt.to_loc stmt in
  let* bind = ResourceRewrites.lower_bind stmt bind_desc in
  let* assert_stmt, witnesses = rewrite_assert ~loc ~held bind.bind_assert in
  let* pinnable =
    match bind.bind_assert.spec_form with
    | Binder (Exists, _, _, body, _) -> pinnable_vars body
    | _ -> Rewriter.return (Set.empty (module Ident))
  in
  let pins =
    List.filter_map bind.bind_targets ~f:(fun ResourceRewrites.{ target; existential } ->
        if Set.mem pinnable existential.var_name then
          Option.map (Map.find witnesses existential.var_name) ~f:(fun witness ->
              (target, existential, witness))
        else None)
  in
  let pin_stmts =
    List.map pins ~f:(fun (target, _, { value; _ }) ->
        Stmt.mk_assume_expr ~loc ~cmnt:"The value the bind statement asserted."
          (Expr.mk_eq ~loc target value))
  in
  (* For tracking held instances, a value that is undetermined or read off the heap is
     named by the held instance it falls back to, which has the same value. *)
  let* printers = Rewriter.current_printers in
  let* expand = Rewriter.current_type_expander in
  let held_values = held_fallbacks ~expand ~printers held bind.bind_assert.spec_form in
  (* A value that mentions a bound variable reads its value before the bind. *)
  let mentions_target value =
    let vars = Expr.local_vars value in
    List.exists bind.bind_targets ~f:(fun { target; _ } ->
        Set.mem vars (QualIdent.unqualify (Expr.to_qual_ident target)))
  in
  let tracked_value (existential : var_decl) definition =
    match definition with
    | Some value when stable value -> definition
    | _ ->
        let fallback =
          List.find held_values ~f:(fun f ->
              Ident.equal f.existential existential.var_name)
          |> Option.bind ~f:(fun f ->
              match (f : fallback).value with
              | App (Ite, _, _) -> None
              | value -> Some value)
        in
        Option.first_some fallback definition
  in
  let+ assume_stmt = ResourceRewrites.rewriter_skolemize_assume_stmts bind.bind_assume in
  ( Stmt.mk_block_stmt ~loc
      ((assert_stmt :: bind.bind_havocs) @ pin_stmts @ [ assume_stmt ]),
    List.filter_map pins ~f:(fun (target, existential, { definition; _ }) ->
        tracked_value existential definition
        |> Option.filter ~f:(fun value -> not (mentions_target value))
        |> Option.map ~f:(fun value -> (Expr.to_qual_ident target, value))) )

type state = {
  held : held list;  (** The resources held. *)
  pinned : (QualIdent.t * expr) list;  (** The values binds gave their variables. *)
  previous_assert : expr option;  (** The assertion right before, if any. *)
}

(** [held] without the entries that name the same resources as those [dropped]. *)
let drop_origins (held : held list) (dropped : held list) : held list =
  if List.is_empty dropped then held
  else
    let origins = Set.of_list (module Origin) (List.map dropped ~f:(fun h -> h.origin)) in
    List.filter held ~f:(fun h -> not (Set.mem origins h.origin))

(** Whether both are resources of the same predicate, or both fields. *)
let same_constructor (atom : expr) (atom' : expr) : bool =
  match (atom, atom') with
  | App (c, _, _), App (c', _, _) -> Expr.equal_constr c c'
  | _ -> false

(** Whether a guard of [h] negates one of [h']. *)
let exclusive ~normalize (h : held) (h' : held) : bool =
  let literals g = normalize_conditions [ normalize g ] in
  let negates g g' =
    match (literals g, literals (Expr.mk_not g')) with
    | Some [ l ], Some [ l' ] -> Expr.alpha_equal l l'
    | _ -> false
  in
  List.exists h.resource.guards ~f:(fun g ->
      List.exists h'.resource.guards ~f:(negates g))

(** The resources [held] where [test] holds: without the guards it implies, and without
    the resources whose guards it contradicts. *)
let narrow_held ~normalize (test : expr) (held : held list) : held list =
  let test = normalize test in
  let contradicts h =
    Option.is_none
      (normalize_conditions (test :: List.map h.resource.guards ~f:normalize))
  in
  let held = drop_origins held (List.filter held ~f:contradicts) in
  List.map held ~f:(fun h ->
      let guards =
        List.filter h.resource.guards ~f:(fun g ->
            not (conditions_imply [ test ] [ normalize g ]))
      in
      { h with resource = { h.resource with guards } })

(** [held] without one instance of each resource that [stmt] exhales unconditionally,
    named with the values in [pinned]. An instance exhaled under an existential ends the
    held resources that can be it, if at most one of them is held at a time. *)
let consume_held ~expand ~printers ~normalize pinned (stmt : Stmt.t) (held : held list) :
    held list =
  match stmt.stmt_desc with
  | Basic (Spec (Exhale, spec)) ->
      let named = named_by pinned in
      let consume (r : resource) held =
        let form = named (resource_form r) in
        List.find held ~f:(fun h ->
            Expr.alpha_equal (named (resource_form h.resource)) form)
        |> Option.value_map ~default:held ~f:(fun h -> drop_origins held [ h ])
      in
      let consume_bound (r : resource) held =
        let atom = named r.atom in
        let candidates =
          List.filter held ~f:(fun h ->
              List.is_empty h.resource.quantified
              && same_constructor atom h.resource.atom
              &&
              match
                held_witnesses ~expand ~printers atom r.bound (named h.resource.atom)
              with
              | Some (_, conds) -> List.is_empty conds
              | None -> false)
        in
        (* The copies of an entry spell its guards differently, so any may show that it
           excludes another entry. *)
        let resources =
          List.sort_and_group candidates ~compare:(fun h h' ->
              Origin.compare h.origin h'.origin)
        in
        let excludes copies copies' =
          List.exists copies ~f:(fun h -> List.exists copies' ~f:(exclusive ~normalize h))
        in
        let rec at_most_one = function
          | [] -> true
          | copies :: rest -> List.for_all rest ~f:(excludes copies) && at_most_one rest
        in
        if at_most_one resources then drop_origins held candidates else held
      in
      List.fold (resources spec.spec_form) ~init:held ~f:(fun held r ->
          if not (List.is_empty r.guards) then held
          else if not (has_existentials r) then consume r held
          else if List.is_empty r.quantified then consume_bound r held
          else held)
  | _ -> held

(** [pinned] without the values that [stmt] changes, and with those it pins. *)
let track_pinned pins (stmt : Stmt.t) pinned =
  let assigned = StructuredFlow.assigned_vars stmt in
  let changed (x, value) =
    List.exists assigned ~f:(fun a ->
        Ident.equal a (QualIdent.unqualify x) || Set.mem (Expr.local_vars value) a)
  in
  pins @ List.filter pinned ~f:(fun p -> not (changed p))

(** [stmt] with the witnesses of the existentials of its exhales and assertions computed.
    An exhale that matches up with the assertion right before it takes its witnesses from
    the assertion. Existentials without a computed witness fall back to the values of an
    unfold, or to the arguments of resources held before them. *)
let rewrite_stmt (stmt : Stmt.t) : Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  let* printers = Rewriter.current_printers in
  let* expand = Rewriter.current_type_expander in
  let* normalize = current_test_normalizer in
  let basic state stmt =
    (* Held instances named by the values binds pinned, such as a call's arguments. *)
    let held = List.map state.held ~f:(map_held ~f:(named_by state.pinned)) in
    let+ stmt', pins =
      match stmt.Stmt.stmt_desc with
      | Basic (Bind bind_desc) -> rewrite_bind ~held stmt bind_desc
      | _ ->
          let+ stmt' = rewrite_one ~follows_assert:state.previous_assert ~held stmt in
          (stmt', [])
    in
    let previous_assert =
      match stmt.Stmt.stmt_desc with
      | Basic (Spec (Assert, spec)) -> Some spec.spec_form
      | _ -> None
    in
    ( stmt',
      {
        held =
          track_held stmt
            (consume_held ~expand ~printers ~normalize state.pinned stmt state.held);
        pinned = track_pinned pins stmt state.pinned;
        previous_assert;
      } )
  in
  let analysis : state StructuredFlow.analysis =
    {
      empty = { held = []; pinned = []; previous_assert = None };
      basic;
      join =
        (fun cond after_then after_else ->
          {
            held = join_held cond.cond_test after_then.held after_else.held;
            pinned =
              List.filter after_then.pinned ~f:(fun (x, v) ->
                  List.exists after_else.pinned ~f:(fun (y, w) ->
                      QualIdent.equal x y && Expr.alpha_equal v w));
            previous_assert = None;
          });
      narrow =
        (fun test state -> { state with held = narrow_held ~normalize test state.held });
      boundary = (fun state -> { state with previous_assert = None });
    }
  in
  let+ stmt, _ = StructuredFlow.walk analysis analysis.empty stmt in
  stmt
