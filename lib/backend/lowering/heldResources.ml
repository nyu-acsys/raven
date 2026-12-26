(** The resources held at a point of a procedure, as inhaled and not given up since, and
    witnesses from them. *)

open Base
open Ast
open Ast.Expr
open Ast.Stmt
open Util
open GuardConditions
open WitnessChoices

(** The variables of the existentials in [expr]. *)
let rec existentials (expr : expr) =
  match expr with
  | Binder (Exists, vds, _, e, _) -> vds @ existentials e
  | Binder (_, _, _, e, _) -> existentials e
  | App (_, es, _) -> List.concat_map es ~f:existentials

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

(** The assertion of [spec] with its fallback witnesses. *)
let with_fallbacks (spec : Stmt.spec) : expr =
  if List.is_empty spec.spec_fallbacks then spec.spec_form
  else
    let values =
      List.fold (existentials spec.spec_form)
        ~init:(Map.empty (module QualIdent))
        ~f:(fun values vd ->
          match List.Assoc.find spec.spec_fallbacks vd.var_name ~equal:Ident.equal with
          | None -> values
          | Some x ->
              Map.set values
                ~key:(QualIdent.from_ident vd.var_name)
                ~data:(Expr.from_var_decl { vd with var_name = x }))
    in
    Expr.supply_witnesses values spec.spec_form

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
      List.fold
        (resources (with_fallbacks spec))
        ~init:held
        ~f:(fun held r ->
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
