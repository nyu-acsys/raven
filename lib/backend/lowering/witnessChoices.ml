(** Choices of a witness: candidate values, each with the conditions it applies under, and
    their combination into one value. *)

open Base
open Ast
open GuardConditions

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
