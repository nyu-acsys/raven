(** Guarded indices of iterated separating conjunctions. *)

open Base
open Ast
open Expr
open Util

type universal_quants = {
  univ_vars : (ident * var_decl) list;
  triggers : expr list list;
  context : expr list;
      (** Pure facts conjoined with the quantified formula that do not mention its
          variables, as [distinct(s)] next to [forall i :: ... own(s[i].f, ...)]: they
          hold wherever it does, so the injectivity of its index may rely on them. *)
  ambient : expr list;
      (** Pure facts established before the inhale or exhale of the formula, as a separate
          precondition [0 <= i]: they hold where it is inhaled or exhaled. Only those
          about the guard's and index's variables join the context. *)
}

type projection = Key | Component of int

let project_key vd key =
  let variable = Expr.from_var_decl vd in
  match key with
  | App (Tuple, arguments, _) ->
      List.findi arguments ~f:(fun _ arg -> Expr.alpha_equal variable arg)
      |> Option.map ~f:(fun (i, _) -> Component i)
  | _ when Expr.alpha_equal variable key -> Some Key
  | _ -> None

(** Whether the keys [key1] over [vars1] and [key2] over [vars2] agree up to their
    arguments that depend on these variables. Transfers of keys of different shapes, like
    the elements of two arrays, are not merged: the triggers of each would create the
    terms of the other's inverse. *)
let same_shape (vars1, key1) (vars2, key2) =
  let depends vars e = not (Set.are_disjoint (Expr.symbols e) vars) in
  match (key1, key2) with
  | Expr.App (c1, args1, _), Expr.App (c2, args2, _) ->
      begin match List.zip args1 args2 with
      | Ok pairs ->
          Expr.equal_constr c1 c2
          && List.for_all pairs ~f:(fun (a1, a2) ->
              match (depends vars1 a1, depends vars2 a2) with
              | true, true -> true
              | false, false -> Expr.alpha_equal a1 a2
              | _ -> false)
      | Unequal_lengths -> false
      end
  | _ -> Expr.alpha_equal key1 key2

(** An index containing each bound variable as a component is injective on any guard. *)
let trivially_injective (universal_quants : universal_quants) key =
  List.for_all universal_quants.univ_vars ~f:(fun (_, vd) ->
      Option.is_some (project_key vd key))

(** The context that the injectivity of [expr] in the variables of [universal_quants] may
    rely on: none where it is injective regardless. *)
let injectivity_context (universal_quants : universal_quants) (expr : expr) =
  if trivially_injective universal_quants expr then [] else universal_quants.context

(** The facts that the injectivity of [expr] under [conditions] may rely on: the context,
    and the ambient facts about the variables of [expr] and [conditions]. *)
let injectivity_facts (universal_quants : universal_quants) ~conditions (expr : expr) =
  if trivially_injective universal_quants expr then []
  else
    let bound = Set.of_list (module Ident) (List.map universal_quants.univ_vars ~f:fst) in
    let mentioned =
      List.fold (expr :: conditions)
        ~init:(Set.empty (module Ident))
        ~f:(fun acc e -> Set.union acc (Expr.local_vars e))
    in
    let relevant fact =
      let vars = Expr.local_vars fact in
      Set.is_empty (Set.inter vars bound) && Set.is_subset vars ~of_:mentioned
    in
    let add facts fact =
      if List.mem facts fact ~equal:Expr.alpha_equal then facts else fact :: facts
    in
    List.rev
      (List.fold
         (universal_quants.context @ List.filter universal_quants.ambient ~f:relevant)
         ~init:[] ~f:add)

(** A chosen preimage witnesses membership only when it is in the guard and maps to the
    requested key. *)
let in_image ~loc conditions index ~at substitution =
  let instantiate expr = Expr.alpha_renaming expr substitution in
  Expr.mk_and ~loc
    (Expr.mk_eq ~loc (instantiate index) at :: List.map conditions ~f:instantiate)

(** Repeating an invariant instance does not change ownership. Variables absent from both
    its index and chunk can therefore be hidden in its guard. *)
let project_invariant_indices ~loc vars conditions index chunk =
  let used = Expr.symbols ~acc:(Expr.symbols index) chunk in
  let kept, hidden =
    List.partition_tf vars ~f:(fun vd ->
        Set.mem used (QualIdent.from_ident vd.Type.var_name))
  in
  let guard_symbols =
    List.fold conditions
      ~init:(Set.empty (module QualIdent))
      ~f:(fun acc expr -> Expr.symbols ~acc expr)
  in
  let hidden =
    List.filter hidden ~f:(fun vd ->
        Set.mem guard_symbols (QualIdent.from_ident vd.Type.var_name))
  in
  match hidden with
  | [] -> (kept, conditions)
  | _ -> (kept, [ Expr.mk_binder ~loc Exists hidden (Expr.mk_and ~loc conditions) ])

let triggers_for vars term =
  match term with
  | App ((Var _ | MapLookUp | DataConstr _ | DataDestr _), _ :: _, _)
    when let symbols = Expr.symbols term in
         List.for_all vars ~f:(fun vd ->
             Set.mem symbols (QualIdent.from_ident vd.Type.var_name)) ->
      [ [ term ] ]
  | _ -> []

(** [guard] with its inline functions expanded, as the solver matches it: their
    applications cannot be triggers, unlike terms of their bodies. *)
let expand_guard guard : expr Rewriter.t =
  let open Rewriter.Syntax in
  let+ expanded, _ =
    TypingMonad.run_typing
      (ExprTyping.expand_inline_functions (Set.empty (module QualIdent)) guard)
  in
  expanded

(** The smallest subterms of [e] that can be triggers and mention all [vars]. *)
let rec covering_terms vars e =
  match e with
  | App (_, args, _) ->
      begin match List.concat_map args ~f:(covering_terms vars) with
      | [] when Option.is_some (ExprTyping.invalid_pattern e) -> []
      | [] -> List.concat (triggers_for vars e)
      | inner -> inner
      end
  | Binder _ -> []

(** Triggers extending [trigger] to mention all [vars]: [trigger], with terms of [guard]
    for the variables it misses, which only the guard may determine. Guard terms that also
    mention the variables of [trigger] come first: they match together with [trigger]
    instead of with every instance of it. *)
let complete_trigger vars ~guard trigger =
  let symbols = Set.union_list (module QualIdent) (List.map trigger ~f:Expr.symbols) in
  let missing =
    List.filter vars ~f:(fun vd ->
        not (Set.mem symbols (QualIdent.from_ident vd.Type.var_name)))
  in
  let dedup terms = List.dedup_and_sort terms ~compare:Expr.compare in
  let covering vars = dedup (covering_terms vars guard) in
  if List.is_empty missing then [ trigger ]
  else
    match List.find [ covering vars; covering missing ] ~f:(Fn.non List.is_empty) with
    | Some terms -> List.map terms ~f:(fun t -> trigger @ [ t ])
    | None ->
        (* One term for each missing variable. *)
        let per_var =
          List.map missing ~f:(fun vd -> List.hd (covering_terms [ vd ] guard))
        in
        if List.for_all per_var ~f:Option.is_some then
          [ trigger @ dedup (List.filter_opt per_var) ]
        else []

(** Triggers of [term] mentioning all [vars], completed by terms of [guard]. *)
let triggers_with_guard vars ~guard term = complete_trigger vars ~guard [ term ]

(** The injectivity of [expr] in the variables of [universal_quants] under [conditions].
    With [compatible], only of instances for which it holds, given a renaming from one
    instance's variables to the other's. *)
let injectivity_spec ?compatible ~loc (universal_quants : universal_quants)
    (conditions : expr list) ~env_local_var_decls (expr : expr) : Stmt.spec =
  (* Running example :
      Say we have:
      forall a, b :: p1(a, b) && p2(a, b) ==> f(a, b)

      universal_quants : { a, b }
      conditions : [ p1(a, b); p2(a, b) ]
      expr : f(a, b)
  *)
  let univ_quants_list = universal_quants.univ_vars in

  (* [a, b] *)
  let univ_vars = List.map univ_quants_list ~f:(fun (_, var_decl) -> var_decl) in

  List.iter (univ_vars @ env_local_var_decls) ~f:(fun vd -> Ident.declare vd.var_name);
  List.iter (expr :: conditions) ~f:Expr.reserve_names;

  (* [a', b'] *)
  let dup_vars =
    List.map univ_quants_list ~f:(fun (_, var_decl) ->
        { var_decl with var_name = Ident.fresh loc var_decl.var_name.ident_name })
  in

  let alpha_renaming_map =
    List.fold2_exn univ_vars dup_vars
      ~init:(Map.empty (module QualIdent))
      ~f:(fun map old_var_decl new_var_decl ->
        Map.add_exn map
          ~key:(QualIdent.from_ident old_var_decl.var_name)
          ~data:
            (Expr.mk_var ~typ:new_var_decl.var_type
               (QualIdent.from_ident new_var_decl.var_name)))
  in

  (* [p1(a', b'); p2(a', b')] *)
  let renamed_conditions =
    List.map conditions ~f:(fun cond -> Expr.alpha_renaming cond alpha_renaming_map)
  in

  (* f(a', b') *)
  let renamed_expr = Expr.alpha_renaming expr alpha_renaming_map in

  (* f(a, b) == f(a', b') *)
  let expr_eq = Expr.mk_eq expr renamed_expr in

  (* [a == a'; b == b']  *)
  let vars_eq_list =
    List.map2_exn univ_vars dup_vars ~f:(fun old_var_decl new_var_decl ->
        Expr.mk_eq
          (Expr.mk_var ~typ:old_var_decl.var_type
             (QualIdent.from_ident old_var_decl.var_name))
          (Expr.mk_var ~typ:new_var_decl.var_type
             (QualIdent.from_ident new_var_decl.var_name)))
  in

  (* Triggered by f(a, b) and f(a', b'), if they mention all bound variables. The
     surrounding locals are bound only if they occur. *)
  let overlap =
    Option.to_list
      (Option.map compatible ~f:(fun compatible ->
           compatible (fun e -> Expr.alpha_renaming e alpha_renaming_map)))
  in
  let body =
    Expr.mk_impl
      (Expr.mk_and ((expr_eq :: conditions) @ renamed_conditions @ overlap))
      (Expr.mk_and vars_eq_list)
  in
  let occurring = Expr.symbols body in
  let env_local_var_decls =
    List.filter env_local_var_decls ~f:(fun v ->
        Set.mem occurring (QualIdent.from_ident v.Type.var_name))
  in
  let bound_vars = univ_vars @ dup_vars @ env_local_var_decls in
  let trigs =
    let mentioned = Expr.symbols ~acc:(Expr.symbols expr) renamed_expr in
    if
      List.for_all bound_vars ~f:(fun v ->
          Set.mem mentioned (QualIdent.from_ident v.var_name))
    then [ [ expr; renamed_expr ] ]
    else []
  in

  let assert_expr =
    (* forall a, b, a', b' ::
       f(a, b) == f(a', b') && p1(a, b) && p2(a, b) && p1(a', b') && p2(a', b')  ==>
        a == a' && b == b'
    *)
    Expr.mk_binder ~loc ~typ:Type.bool ~trigs Forall bound_vars body
  in

  let error =
    ( Error.Verification Error.Injectivity,
      loc,
      "Could not prove the injectivity of the index expression for this iterated \
       separating conjunction" )
  in
  Stmt.mk_spec
    ~cmnt:
      ("Injectivity assertion: " ^ "universal quants: "
      ^ String.concat ~sep:", "
          (List.map univ_vars ~f:(fun v -> Ident.to_string v.var_name))
      ^ "; expression: " ^ Expr.to_string expr)
    ~spec_error:[ Stmt.mk_const_spec_error error ]
    assert_expr
