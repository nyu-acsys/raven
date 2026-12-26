(** Computes witnesses for the existentials of exhales, assertions and binds.

    An exhale of [exists v :: own(x.f, v) && P(v)] holds if some [v] satisfies it, which
    the solver cannot find by itself. Two searches complement each other:

    - [WitnessSearch] reads a value off the heap: [v] is what the heap holds at [x.f].
      This requires that the resource's key, here [x], is known.
    - [HeldResources] takes a value from the arguments of a resource that was inhaled and
      is still held. This also finds existentials in keys, but not values that no inhaled
      resource names.

    [ExistentialElimination] ranks the candidates: values the assertion determines come
    first, then guesses, such as a member of a set, and then fallbacks. A fallback is a
    value from [HeldResources], or, for a fold, the one at the unfold of the same
    instance.

    Any value is sound, since the assertion is checked for the one chosen: a bad choice
    can only make verification fail. *)

open Base
open Ast
open Ast.Expr
open Ast.Stmt
open Util
open WitnessChoices
open ExistentialElimination
open HeldResources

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

(** [expr] with the existentials that share a name with a variable of the resources [held]
    renamed apart, since their values may become the existentials' witnesses, and the new
    name of each. *)
let rename_existentials_apart ~(held : held list) (expr : expr) :
    (expr * Ident.t ident_map) Rewriter.t =
  let open Rewriter.Syntax in
  let avoid =
    List.concat_map held ~f:(fun h ->
        List.map (resource_exprs h.resource) ~f:Expr.local_vars)
    |> Set.union_list (module Ident)
  in
  let clashing =
    List.filter (existentials expr) ~f:(fun vd -> Set.mem avoid vd.var_name)
    |> List.dedup_and_sort ~compare:(fun vd vd' ->
        Ident.compare vd.Type.var_name vd'.Type.var_name)
  in
  let+ renamed =
    Rewriter.List.map clashing ~f:(fun vd ->
        let var_name = Ident.fresh vd.var_loc vd.var_name.ident_name in
        let var_decl = { vd with var_name } in
        let+ _ =
          Rewriter.introduce_symbol
            (Module.VarDef { var_decl; var_init = None; var_is_free = NotFree })
        in
        (vd.var_name, var_name))
  in
  let renaming = Map.of_alist_exn (module Ident) renamed in
  let rename_decl (vd : var_decl) =
    {
      vd with
      var_name = Option.value (Map.find renaming vd.var_name) ~default:vd.var_name;
    }
  in
  let rec rename (expr : expr) =
    match expr with
    | Binder (Exists, vds, trgs, e, attr) ->
        let renamed = List.map vds ~f:rename_decl in
        let substitution =
          List.fold2_exn vds renamed
            ~init:(Map.empty (module QualIdent))
            ~f:(fun map vd vd' ->
              if Ident.equal vd.var_name vd'.var_name then map
              else
                Map.set map
                  ~key:(QualIdent.from_ident vd.var_name)
                  ~data:(Expr.from_var_decl vd'))
        in
        let substitute e = Expr.alpha_renaming e substitution in
        Binder
          ( Exists,
            renamed,
            List.map trgs ~f:(List.map ~f:substitute),
            substitute (rename e),
            attr )
    | Binder (b, vds, trgs, e, attr) -> Binder (b, vds, trgs, rename e, attr)
    | App (c, es, attr) -> App (c, List.map es ~f:rename, attr)
  in
  ((if List.is_empty renamed then expr else rename expr), renaming)

(** The fallback witnesses of [spec], a fold's exhale, given the new names of its renamed
    existentials. *)
let unfold_fallbacks ~(renaming : Ident.t ident_map) (spec : Stmt.spec) :
    fallback list Rewriter.t =
  let open Rewriter.Syntax in
  Rewriter.List.map spec.spec_fallbacks ~f:(fun (existential, variable) ->
      let* symbol = Rewriter.find (QualIdent.from_ident variable) in
      let+ var_decl = Rewriter.Symbol.reify_var_decl symbol in
      {
        existential = Option.value (Map.find renaming existential) ~default:existential;
        value = Expr.from_var_decl var_decl;
        origin =
          Printf.sprintf "the value from the unfold at line %d"
            (Loc.start_line var_decl.var_loc);
      })

(** The assertion of [spec] with the witnesses of its existentials computed, given the
    resources [held] before it, and these witnesses. *)
let rewrite_assert ~loc ~held (spec : Stmt.spec) : (Stmt.t * witness ident_map) Rewriter.t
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
let rewrite_bind ~held (stmt : Stmt.t) (bind_desc : Stmt.bind_desc) :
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

(** [stmt], a basic statement, with the witnesses of its existentials computed if it is an
    exhale or assertion, where [follows_assert] is the assertion right before it, if any,
    and [held] the resources held before it. *)
let rewrite_one ~follows_assert ~held (stmt : Stmt.t) : Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  let loc = Stmt.to_loc stmt in
  match stmt.stmt_desc with
  | Basic (Spec (Exhale, spec)) ->
      let* exhale_expr, renaming = rename_existentials_apart ~held spec.spec_form in
      let* fallbacks = unfold_fallbacks ~renaming spec in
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
      let* spec_form, _ = rename_existentials_apart ~held spec.spec_form in
      let+ stmt, _ = rewrite_assert ~loc ~held { spec with spec_form } in
      stmt
  | Basic (Bind bind_desc) ->
      let+ stmt, _ = rewrite_bind ~held stmt bind_desc in
      stmt
  | _ -> Rewriter.return stmt

type state = {
  held : held list;  (** The resources held. *)
  pinned : (QualIdent.t * expr) list;  (** The values binds gave their variables. *)
  previous_assert : expr option;  (** The assertion right before, if any. *)
}

(** [stmt] with the witnesses of the existentials of its exhales and assertions computed.
    An exhale that matches up with the assertion right before it takes its witnesses from
    the assertion. Existentials without a computed witness fall back to the values of an
    unfold, or to the arguments of resources held before them. *)
let rewrite_stmt (stmt : Stmt.t) : Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  let* printers = Rewriter.current_printers in
  let* expand = Rewriter.current_type_expander in
  let* normalize = GuardConditions.current_test_normalizer in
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
