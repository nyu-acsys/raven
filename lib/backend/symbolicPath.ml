(** A symbolic execution path: its store, heap and solver state, and evaluation under it.
*)

open Base
open Ast
open Expr
open Util
open SymbolicHeap
open SymbolicLowering

type fact_log = { entries : TermEquality.fact list; cuts : int }

type fusion = {
  incoming : expr;  (** The inhale's atom. *)
  outgoing : expr;  (** The exhaled chunk. *)
  outgoing_encoding : ScalarEncoding.t;
}
(** An exhale whose chunk stays in the heap until the inhale of [incoming] exchanges it.
*)

type path = {
  checker : CheckerContext.context;
  store : expr qual_ident_map;
  heap : heap;
  snapshots : heap qual_ident_map;
  next_symbol : int;
  equality : TermEquality.t;
  definitions : TermEquality.t option;
  fact_log : fact_log option;
  collecting_cut : bool;
  arms : Counterexample.path_arm list;  (** The arms taken, latest first. *)
  fusion : fusion option;
  inverses : (expr * qual_ident list option) list;
      (** Per index with canonical variables: the inverses of its unprojected variables if
          it is injective regardless of guards, or [None] if not shown so. *)
}

type environment = {
  table : SymbolTbl.t;
  callable : qual_ident;
  procedure : Diagnostics.MemberStatus.procedure;
  locals : type_expr qual_ident_map;
  focus : string option;
  branch_timeout : int;
  join_paths : bool;
  has_cut : bool;
  joined_before_cut : bool ref option;
}

type continuation =
  | Done
  | Collect_cut of int
  | Collect_arm of { after_depth : int; cuts_after : bool }
      (** The end of an arm of a joined conditional, whose scope starts above
          [after_depth]; [cuts_after] tells whether cuts follow the conditional. *)
  | Exit_arm of {
      loc : Loc.t;  (** The conditional's. *)
      guard : expr;
      epochs : Smt.SmtSolver.SmtSession.epoch_checkpoint;
      equality : TermEquality.t;
      fact_log : fact_log;
      suffix : Stmt.t list;
      outer : continuation;
    }

type cut_exit = {
  cut_store : expr qual_ident_map;
  cut_snapshots : heap qual_ident_map;
  cut_arms : Counterexample.path_arm list;
  commands : Smt.SmtSolver.SmtSession.entry list;
}

type arm_exit = {
  exit : path;
  arm_commands : Smt.SmtSolver.SmtSession.entry list;
      (** The commands written since the arm began, its condition's included. *)
}

type outcome =
  | Dead_end
  | Reached_end
  | At_cut of cut_exit list
  | At_arm_end of arm_exit list

let combine_outcomes ~loc left right =
  match (left, right) with
  | Dead_end, result | result, Dead_end -> result
  | Reached_end, Reached_end -> Reached_end
  | At_cut left, At_cut right -> At_cut (left @ right)
  | At_arm_end left, At_arm_end right -> At_arm_end (left @ right)
  | _ -> Error.internal_error loc "Paths stopped at different symbolic boundaries"

let lift action path =
  let checker, result = action path.checker in
  ({ path with checker }, result)

let with_path action path =
  let run checker =
    let final, result = action { path with checker } in
    (final.checker, (final.next_symbol, result))
  in
  let checker, (next_symbol, result) = CheckerContext.with_scope run path.checker in
  (* Captured paths will replay their declarations in a common scope. *)
  let next_symbol = if path.collecting_cut then next_symbol else path.next_symbol in
  ({ path with checker; next_symbol }, result)

let remember facts path =
  {
    path with
    equality = List.fold facts ~init:path.equality ~f:TermEquality.add;
    fact_log =
      Option.map path.fact_log ~f:(fun log ->
          { log with entries = List.rev_append facts log.entries });
  }

(** Records that the path takes the arm of the conditional at [stmt_loc] with the source
    [test] where [taken] holds, when [on_path] does. *)
let take_arm ~stmt_loc ?(on_path = Expr.mk_bool true) test taken path =
  { path with arms = { Counterexample.stmt_loc; test; on_path; taken } :: path.arms }

let retained_equality path = Option.value path.definitions ~default:path.equality

(* A scoped cut retires facts temporarily. At arm exit the solver reactivates the
   checkpoint and every epoch the arm introduced. Replay just the arm's additions. *)
let resume_facts ~loc equality (checkpoint : fact_log) (log : fact_log) =
  let rec collect acc entries =
    if phys_equal entries checkpoint.entries then acc
    else
      match entries with
      | fact :: rest -> collect (fact :: acc) rest
      | [] -> Error.internal_error loc "Lost symbolic equality checkpoint"
  in
  List.fold (collect [] log.entries) ~init:equality ~f:TermEquality.add

let resolve env action = snd (Rewriter.eval ~update:false action env.table)

let fresh_name ~loc path =
  let name = QualIdent.from_ident (Ident.make loc "$symbolic" path.next_symbol) in
  ({ path with next_symbol = path.next_symbol + 1 }, name)

let fresh ~loc typ =
  let open State.Syntax in
  let* name = fresh_name ~loc in
  let+ () = lift (CheckerContext.write (Smt.SmtLibAst.mk_declare_const name typ)) in
  Expr.mk_var ~typ name

let fresh_function ~loc arg_type result_type =
  let open State.Syntax in
  let* name = fresh_name ~loc in
  let+ () =
    lift
      (CheckerContext.write (Smt.SmtLibAst.mk_declare_fun name [ arg_type ] result_type))
  in
  name

let bind_term ?(keep = false) ~loc term =
  let open State.Syntax in
  let* name = fresh ~loc (Expr.to_type term) in
  let equality = Expr.mk_eq ~loc name term in
  let* () =
    lift
      (if keep then CheckerContext.assume_definition equality
       else CheckerContext.assume_expr equality)
  in
  let+ () =
    if not keep then State.return ()
    else
      let fact = TermEquality.definition name term in
      map_state ~f:(fun path ->
          let path = remember [ fact ] path in
          let definitions =
            Option.map path.definitions ~f:(fun t -> TermEquality.add t fact)
          in
          { path with definitions })
  in
  name

let update_heap ?(exclusive = false) ~loc family key chunk =
  let open State.Syntax in
  let* value = bind_term ~loc chunk in
  map_state ~f:(fun path ->
      let heap =
        List.filter path.heap ~f:(fun old ->
            match old.update with
            | Point { key = at; _ } ->
                not
                  (Expr.equal_resource_family family old.family && Expr.alpha_equal key at)
            | Iterated _ | Framed _ | Version _ -> true)
      in
      let origin = Option.some_if path.checker.counterexamples chunk in
      {
        path with
        heap = { family; update = Point { key; value; origin; exclusive } } :: heap;
      })

let materialize_view ~equality ~loc heap (resource : ResourceDescriptor.t) =
  let open State.Syntax in
  let heap = family_entries resource.family heap in
  let typ = Type.mk_map loc resource.key_type resource.element_type in
  let key = Type.mk_var_decl ~loc (Ident.fresh loc "$view_key") resource.key_type in
  let lookup_at at = lookup ~equality ~loc resource at heap in
  match support heap with
  | Finite keys ->
      let empty = Expr.mk_binder ~loc ~typ Compr [ key ] (identity resource) in
      let array =
        List.fold keys ~init:empty ~f:(fun array at ->
            Expr.mk_mapupdate ~loc array at (lookup_at at))
      in
      bind_term ~loc array
  | Indexed _ ->
      let* array = fresh ~loc typ in
      let at = Expr.from_var_decl key in
      let selection = Expr.mk_maplookup ~loc array at in
      let definition =
        Expr.mk_binder ~loc ~trigs:[ [ selection ] ] Forall [ key ]
          (Expr.mk_eq ~loc selection (lookup_at at))
      in
      let+ () = lift (CheckerContext.assume_expr definition) in
      array

let eval_expr env ~equality heap views store expression =
  let rec eval equality expr =
    require_lowered_expr expr;
    match expr with
    | App (MapLookUp, [ App (ResourceView family, [], _); key ], attr) ->
        let resource = resolve env (resource_view family) in
        let value =
          lookup ~equality ~loc:attr.expr_loc resource (eval equality key) heap
        in
        Expr.set_type value attr.expr_type
    | App (ResourceView family, [], attr) ->
        let array = List.Assoc.find_exn views family ~equal:Expr.equal_resource_family in
        Expr.set_type array attr.expr_type
    | Binder (_, _, _, _, attr) when is_permission expr ->
        unsupported attr.expr_loc "quantified ownership"
    | App (_, _, attr) when is_permission expr ->
        unsupported attr.expr_loc "resource assertions in pure expressions"
    | App (constr, args, attr) -> App (constr, List.map args ~f:(eval equality), attr)
    | Binder (kind, declarations, triggers, body, attr) ->
        let eval = eval TermEquality.empty in
        Binder
          (kind, declarations, List.map triggers ~f:(List.map ~f:eval), eval body, attr)
  in
  eval equality (Expr.alpha_renaming expression store)

(* A view denotes the heap at statement entry. Only uses that escape a point lookup
   need an SMT array, shared by every occurrence of that view in the statement. *)
let prepare_eval env ~equality ~loc heap expressions =
  let open State.Syntax in
  let rec collect acc = function
    | App (MapLookUp, [ App (ResourceView _, [], _); key ], _) -> collect acc key
    | App (ResourceView family, [], _) -> family :: acc
    | App (_, args, _) -> List.fold args ~init:acc ~f:collect
    | Binder (_, _, triggers, body, _) ->
        List.fold (body :: List.concat triggers) ~init:acc ~f:collect
  in
  let families =
    List.fold expressions ~init:[] ~f:collect
    |> List.dedup_and_sort ~compare:Expr.compare_resource_family
  in
  let+ views =
    State.List.map families ~f:(fun family ->
        let resource = resolve env (resource_view family) in
        let+ array = materialize_view ~equality ~loc heap resource in
        (family, array))
  in
  eval_expr env ~equality heap views

type transfer = Inhale | Exhale | Inspect | Assert

let assume fact =
  let open State.Syntax in
  let* () = lift (CheckerContext.assume_expr ~totalize_injectivity:true fact) in
  map_state ~f:(remember (TermEquality.facts fact))

(** Replaces the entries of [resource]'s family by a fresh function defined as their chunk
    at each key, so later lookups do not nest earlier updates. [chunk_at] gives that chunk
    at a key when it is known without the entries' RA operations. *)
let define_version ~loc (resource : ResourceDescriptor.t) chunk_at =
  let open State.Syntax in
  let* version = fresh_function ~loc resource.key_type resource.element_type in
  let at_decl =
    Type.mk_var_decl ~loc (Ident.fresh loc "$version_key") resource.key_type
  in
  let at = Expr.from_var_decl at_decl in
  let version_at = apply_ra ~loc resource version [ at ] in
  let+ () =
    assume
      (Expr.mk_binder ~loc ~trigs:[ [ version_at ] ] Forall [ at_decl ]
         (Expr.mk_eq ~loc version_at (chunk_at at)))
  in
  version

let version_family ?chunk_at ~loc (resource : ResourceDescriptor.t) =
  let open State.Syntax in
  let* path = get_state in
  let replaced = family_entries resource.family path.heap in
  let chunk_at =
    match chunk_at with
    | Some chunk_at -> chunk_at
    | None -> fun at -> lookup ~equality:TermEquality.empty ~loc resource at replaced
  in
  let* version = define_version ~loc resource chunk_at in
  map_state ~f:(fun path ->
      let others =
        List.filter path.heap ~f:(fun entry ->
            not (Expr.equal_resource_family resource.family entry.family))
      in
      let entry = { family = resource.family; update = Version { version; replaced } } in
      { path with heap = entry :: others })

(** The entry of [resource]'s family after a join: a version that is [left]'s chunk where
    [guard] holds and [right]'s elsewhere. *)
let join_family ~loc ~guard (resource : ResourceDescriptor.t) left right =
  let open State.Syntax in
  let chunk_at at =
    let lookup_in = lookup ~equality:TermEquality.empty ~loc resource at in
    Expr.mk_ite ~loc guard (lookup_in left) (lookup_in right)
  in
  let+ version = define_version ~loc resource chunk_at in
  { family = resource.family; update = Version { version; replaced = left @ right } }

let rec arm_guards acc = function
  | Done | Collect_cut _ | Collect_arm _ -> acc
  | Exit_arm { guard; outer; _ } -> arm_guards (guard :: acc) outer

let unreachable env =
  let open State.Syntax in
  if env.branch_timeout = 0 then State.return false
  else
    let+ result =
      lift (CheckerContext.check_valid ~timeout:env.branch_timeout (Expr.mk_bool false))
    in
    match result with Valid -> true | Invalid | Inconclusive | Timeout -> false
