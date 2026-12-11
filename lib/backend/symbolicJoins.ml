(** Merging symbolic paths: after a conditional, and at a common cut. *)

open Base
open Ast
open Stmt
open Util
open SymbolicHeap
open SymbolicPath

(* An arm that can end in one state: nested conditionals may join in turn. *)
let rec joinable stmt =
  match stmt.stmt_desc with
  | Block block -> List.for_all block.block_body ~f:joinable
  | Cond { cond_then; cond_else; _ } -> joinable cond_then && joinable cond_else
  | Basic (Spec (Cut, _)) | Loop _ | StmtExt _ -> false
  | Basic _ -> true

(* Look for a cut in the common suffix, allowing nested choices along the way. *)
let split_before_cut statements =
  let rec find prefix = function
    | [] -> None
    | stmt :: rest -> (
        match stmt.stmt_desc with
        | Block block -> find prefix (block.block_body @ rest)
        | Basic (Spec (Cut, _)) -> Some (List.rev prefix, stmt :: rest)
        | _ when ResourceProgram.has_cut stmt -> None
        | _ -> find (stmt :: prefix) rest)
  in
  find [] statements

(* A join before a cut needs an epoch-scoped link to the branch condition. *)
let rec cuts_remain continuation statements =
  List.exists statements ~f:ResourceProgram.has_cut
  ||
  match continuation with
  | Done -> false
  | Collect_cut _ -> true
  | Collect_arm { cuts_after; _ } -> cuts_after
  | Exit_arm { suffix; outer; _ } -> cuts_remain outer suffix

let merge_paths ~loc ~guard ~key_equality before yes no =
  let join_value left right =
    if Expr.alpha_equal left right then left else Expr.mk_ite ~loc guard left right
  in
  (* Preserve the order of potentially aliasing updates within a resource family. *)
  let by_family =
    List.stable_sort ~compare:(fun a b -> Expr.compare_resource_family a.family b.family)
  in
  let join_entry left right =
    if phys_equal left right then Some left
    else if not (Expr.equal_resource_family left.family right.family) then None
    else
      match (left.update, right.update) with
      | Point point, Point other
        when Expr.alpha_equal point.key other.key
             || TermEquality.equal key_equality point.key other.key ->
          let value = join_value point.value other.value in
          let origin = Option.map2 point.origin other.origin ~f:join_value in
          Some { left with update = Point { point with value; origin } }
      | _ -> None
  in
  let open Util.Option.Syntax in
  let* () =
    Option.some_if (Map.equal (List.equal phys_equal) yes.snapshots no.snapshots) ()
  in
  let* entries =
    match List.map2 (by_family yes.heap) (by_family no.heap) ~f:join_entry with
    | Ok entries -> Some entries
    | Unequal_lengths -> None
  in
  let* heap = Option.all entries in
  let* store =
    Map.fold2 yes.store no.store ~init:(Some before.store) ~f:(fun ~key ~data store ->
        let* store = store in
        match data with
        | `Both (left, right) -> Some (Map.set store ~key ~data:(join_value left right))
        | `Left _ | `Right _ -> None)
  in
  Some (store, heap)

let join_branch ~run env continuation ~loc ~test ~yes ~no cond_then cond_else suffix =
  let open State.Syntax in
  let cuts_after = cuts_remain continuation suffix in
  let capture guard body before =
    let after_depth = snd (CheckerContext.scope_depth before.checker) in
    let arm checker =
      let execute =
        let* () = map_state ~f:(remember (TermEquality.facts guard)) in
        let* dead = unreachable env in
        if dead then State.return Dead_end
        else run env (Collect_arm { after_depth; cuts_after }) [ body ]
      in
      let final, outcome = execute { before with checker } in
      (final.checker, (final.next_symbol, outcome))
    in
    let checker, ((next_symbol, outcome), _) =
      CheckerContext.in_scope_of_branch ~include_checks:false ~guard arm before.checker
    in
    let exits =
      match outcome with
      | At_arm_end exits -> exits
      | Dead_end -> []
      | Reached_end | At_cut _ ->
          Error.internal_error loc "Unexpected boundary inside a joined arm"
    in
    (* Every exit's declarations can survive the join. Reserve their names separately. *)
    let next_symbol =
      List.fold exits ~init:next_symbol ~f:(fun highest { exit; _ } ->
          Int.max highest exit.next_symbol)
    in
    ({ before with checker; next_symbol }, exits)
  in
  let take_arm taken path =
    Option.value_map test ~default:path ~f:(fun test ->
        take_arm ~stmt_loc:loc test taken path)
  in
  (* An arm's facts stay in the log only if the conditional is inside a logged arm. *)
  let fact_log before exit = Option.bind before.fact_log ~f:(fun _ -> exit.fact_log) in
  let* before = get_state in
  let* left_exits = capture yes cond_then in
  let* right_exits = capture no cond_else in
  let* after = get_state in
  let merged =
    match (left_exits, right_exits) with
    | ( [ { exit = left; arm_commands = left_commands } ],
        [ { exit = right; arm_commands = right_commands } ] ) ->
        let open Util.Option.Syntax in
        let choice, selector =
          if env.has_cut && cuts_after then
            let state, name = fresh_name ~loc after in
            (Expr.mk_var ~typ:Type.bool name, Some (state, name))
          else (yes, None)
        in
        (* Permission snapshots can carry heap keys into later epochs. *)
        let key_equality =
          if Option.is_some selector then retained_equality before else before.equality
        in
        let+ store, heap =
          merge_paths ~loc ~guard:choice ~key_equality before left right
        in
        (store, heap, choice, selector, left_commands, right_commands)
    | _ -> None
  in
  match merged with
  | Some (store, heap, choice, selector, left_commands, right_commands) ->
      let* () =
        State.Option.iter selector ~f:(fun (state, name) ->
            Option.iter env.joined_before_cut ~f:(fun used -> used := true);
            let* () = set_state state in
            let* () =
              lift (CheckerContext.write (Smt.SmtLibAst.mk_declare_const name Type.bool))
            in
            (* The selector survives a cut, while the link to its condition retires. *)
            assume (Expr.mk_eq ~loc choice yes))
      in
      let* () = lift (CheckerContext.rewrite ~guard:choice left_commands) in
      let* () =
        lift (CheckerContext.rewrite ~guard:(Expr.mk_not choice) right_commands)
      in
      let* () =
        lift
          (CheckerContext.write_comment
             ("Joined symbolic paths at " ^ Loc.to_string_simple loc))
      in
      (* Name the merged values, so later terms do not nest the conditionals. *)
      let name value =
        match value with
        | Expr.App (Ite, _, _) -> bind_term ~keep:true ~loc value
        | _ -> State.return value
      in
      let* store =
        State.List.map (Map.to_alist store) ~f:(fun (key, value) ->
            let+ value = name value in
            (key, value))
      in
      let store = Map.of_alist_exn (module QualIdent) store in
      let* heap =
        State.List.map heap ~f:(fun entry ->
            match entry.update with
            | Point point ->
                let+ value = name point.value in
                { entry with update = Point { point with value } }
            | Iterated _ | Framed _ | Version _ -> State.return entry)
      in
      let* () = map_state ~f:(fun path -> take_arm choice { path with store; heap }) in
      run env continuation suffix
  | None ->
      (* Each exit's commands assume its arm's condition. *)
      let resume taken { exit; arm_commands } =
        with_path
          (let* () = lift (CheckerContext.rewrite arm_commands) in
           let* () =
             map_state ~f:(fun path ->
                 take_arm (Expr.mk_bool taken)
                   {
                     exit with
                     checker = path.checker;
                     next_symbol = path.next_symbol;
                     fact_log = fact_log before exit;
                   })
           in
           run env continuation suffix)
      in
      let exits =
        List.map left_exits ~f:(fun exit -> (true, exit))
        @ List.map right_exits ~f:(fun exit -> (false, exit))
      in
      State.List.fold_left exits ~init:Dead_end ~f:(fun result (taken, exit) ->
          let+ next = resume taken exit in
          combine_outcomes ~loc result next)

let join_at_cut ~run env prefix suffix =
  let open State.Syntax in
  let loc = Stmt.to_loc (List.hd_exn suffix) in
  let* after_depth = lift CheckerContext.scope_depth in
  let* () = map_state ~f:(fun path -> { path with collecting_cut = true }) in
  (* Each path proves the exhale in the cut's lowering with its own heap. *)
  let* exits = with_path (run env (Collect_cut after_depth) prefix) in
  let* () = map_state ~f:(fun path -> { path with collecting_cut = false }) in
  let live =
    List.fold suffix
      ~init:(Set.empty (module QualIdent))
      ~f:(fun accessed stmt -> Stmt.symbols ~accessed stmt)
  in
  let live_snapshots exit = Map.filter_keys exit.cut_snapshots ~f:(Set.mem live) in
  let resume exit =
    with_path
      (let* () = lift (CheckerContext.rewrite exit.commands) in
       let* () =
         map_state ~f:(fun path ->
             {
               path with
               store = exit.cut_store;
               snapshots = exit.cut_snapshots;
               arms = exit.cut_arms;
             })
       in
       run env Done suffix)
  in
  match exits with
  | Dead_end -> State.return Dead_end
  | Reached_end | At_arm_end _ ->
      Error.internal_error loc "Lost the common cut during symbolic execution"
  | At_cut exits ->
      let snapshots = live_snapshots (List.hd_exn exits) in
      if
        List.length exits < 2
        || not
             (List.for_all exits ~f:(fun exit ->
                  Map.equal (List.equal phys_equal) snapshots (live_snapshots exit)))
      then
        State.List.fold_left exits ~init:Dead_end ~f:(fun result exit ->
            let+ next = resume exit in
            combine_outcomes ~loc result next)
      else
        (* Completed arms' assumptions retire at the cut. Select an exit using only
           its durable definitions, then execute the cut and inhale the summary once. *)
        let* selector = fresh ~loc Type.int in
        let path_count = List.length exits in
        let guarded =
          List.mapi
            (List.take exits (path_count - 1))
            ~f:(fun i exit -> (Expr.mk_eq ~loc selector (Expr.mk_int ~loc i), exit))
        in
        let otherwise = Expr.mk_not ~loc (Expr.mk_or ~loc (List.map guarded ~f:fst)) in
        let last_exit = List.last_exn exits in
        let alternatives =
          List.map
            (guarded @ [ (otherwise, last_exit) ])
            ~f:(fun (guard, exit) -> (guard, exit.commands))
        in
        let* () = lift (CheckerContext.rewrite_cut_alternatives alternatives) in
        let store =
          Map.filter_mapi last_exit.cut_store ~f:(fun ~key ~data ->
              if Set.mem live key then
                Some
                  (List.fold_right guarded ~init:data ~f:(fun (guard, exit) value ->
                       let left = Map.find_exn exit.cut_store key in
                       if Expr.alpha_equal left value then value
                       else Expr.mk_ite ~loc guard left value))
              else None)
        in
        (* The arms an exit takes past the conditionals before [prefix] are on the path
           if the exit is selected. *)
        let* () =
          map_state ~f:(fun path ->
              let before = List.length path.arms in
              let arms =
                List.concat_map
                  (List.rev (guarded @ [ (otherwise, last_exit) ]))
                  ~f:(fun (guard, exit) ->
                    List.take exit.cut_arms (List.length exit.cut_arms - before)
                    |> List.map ~f:(fun (arm : Counterexample.path_arm) ->
                        { arm with on_path = Expr.mk_and ~loc [ guard; arm.on_path ] }))
              in
              { path with store; snapshots; arms = arms @ path.arms })
        in
        let* () =
          lift
            (CheckerContext.write_comment
               ("Joined symbolic paths at cut " ^ Loc.to_string_simple loc ^ " ("
              ^ Int.to_string path_count ^ " paths)"))
        in
        run env Done suffix
