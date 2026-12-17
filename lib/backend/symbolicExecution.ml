(** Experimental symbolic execution of resource transfers. *)

open Base
open Ast
open Expr
open Stmt
open Util
open SymbolicHeap
open SymbolicLowering
open SymbolicPath
open SymbolicTransfer
open SymbolicJoins

let rec run env continuation = function
  | [] -> (
      let open State.Syntax in
      match continuation with
      | Done -> State.return Reached_end
      | Collect_cut after_depth ->
          let* path = get_state in
          let+ commands = lift (CheckerContext.cut_definitions ~after_depth) in
          At_cut
            [
              {
                cut_store = path.store;
                cut_snapshots = path.snapshots;
                cut_arms = path.arms;
                commands;
              };
            ]
      | Collect_arm { after_depth; _ } ->
          let* path = get_state in
          let+ arm_commands = lift (CheckerContext.scope_commands ~after_depth) in
          At_arm_end [ { exit = path; arm_commands } ]
      | Exit_arm { loc; epochs; equality; fact_log; suffix; outer; _ } ->
          (* A cut inside an arm retires facts only until that arm ends. *)
          let* () = lift (CheckerContext.resume_epochs epochs) in
          let* () =
            map_state ~f:(fun path ->
                let log = Option.value_exn path.fact_log in
                let equality =
                  if log.cuts = fact_log.cuts then path.equality
                  else resume_facts ~loc equality fact_log log
                in
                let fact_log =
                  match outer with
                  | Done | Collect_cut _ -> None
                  | Exit_arm _ | Collect_arm _ -> Some log
                in
                { path with equality; fact_log })
          in
          run env outer suffix)
  | stmt :: rest -> (
      let open State.Syntax in
      let loc = Stmt.to_loc stmt in
      let* path = get_state in
      let () = Diagnostics.check_cancelled path.checker.diagnostics in
      match stmt.stmt_desc with
      | Block block -> run env continuation (block.block_body @ rest)
      | Cond { cond_test; cond_then; cond_else; _ } ->
          let branch taken guard body =
            with_path
              (let* () = assume guard in
               let* () =
                 State.Option.iter cond_test ~f:(fun test ->
                     map_state ~f:(take_arm ~stmt_loc:loc test (Expr.mk_bool taken)))
               in
               let* dead = unreachable env in
               if dead then State.return Dead_end
               else if env.has_cut then
                 let* epochs = lift CheckerContext.checkpoint_epochs in
                 let* path = get_state in
                 let fact_log =
                   Option.value path.fact_log ~default:{ entries = []; cuts = 0 }
                 in
                 let* () =
                   map_state ~f:(fun path -> { path with fact_log = Some fact_log })
                 in
                 run env
                   (Exit_arm
                      {
                        loc;
                        guard;
                        epochs;
                        equality = path.equality;
                        fact_log;
                        suffix = rest;
                        outer = continuation;
                      })
                   [ body ]
               else run env continuation (body :: rest))
          in
          let common_cut =
            match continuation with
            | Done
              when env.join_paths && env.has_cut && not (ResourceProgram.has_cut stmt) ->
                split_before_cut rest
            | Done | Exit_arm _ | Collect_cut _ | Collect_arm _ -> None
          in
          begin match common_cut with
          | Some (prefix, suffix) -> join_at_cut ~run env (stmt :: prefix) suffix
          | None ->
              let* yes, no =
                match cond_test with
                | Some test ->
                    let+ evaluate =
                      prepare_eval env ~equality:(retained_equality path) ~loc path.heap
                        [ test ]
                    in
                    let test = evaluate path.store test in
                    (test, Expr.mk_not test)
                | None -> State.return (Expr.mk_bool true, Expr.mk_bool true)
              in
              if
                env.join_paths && Option.is_some cond_test
                && ((not (List.is_empty rest))
                   || match continuation with Collect_arm _ -> true | _ -> false)
                && joinable cond_then && joinable cond_else
                && (Option.is_some env.joined_before_cut
                   || not (env.has_cut && cuts_remain continuation rest))
              then
                join_branch ~run env continuation ~loc ~test:cond_test ~yes ~no cond_then
                  cond_else rest
              else
                let* left = branch true yes cond_then in
                let+ right = branch false no cond_else in
                combine_outcomes ~loc left right
          end
      | Basic (Assign assignment) ->
          (* The SMT definition survives a cut, so use only facts that also survive. *)
          let equality = retained_equality path in
          let* evaluate =
            prepare_eval env ~equality ~loc path.heap [ assignment.assign_rhs ]
          in
          let* () =
            assign loc assignment.assign_lhs (evaluate path.store assignment.assign_rhs)
          in
          run env continuation rest
      | Basic (Havoc havoced) ->
          let* () = havoc env loc havoced.havoc_var in
          run env continuation rest
      | Basic (FieldWrite field_write) ->
          let write = resolve env (prepare_field_write ~loc field_write) in
          let* evaluate =
            prepare_eval env ~equality:path.equality ~loc path.heap
              [ field_write.field_write_ref; write.chunk ]
          in
          let value = evaluate path.store in
          let key = value field_write.field_write_ref in
          let chunk = value write.chunk in
          let* () =
            State.List.iter write.checks ~f:(fun spec -> transfer env stmt spec Assert)
          in
          let* () = update_heap ~loc write.resource.family key chunk in
          run env continuation rest
      | Basic (Spec ((Assume | Inhale), { spec_form = App (Bool false, [], _); _ })) ->
          State.return Dead_end
      | Basic (Spec (Exhale, ({ spec_form = App (Var name, [], _); _ } as spec)))
        when is_permission spec.spec_form && QualIdent.is_local name
             && (Map.mem path.snapshots name
                || ProgUtils.is_abort_frame (QualIdent.unqualify name)) ->
          let saved =
            match Map.find path.snapshots name with
            | Some saved -> saved
            | None ->
                Error.internal_error loc "Exhale of an uninitialized permission snapshot"
          in
          let* () = exhale_snapshot env stmt spec saved in
          run env continuation rest
      | Basic (Spec (kind, spec)) ->
          (* A chunk the next inhale gives back stays in the heap. *)
          let fused = match kind with Exhale -> fusion env spec rest | _ -> None in
          let* () =
            match kind with
            | Inhale -> transfer env stmt spec Inhale
            | Exhale -> transfer ?fused env stmt spec Exhale
            | Assert -> transfer env stmt spec Assert
            | Assume -> transfer env stmt spec Inspect
            | Cut { retire = false } -> map_state ~f:(fun path -> { path with heap = [] })
            | Cut { retire = true } ->
                let* () = lift CheckerContext.new_epoch in
                let* () =
                  map_state ~f:(fun path ->
                      {
                        path with
                        heap = [];
                        equality = Option.value_exn path.definitions;
                        fact_log =
                          Option.map path.fact_log ~f:(fun log ->
                              { log with cuts = log.cuts + 1 });
                      })
                in
                (* The new epoch still runs under the enclosing branch conditions. *)
                State.List.iter (arm_guards [] continuation) ~f:assume
          in
          run env continuation rest
      | Basic (Reveal names) ->
          let* () = lift (CheckerContext.reveal names) in
          run env continuation rest
      | Basic (Snapshot name) ->
          if not (Option.exists (Map.find env.locals name) ~f:is_permission_type) then
            Error.internal_error loc "Snapshot assigned to a variable not of type Perm";
          let* () =
            map_state ~f:(fun path ->
                { path with snapshots = Map.set path.snapshots ~key:name ~data:path.heap })
          in
          run env continuation rest
      | Basic _ | Loop _ | StmtExt _ -> unlowered_stmt stmt)

let check ~branch_timeout ~join_paths tbl name (callable : Callable.t) body procedure =
  let open State.Syntax in
  let has_cut = ResourceProgram.has_cut body in
  let check joined_before_cut =
    CheckerContext.with_procedure name
      (let* focus = CheckerContext.focused_assertion in
       let* () =
         CheckerContext.write_comment
           (Stdlib.Format.asprintf "Symbolic execution of %a" QualIdent.pr name)
       in
       let decl = callable.call_decl in
       let declarations =
         decl.call_decl_formals @ decl.call_decl_returns @ decl.call_decl_locals
       in
       let locals =
         List.fold declarations
           ~init:(Map.empty (module QualIdent))
           ~f:(fun locals vd ->
             Map.set locals ~key:(QualIdent.from_ident vd.var_name) ~data:vd.var_type)
       in
       let env =
         {
           table = SymbolTbl.goto name tbl;
           callable = name;
           procedure;
           locals;
           focus;
           branch_timeout;
           join_paths;
           has_cut;
           joined_before_cut;
         }
       in
       let execute =
         let* () =
           if env.has_cut then lift CheckerContext.new_epoch else State.return ()
         in
         let* () =
           State.List.iter declarations ~f:(fun vd ->
               if is_permission_type vd.var_type then State.return ()
               else havoc env vd.var_loc (QualIdent.from_ident vd.var_name))
         in
         run env Done [ body ]
       in
       let* () =
        fun checker ->
         let path, _ =
           execute
             {
               checker;
               store = Map.empty (module QualIdent);
               heap = [];
               snapshots = Map.empty (module QualIdent);
               next_symbol = 0;
               equality = TermEquality.empty;
               definitions = Option.some_if env.has_cut TermEquality.empty;
               fact_log = None;
               collecting_cut = false;
               arms = [];
               fusion = None;
               inverses = [];
             }
         in
         (path.checker, ())
       in
       if Option.is_none focus then CheckerContext.record_result procedure Verified
       else State.return ())
  in
  if not (join_paths && has_cut) then check None
  else fun (context : CheckerContext.context) ->
    let joined_before_cut = ref false in
    (* Publish only the findings of the attempt that is kept. *)
    let tentative = Diagnostics.tentative context.diagnostics in
    let attempted, () =
      check (Some joined_before_cut) { context with diagnostics = tentative }
    in
    if !joined_before_cut && (attempted.failed || Diagnostics.has_errors tentative) then
      (* An earlier split may have proved one arm infeasible before the cut. *)
      (let* () =
         CheckerContext.write_comment
           "Retrying symbolic execution without joins before cuts"
       in
       check None)
        context
    else
      CheckerContext.commit_tentative tentative
        { attempted with diagnostics = context.diagnostics }
