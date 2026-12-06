(** Checking of VCG procedure bodies, including guarded branch replay and cuts. *)

open Base
open Ast
open Util
open Smt
open SmtLibAst
open CheckerContext

(** Whether [stmt] has a cut, which retires what is known before it. *)
let rec has_cut (stmt : Stmt.t) =
  match stmt.stmt_desc with
  | Block block -> List.exists block.block_body ~f:has_cut
  | Cond cond -> has_cut cond.cond_then || has_cut cond.cond_else
  | Basic (Spec (Cut, _)) -> true
  | Basic _ | Loop _ | StmtExt _ -> false

(** Checks [stmt] in the body of [curr_callable], the procedure [proc]. *)
let rec check_stmt ~proc curr_callable (stmt : Stmt.t) : unit t =
  let open State.Syntax in
  match stmt.stmt_desc with
  | Block block_desc ->
      let* _ =
        State.List.iter block_desc.block_body ~f:(check_stmt ~proc curr_callable)
      in
      State.return ()
  | Cond ({ cond_test = Some test; _ } as cond_desc) ->
      let* id = enter_branch ~loc:(Stmt.to_loc stmt) test in
      (* Each arm is checked without the facts of the other, which its path contradicts;
         both arms' facts, under their path conditions, then hold after the conditional. *)
      let arm condition branch body =
        in_scope_of_branch
          (let* _ = push_path_condn condition in
           let* _ = in_arm id branch (check_stmt ~proc curr_callable body) in
           pop_path_condn)
      in
      let* _, then_commands = arm test true cond_desc.cond_then in
      let* _, else_commands = arm (Expr.mk_not test) false cond_desc.cond_else in
      rewrite (then_commands @ else_commands)
  | Cond cond_desc ->
      Error.unsupported_error (Stmt.to_loc stmt)
        "Non-deterministic choice is currently not supported."
  | Basic basic_stmt -> (
      match basic_stmt with
      | Assign { assign_lhs; assign_rhs; _ } ->
          (* A variable's definition, which cuts keep. *)
          let types =
            match (assign_lhs, Expr.to_type assign_rhs) with
            | [ _ ], typ -> [ typ ]
            | _, App (Prod, types, _) -> types
            | _ -> Error.internal_error stmt.stmt_loc "An assignment of mismatched arity"
          in
          let lhs = List.map2_exn assign_lhs types ~f:(fun x typ -> Expr.mk_var ~typ x) in
          assume_definition (Expr.mk_eq (Expr.mk_tuple lhs) assign_rhs)
      | Spec (spec_kind, spec) -> (
          let* _ =
            match spec.spec_comment with
            | None -> State.return ()
            | Some c -> write_comment c
          in

          match spec_kind with
          | Assume -> assume_expr ?name:spec.spec_name spec.spec_form
          | Cut -> new_epoch
          | Assert ->
              let* focused = focused_assertion in
              (* With an assertion in focus, the others are assumed, and only its outcome
                 is recorded, not that of the procedure. *)
              let checked, record_proc =
                match focused with
                | None -> (true, true)
                | Some name ->
                    (Option.equal String.equal spec.spec_name (Some name), false)
              in
              let record_outcome outcome =
                let* () =
                  if record_proc then record_result proc outcome else State.return ()
                in
                match spec.spec_name with
                | Some name ->
                    record_result
                      (VerificationMember.assertion_result spec name curr_callable stmt)
                      outcome
                | None -> State.return ()
              in
              let* () =
                if not checked then State.return ()
                else
                  let* query = counterexample_query spec.spec_state in
                  let* result, counterexample =
                    check_valid_with_model
                      ?name:(Option.map spec.spec_name ~f:(fun name -> name ^ "$goal"))
                      ~model:(fun get_values ->
                        Option.map query ~f:(fun query ->
                            Counterexample.collect query ~get_values))
                      spec.spec_form
                  in
                  (* The model's values where the check fails, after its error. *)
                  let counterexample =
                    match Option.join counterexample with
                    | Some counterexample ->
                        Counterexample.to_errors
                          ~certain:(Poly.equal result SmtSolver.Invalid)
                          counterexample
                    | None -> []
                  in
                  match result with
                  | Valid -> (
                      match spec.spec_name with
                      | Some _ -> record_outcome Verified
                      | None -> State.return ())
                  | Invalid | Inconclusive | Timeout ->
                      let diag =
                        Stmt.spec_error_msg spec curr_callable (Stmt.to_loc stmt)
                      in
                      let (outcome : Diagnostics.MemberStatus.outcome), diag =
                        match (result, diag) with
                        | Timeout, (kind, loc, msg) :: related ->
                            ( Timeout,
                              ( kind,
                                loc,
                                msg ^ ". The solver timed out (see --smt-timeout)" )
                              :: related )
                        | _ -> (Failed, diag)
                      in
                      let* () = record_outcome outcome in
                      (* Assume the failed assertion, to check the rest of the callable. *)
                      record_error (diag @ counterexample)
              in
              assume_expr ?name:spec.spec_name spec.spec_form
          | _ ->
              Error.internal_error stmt.stmt_loc
                (Printf.sprintf
                   "Internal error: statement %s reached the backend with an unexpected \
                    spec kind (this indicates a bug in the verifier, not a problem with \
                    your proof)"
                   (Stmt.to_string stmt)))
      | _ ->
          Error.internal_error stmt.stmt_loc
            (Printf.sprintf
               "Internal error: statement %s reached the backend in an unexpected form \
                (this indicates a bug in the verifier, not a problem with your proof)"
               (Stmt.to_string stmt)))
  | _ ->
      Error.internal_error stmt.stmt_loc
        (Printf.sprintf
           "Internal error: statement %s reached the backend in an unexpected form (this \
            indicates a bug in the verifier, not a problem with your proof)"
           (Stmt.to_string stmt))

(** Checks the procedure or lemma [callable] with the body [stmt]. *)
let check fully_qual_name (callable : Ast.Callable.t) stmt proc : unit t =
  let open State.Syntax in
  let call_decl = callable.call_decl in
  let* () = renew_solver fully_qual_name in
  with_scope
  @@
  let* () = start_procedure in
  let* _ =
    write_comment (Stdlib.Format.asprintf "Checking %a" QualIdent.pr fully_qual_name)
  in

  let* _ =
    State.List.iter
      (call_decl.call_decl_formals @ call_decl.call_decl_returns
     @ call_decl.call_decl_locals)
      ~f:(fun local ->
        write (mk_declare_const (QualIdent.from_ident local.var_name) local.var_type))
  in

  let* () = if has_cut stmt then new_epoch else State.return () in
  let* () = check_stmt ~proc fully_qual_name stmt in
  let* focused = focused_assertion in
  if Option.is_none focused then record_result proc Verified else State.return ()
