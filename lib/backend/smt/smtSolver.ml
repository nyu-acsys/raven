open Base
open Util
open SmtLibAst

type validity_result = Valid | Invalid | Inconclusive | Timeout

let parse_sat_result = function
  | "sat" -> Ok Sat
  | "unsat" -> Ok Unsat
  | "unknown" -> Ok Unknown
  | str -> Error str

module SmtSession = struct
  type solver_state = {
    out_descr : Unix.file_descr;
    in_descr : Unix.file_descr;
    pid : int option;
    log_out_chan : Stdio.Out_channel.t option;
    response_timeout : float option;
    mutable pending_input : string;
    mutable closed : bool;
    cancellation : Diagnostics.cancellation option;
        (** Watched while waiting for an answer. *)
  }

  type entry = {
    text : string;
    owners : Ast.QualIdent.t list;
        (** The symbols the command declares or axiomatizes; none if it is always needed.
        *)
    guarded : (string option * Ast.Expr.t) option;
        (** For an assertion guarded by an epoch, its name and formula. *)
  }

  type session = {
    mutable stack_height : int;
    mutable solver_state : solver_state;
    mutable trail : entry list list;
        (** The commands of each open scope, innermost first, each in reverse order. *)
    mutable owners : Ast.QualIdent.t list;  (** Those of the commands written next. *)
    mutable keeping : bool;
        (** Whether cuts keep the assertions written next: definitions of values. *)
    mutable replays : Ast.QualIdent.t -> bool;
        (** Which symbols' commands a reset solver gets again. *)
    mutable pruned_below : int option;
        (** The stack height at the reset that dropped commands, while the scope opened
            after it is open. *)
    mutable behind : bool;
        (** Whether the solver lacks commands it was reset without, so that the commands
            after them wait for the next reset. *)
    mutable checks : int;  (** How many validity checks were made, for their tags. *)
    mutable epochs : (int * Ast.QualIdent.t) list;
        (** The epochs of a procedure with cuts, innermost first: the stack height of each
            one's scope, with the literal that guards its assertions. Checks assume only
            the current one's, so that a cut retires the assertions before it. *)
    restartable : bool;  (** Whether the session started its solver itself. *)
    mutable timed_out : bool;
        (** Whether the solver was replaced because the last query timed out. *)
  }

  type read_error = Response_timeout | End_of_stream | Session_closed | Io_error of exn

  let create_session ?pid ?log_out_chan ?cancellation ?(restartable = false)
      ~response_timeout ~input ~output () =
    {
      stack_height = 0;
      trail = [ [] ];
      owners = [];
      keeping = false;
      replays = (fun _ -> true);
      pruned_below = None;
      behind = false;
      checks = 0;
      epochs = [];
      restartable;
      timed_out = false;
      solver_state =
        {
          out_descr = output;
          in_descr = input;
          pid;
          log_out_chan;
          response_timeout;
          pending_input = "";
          closed = false;
          cancellation;
        };
    }

  let best_effort f = ignore (Result.try_with f)

  (** Whether [error] of [waitpid] says the process is reaped already: on Windows, its
      handle is then gone. *)
  let reaped_already = function
    | Unix.Unix_error (Unix.ECHILD, _, _) -> true
    | Unix.Unix_error (Unix.EBADF, _, _) -> Stdlib.Sys.win32
    | _ -> false

  let rec wait_for_exit pid deadline =
    match Result.try_with (fun () -> Unix.waitpid [ Unix.WNOHANG ] pid) with
    | Ok (waited, _) when waited <> 0 -> true
    | Error error when reaped_already error -> true
    | _ ->
        if Float.(Unix.gettimeofday () >= deadline) then false
        else begin
          best_effort (fun () -> Unix.sleepf 0.01);
          wait_for_exit pid deadline
        end

  (* A killed process ends, so its exit is awaited rather than a deadline. *)
  let rec wait_for_killed pid =
    match Result.try_with (fun () -> Unix.waitpid [] pid) with
    | Ok _ -> true
    | Error (Unix.Unix_error (Unix.EINTR, _, _)) -> wait_for_killed pid
    | Error error -> reaped_already error

  let reap_solver pid =
    if not (wait_for_exit pid (Unix.gettimeofday () +. 0.2)) then begin
      best_effort (fun () -> Unix.kill pid Stdlib.Sys.sigkill);
      if not (wait_for_killed pid) then
        Logs.warn (fun m -> m "Could not reap the Z3 process during session cleanup")
    end

  let is_closed session = session.solver_state.closed

  (** Ends the solver process of [state], and closes its log unless [keep_log]. *)
  let stop_state ?(keep_log = false) state =
    if not state.closed then begin
      state.closed <- true;
      (* Closing stdin requests exit without risking another write to a broken pipe. *)
      best_effort (fun () -> Unix.close state.out_descr);
      best_effort (fun () -> Unix.close state.in_descr);
      if not keep_log then
        Option.iter state.log_out_chan ~f:Stdio.Out_channel.close_no_err;
      Option.iter state.pid ~f:(fun pid -> best_effort (fun () -> reap_solver pid))
    end

  let stop_solver session = stop_state session.solver_state

  (** A session with a new Z3 process, writing its log to [log_out_chan]. *)
  let spawn ?log_out_chan ?cancellation ~response_timeout () =
    (* Broken solver pipes must raise write errors instead of terminating Raven. *)
    best_effort (fun () ->
        Stdlib.Sys.set_signal Stdlib.Sys.sigpipe Stdlib.Sys.Signal_ignore);
    let transferred = ref false in
    Stdlib.Fun.protect ~finally:(fun () ->
        if not !transferred then
          Option.iter log_out_chan ~f:Stdio.Out_channel.close_no_err)
    @@ fun () ->
    let stdin_read, stdin_write = Unix.pipe ~cloexec:true () in
    let close_descr fd = best_effort (fun () -> Unix.close fd) in
    Stdlib.Fun.protect ~finally:(fun () ->
        close_descr stdin_read;
        if not !transferred then close_descr stdin_write)
    @@ fun () ->
    let stdout_read, stdout_write = Unix.pipe ~cloexec:true () in
    let pid = ref None in
    Stdlib.Fun.protect ~finally:(fun () ->
        close_descr stdout_write;
        if not !transferred then begin
          close_descr stdout_read;
          Option.iter !pid ~f:(fun pid -> best_effort (fun () -> reap_solver pid))
        end)
    @@ fun () ->
    let child =
      Unix.create_process "z3" [| "z3"; "-in" |] stdin_read stdout_write Unix.stderr
    in
    pid := Some child;
    let session =
      create_session ~pid:child ?log_out_chan ?cancellation ~restartable:true
        ~response_timeout ~input:stdout_read ~output:stdin_write ()
    in
    transferred := true;
    session

  let start_solver ?(logging = true) ?cancellation ?(response_timeout = Some 30.) () =
    let log_out_chan =
      if logging then Some (Stdio.Out_channel.create "log.smt2") else None
    in
    spawn ?log_out_chan ?cancellation ~response_timeout ()

  let write_text ?(log = true) session text =
    let state = session.solver_state in
    if state.closed then
      Error.internal_error Loc.dummy "Cannot write to a closed SMT session";
    let fail_write exn =
      Error.internal_error Loc.dummy
        ("Failed to write SMT session output: " ^ Exn.to_string exn)
    in
    Option.iter
      (if log then state.log_out_chan else None)
      ~f:(fun out_chan ->
        match
          Result.try_with (fun () ->
              Stdio.Out_channel.output_string out_chan text;
              Stdio.Out_channel.flush out_chan)
        with
        | Ok () -> ()
        | Error exn -> fail_write exn);
    let rec output offset =
      if offset < String.length text then
        match
          Result.try_with (fun () ->
              Unix.write_substring state.out_descr text offset
                (String.length text - offset))
        with
        | Ok 0 -> Error.internal_error Loc.dummy "The Z3 input pipe accepted no data"
        | Ok count -> output (offset + count)
        | Error (Unix.Unix_error (Unix.EINTR, _, _)) -> output offset
        | Error exn -> fail_write exn
    in
    if not session.behind then output 0

  let write_command session cmd = write_text session (SmtLibAst.command_to_string cmd)

  let write session cmd =
    match cmd with
    | Push _ | Pop _ | CheckSat _ | GetModel _ | GetInfo _ | GetValue _ | GetUnsatCore _
    | Exit _ ->
        Error.internal_error Loc.dummy
          "Cannot write a solver control command directly; use session operations"
    | _ ->
        let text = SmtLibAst.command_to_string cmd in
        let entry = { text; owners = session.owners; guarded = None } in
        session.trail <-
          (match session.trail with
          | level :: levels -> (entry :: level) :: levels
          | [] -> [ [ entry ] ]);
        write_text session text

  (** Writes the commands of [f] as ones that cuts keep. *)
  let keeping session ~f =
    session.keeping <- true;
    let result = f () in
    session.keeping <- false;
    result

  (** Writes the commands of [f] as those of the symbols [owners]. *)
  let with_owners session owners ~f =
    let outer = session.owners in
    session.owners <- owners;
    let result = f () in
    session.owners <- outer;
    result

  let write_comment session cmnt = write_text session (SmtLibAst.comment_to_string cmnt)

  let read_response session =
    let state = session.solver_state in
    let deadline =
      Option.map state.response_timeout ~f:(fun timeout ->
          Unix.gettimeofday () +. timeout)
    in
    let bytes = Bytes.create 4096 in
    let rec read_line () =
      if state.closed then Error Session_closed
      else
        match String.lfindi state.pending_input ~f:(fun _ c -> Char.equal c '\n') with
        | Some index ->
            let line = String.prefix state.pending_input index in
            state.pending_input <- String.drop_prefix state.pending_input (index + 1);
            Ok (String.chop_suffix_if_exists line ~suffix:"\r")
        | None -> (
            let remaining =
              Option.value_map deadline ~default:(-1.) ~f:(fun deadline ->
                  Float.max 0. (deadline -. Unix.gettimeofday ()))
            in
            if Float.(remaining = 0.) then Error Response_timeout
            else
              (* A server's run waits for its cancellation too. *)
              let cancellation =
                Option.to_list
                  (Option.map state.cancellation ~f:(fun c -> c.Diagnostics.input))
              in
              match
                Result.try_with (fun () ->
                    Unix.select (state.in_descr :: cancellation) [] [] remaining)
              with
              | Error (Unix.Unix_error (Unix.EINTR, _, _)) -> read_line ()
              | Error exn -> Error (Io_error exn)
              | Ok ([], _, _) -> Error Response_timeout
              | Ok (ready, _, _)
                when not (List.mem ready state.in_descr ~equal:Poly.equal) ->
                  if Option.exists state.cancellation ~f:(fun c -> c.poll ()) then
                    raise Diagnostics.Cancelled;
                  read_line ()
              | Ok _ -> (
                  match
                    Result.try_with (fun () ->
                        Unix.read state.in_descr bytes 0 (Bytes.length bytes))
                  with
                  | Error
                      (Unix.Unix_error
                         ((Unix.EINTR | Unix.EAGAIN | Unix.EWOULDBLOCK), _, _)) ->
                      read_line ()
                  | Error exn -> Error (Io_error exn)
                  | Ok 0 -> Error End_of_stream
                  | Ok count ->
                      state.pending_input <-
                        state.pending_input ^ Stdlib.Bytes.sub_string bytes 0 count;
                      read_line ()))
    in
    read_line ()

  let response_line = function
    | Ok line -> line
    | Error End_of_stream ->
        Error.internal_error Loc.dummy
          "Lost communication with the Z3 process while checking this proof obligation \
           -- Z3 may have crashed or been killed; re-run with --verbosity=debug to \
           inspect log.smt2"
    | Error Response_timeout ->
        Error.internal_error Loc.dummy
          "Timed out waiting for a response from Z3 (re-run with --verbosity=debug to \
           inspect log.smt2)"
    | Error Session_closed ->
        Error.internal_error Loc.dummy "Cannot read from a closed SMT session"
    | Error (Io_error exn) ->
        Error.internal_error Loc.dummy ("Failed to read Z3 output: " ^ Exn.to_string exn)

  (** Sends the session's scopes and commands to its solver again, which the log already
      has, of the commands of symbols only those of the symbols it [replays]. *)
  let replay session =
    let replayed ({ owners; _ } : entry) =
      List.is_empty owners || List.exists owners ~f:session.replays
    in
    List.iteri (List.rev session.trail) ~f:(fun depth level ->
        if depth > 0 then write_text ~log:false session (command_to_string (mk_push 1));
        List.iter (List.rev level) ~f:(fun entry ->
            if replayed entry then write_text ~log:false session entry.text))

  (** Starts a new epoch, guarded by a fresh literal: the assertions of the current one
      are retired until the current scope is closed. *)
  let new_epoch session =
    (* A cut in the scope of the first epoch, the procedure's, is never undone: its
       retired assertions leave the solver, which a reset replays without them. *)
    let outermost =
      Option.exists (List.last session.epochs) ~f:(fun (height, _) ->
          height = session.stack_height)
    in
    if outermost && not session.solver_state.closed then begin
      session.trail <-
        List.map session.trail
          ~f:(List.filter ~f:(fun entry -> Option.is_none entry.guarded));
      write_text session
        (SmtLibAst.comment_to_string "A reset solver replays the commands a cut keeps");
      write_text ~log:false session "(reset)\n";
      replay session
    end;
    session.checks <- session.checks + 1;
    let literal =
      Ast.QualIdent.from_ident (Ast.Ident.make Loc.dummy "$epoch" session.checks)
    in
    write session (mk_declare_const literal Ast.Type.bool);
    session.epochs <- (session.stack_height, literal) :: session.epochs

  (** Replaces the solver by a new process with the same scopes and commands. *)
  let restart session =
    let state = session.solver_state in
    let fresh =
      spawn ?log_out_chan:state.log_out_chan ?cancellation:state.cancellation
        ~response_timeout:state.response_timeout ()
    in
    stop_state ~keep_log:true state;
    session.solver_state <- fresh.solver_state;
    write_text session
      (SmtLibAst.comment_to_string
         "Z3 did not respond in time: a new process replays the commands above");
    replay session

  (** Resets the solver and replays the session's scopes and commands, so that what the
      checks before left in the solver's search state does not affect the checks after. Of
      the commands of symbols, only those of symbols in [keep] are replayed. *)
  let renew ?keep session =
    if not session.solver_state.closed then begin
      session.behind <- false;
      session.replays <- Option.value keep ~default:(fun _ -> true);
      session.pruned_below <- Option.map keep ~f:(fun _ -> session.stack_height);
      write_text session
        (SmtLibAst.comment_to_string
           (if Option.is_some keep then
              "A reset solver replays the commands above that the next check can use"
            else "A reset solver replays the commands above"));
      write_text ~log:false session "(reset)\n";
      replay session
    end

  (** Gives up on a solver that did not respond in time: its late answer would put the
      session out of step. A solver Raven started is replaced, so that checking goes on;
      otherwise the session is closed. *)
  let abandon session =
    if session.restartable then begin
      Logs.info (fun m -> m "Z3 did not respond in time; restarting it");
      restart session;
      session.timed_out <- true
    end
    else begin
      Logs.info (fun m -> m "Z3 did not respond in time; stopping it");
      stop_solver session
    end

  (** Sends the satisfiability check [text] and reads its result. *)
  let check session text : sat_result =
    session.timed_out <- false;
    if session.behind then renew session;
    write_text session text;
    match read_response session with
    | Error Response_timeout ->
        (* A query that runs past the timeout is unknown, whether or not Z3 has noticed
           yet. *)
        abandon session;
        Unknown
    | response -> (
        match parse_sat_result (response_line response) with
        | Ok result -> result
        | Error str ->
            Error.fail ~lbl:Internal Loc.dummy
              (Printf.sprintf
                 "Z3 returned unexpected output while checking this proof obligation: %s \
                  (re-run with --verbosity=debug to inspect log.smt2)"
                 str))

  let check_sat session : sat_result =
    check session (SmtLibAst.command_to_string (mk_check_sat ()))

  (** Why the last [check_sat] returned [Unknown]. *)
  let unknown_reason session : validity_result =
    if session.solver_state.closed || session.timed_out then Timeout
    else begin
      write_command session (mk_get_info ":reason-unknown");
      match read_response session with
      | Error Response_timeout ->
          abandon session;
          Timeout
      | response ->
          let reason = response_line response in
          if
            String.is_substring reason ~substring:"timeout"
            || String.is_substring reason ~substring:"canceled"
          then Timeout
          else Inconclusive
    end

  let solver_version session =
    write_command session (mk_get_info ":version");
    response_line (read_response session)

  let push session =
    write_command session (mk_push 1);
    session.stack_height <- session.stack_height + 1;
    session.trail <- [] :: session.trail

  let pop session =
    if session.stack_height <= 0 then Error.internal_error Loc.dummy "pop on empty stack";
    write_command session (mk_pop 1);
    session.stack_height <- session.stack_height - 1;
    session.epochs <-
      List.drop_while session.epochs ~f:(fun (height, _) -> session.stack_height < height);
    Option.iter session.pruned_below ~f:(fun height ->
        if session.stack_height <= height then begin
          session.pruned_below <- None;
          session.behind <- true
        end);
    session.trail <- List.tl_exn session.trail

  let with_scope session ~f =
    push session;
    let completed = ref false in
    Stdlib.Fun.protect
      ~finally:(fun () ->
        if not session.solver_state.closed then
          match Result.try_with (fun () -> pop session) with
          | Ok () -> ()
          | Error exn ->
              let backtrace = Stdlib.Printexc.get_raw_backtrace () in
              stop_solver session;
              if !completed then Stdlib.Printexc.raise_with_backtrace exn backtrace)
      (fun () ->
        let result = f () in
        completed := true;
        result)

  (** Runs [f] in a new scope, returning its result with the commands written in the
      scope, outside nested ones. *)
  let scoped_commands session ~f =
    let commands = ref [] in
    let result =
      with_scope session ~f:(fun () ->
          let result = f () in
          commands := List.rev (List.hd_exn session.trail);
          result)
    in
    (result, !commands)

  let add_entry session entry =
    session.trail <-
      (match session.trail with
      | level :: levels -> (entry :: level) :: levels
      | [] -> [ [ entry ] ]);
    write_text session entry.text

  (** The assertion of [expr], guarded by the current epoch's literal if there is one and
      [expr] is not a definition that cuts keep. *)
  let guarded_entry ?name session expr =
    match session.epochs with
    | (_, literal) :: _ when not session.keeping ->
        let guard = Ast.Expr.mk_app ~typ:Ast.Type.bool (Var literal) [] in
        {
          text =
            SmtLibAst.command_to_string (mk_assert ?name (Ast.Expr.mk_impl guard expr));
          owners = session.owners;
          guarded = Some (name, expr);
        }
    | _ ->
        {
          text = SmtLibAst.command_to_string (mk_assert ?name expr);
          owners = session.owners;
          guarded = None;
        }

  (** Writes the [commands] again, in the current scope, under its current epoch. *)
  let rewrite session commands =
    List.iter commands ~f:(fun entry ->
        match entry.guarded with
        | Some (name, expr) -> add_entry session (guarded_entry ?name session expr)
        | None -> add_entry session entry)

  let assert_expr ?name session expr =
    add_entry session (guarded_entry ?name session expr)

  (** The response to a command whose answer is an S-expression, which may span several
      lines. *)
  let read_sexp_response session =
    let rec read acc depth =
      match read_response session with
      | Error _ as error -> error
      | Ok line ->
          let depth =
            String.fold line ~init:depth ~f:(fun depth c ->
                match c with '(' -> depth + 1 | ')' -> depth - 1 | _ -> depth)
          in
          let acc = acc ^ line ^ "\n" in
          if depth <= 0 then Ok acc else read acc depth
    in
    read "" 0

  (** The values of [terms] in the solver's model, in their order, if it has one. *)
  let get_values session (terms : term list) : Sexplib.Sexp.t list option =
    write_command session (mk_get_value terms);
    match read_sexp_response session with
    | Error Response_timeout ->
        abandon session;
        None
    | Error _ -> None
    | Ok text -> (
        match Result.try_with (fun () -> Sexplib.Sexp.of_string text) with
        | Ok (List pairs) when List.length pairs = List.length terms ->
            Option.all
              (List.map pairs ~f:(function
                | Sexplib.Sexp.List [ _; value ] -> Some value
                | _ -> None))
        | _ -> None)

  (* The negation of [expr] is assumed under a fresh tag, rather than in a scope of its
     own, so that the solver keeps what it learned between checks. *)
  let check_valid_with_model ?name session expr ~model =
    session.checks <- session.checks + 1;
    let tag =
      Ast.QualIdent.from_ident (Ast.Ident.make Loc.dummy "$check" session.checks)
    in
    write session (mk_declare_const tag Ast.Type.bool);
    let tag_expr = Ast.Expr.mk_app ~typ:Ast.Type.bool (Var tag) [] in
    assert_expr ?name session (Ast.Expr.mk_impl tag_expr (Ast.Expr.mk_not expr));
    (* The current epoch's assertions hold; the retired epochs' are switched off. *)
    let pr_assumption ppf (literal, live) =
      if live then SmtLibAst.pr_smt_ident ppf literal
      else Stdlib.Format.fprintf ppf "(not %a)" SmtLibAst.pr_smt_ident literal
    in
    let assumptions =
      (tag, true) :: List.mapi session.epochs ~f:(fun i (_, literal) -> (literal, i = 0))
    in
    let result =
      match
        check session
          (Stdlib.Format.asprintf "(check-sat-assuming (%a))@."
             (Stdlib.Format.pp_print_list ~pp_sep:Stdlib.Format.pp_print_space
                pr_assumption)
             assumptions)
      with
      | Unsat -> Valid
      | Sat -> Invalid
      | Unknown -> unknown_reason session
    in
    let model =
      match result with
      | Invalid | Inconclusive -> Some (model (get_values session))
      | Valid | Timeout -> None
    in
    (result, model)

  let check_valid ?name session expr =
    fst (check_valid_with_model ?name session expr ~model:(fun _ -> ()))

  module ForTesting = struct
    type nonrec read_error = read_error =
      | Response_timeout
      | End_of_stream
      | Session_closed
      | Io_error of exn

    let of_owned_descriptors ?pid ?log_out_chan ~response_timeout ~input ~output () =
      create_session ?pid ?log_out_chan ~response_timeout ~input ~output ()

    let read_response = read_response
    let stack_height session = session.stack_height
  end
end

type session = SmtSession.session

let init ?(logging = true) ?cancellation timeout : session =
  let response_timeout =
    if timeout > 0 then Some (Float.of_int timeout /. 1000.) else None
  in
  SmtSession.start_solver ~logging ?cancellation ~response_timeout ()

(** Closes and reaps the session without replacing an error from verification. *)
let stop (session : session) = SmtSession.stop_solver session
