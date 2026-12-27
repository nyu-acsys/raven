open Base
open Raven
open Backend
open Smt.SmtSolver
open SmtSession
open ForTesting

let best_effort f = ignore (Result.try_with f)

let rec write_all fd text offset =
  if offset < String.length text then begin
    let written = Unix.write_substring fd text offset (String.length text - offset) in
    assert (written > 0);
    write_all fd text (offset + written)
  end

let with_session ?(response_timeout = Some 0.05) ?(spawn_child = false) f =
  let response_read, response_write = Unix.pipe ~cloexec:true () in
  let query_read, query_write = Unix.pipe ~cloexec:true () in
  let log_file = Stdlib.Filename.temp_file "raven-smt-lifecycle-" ".smt2" in
  let log_out = Stdio.Out_channel.create log_file in
  let pid =
    if spawn_child then
      Some
        (Unix.create_process Stdlib.Sys.executable_name
           [| Stdlib.Sys.executable_name; "--ignore-stdin" |]
           Unix.stdin Unix.stdout Unix.stderr)
    else None
  in
  let session =
    of_owned_descriptors ?pid ~log_out_chan:log_out ~response_timeout ~input:response_read
      ~output:query_write ()
  in
  Stdlib.Fun.protect
    ~finally:(fun () ->
      stop session;
      best_effort (fun () -> Unix.close response_write);
      best_effort (fun () -> Unix.close query_read);
      best_effort (fun () -> Stdlib.Sys.remove log_file))
    (fun () -> f session response_write log_out pid)

let test_buffered_replies () =
  with_session (fun session response_write _ _ ->
      write_all response_write "sat\r\nunsat\n" 0;
      assert (
        Result.equal String.equal (fun _ _ -> false) (read_response session) (Ok "sat"));
      assert (
        Result.equal String.equal (fun _ _ -> false) (read_response session) (Ok "unsat")))

let test_fragmented_reply () =
  with_session (fun session response_write _ _ ->
      write_all response_write "sa" 0;
      assert (
        match read_response session with Error Response_timeout -> true | _ -> false);
      write_all response_write "t\n" 0;
      assert (
        Result.equal String.equal (fun _ _ -> false) (read_response session) (Ok "sat")))

(* A solver that does not respond in time makes the query time out and closes the
   session. *)
let test_unresponsive_solver () =
  with_session (fun session _ _ _ ->
      assert (
        match check_valid session (Ast.Expr.mk_bool true) with
        | Timeout -> true
        | _ -> false);
      assert (match read_response session with Error Session_closed -> true | _ -> false))

let test_partial_eof () =
  with_session (fun session response_write _ _ ->
      write_all response_write "sa" 0;
      Unix.close response_write;
      assert (match read_response session with Error End_of_stream -> true | _ -> false))

let test_idempotent_stop () =
  with_session (fun session _ log_out _ ->
      let copy = session in
      stop session;
      stop copy;
      assert (match read_response copy with Error Session_closed -> true | _ -> false);
      assert (
        Result.is_error
          (Result.try_with (fun () -> Stdio.Out_channel.output_string log_out "closed")));
      assert (Result.is_error (Result.try_with (fun () -> write_comment copy "closed"))))

let test_forced_stop_and_reap () =
  with_session ~spawn_child:true (fun session _ _ pid ->
      let pid = Option.value_exn pid in
      let started = Unix.gettimeofday () in
      stop session;
      assert (Float.(Unix.gettimeofday () -. started < 1.5));
      assert (
        match Result.try_with (fun () -> Unix.waitpid [ Unix.WNOHANG ] pid) with
        | Error (Unix.Unix_error (Unix.ECHILD, _, _)) -> true
        | Error (Unix.Unix_error (Unix.EBADF, _, _)) when Stdlib.Sys.win32 -> true
        | _ -> false))

let test_original_error_survives_broken_pipe () =
  let pipe_read, pipe_write = Unix.pipe () in
  let response_read, response_write = Unix.pipe () in
  let result =
    Stdlib.Fun.protect
      ~finally:(fun () ->
        best_effort (fun () -> Unix.close pipe_read);
        best_effort (fun () -> Unix.close pipe_write);
        best_effort (fun () -> Unix.close response_write))
      (fun () ->
        Unix.close pipe_read;
        let session =
          of_owned_descriptors ~response_timeout:None ~input:response_read
            ~output:pipe_write ()
        in
        Result.try_with (fun () ->
            Stdlib.Fun.protect
              ~finally:(fun () -> stop session)
              (fun () -> failwith "original verification error")))
  in
  assert (
    match result with
    | Error (Failure message) -> String.equal message "original verification error"
    | _ -> false)

let test_scope_cleanup_failure ~body_fails =
  best_effort (fun () ->
      Stdlib.Sys.set_signal Stdlib.Sys.sigpipe Stdlib.Sys.Signal_ignore);
  let pipe_read, pipe_write = Unix.pipe () in
  let response_read, response_write = Unix.pipe () in
  let session =
    of_owned_descriptors ~response_timeout:None ~input:response_read ~output:pipe_write ()
  in
  Stdlib.Fun.protect
    ~finally:(fun () ->
      stop session;
      best_effort (fun () -> Unix.close pipe_read);
      Unix.close response_write)
    (fun () ->
      let result =
        Result.try_with (fun () ->
            with_scope session ~f:(fun () ->
                Unix.close pipe_read;
                if body_fails then failwith "original scope error"))
      in
      assert (
        match result with
        | Error (Failure message) when body_fails ->
            String.equal message "original scope error"
        | Error _ when not body_fails -> true
        | _ -> false);
      assert (match read_response session with Error Session_closed -> true | _ -> false))

(* What the pipe [fd] holds, read up to a marker written behind it through [writer]:
   reads that would not block need sockets on Windows. *)
let drain ~writer fd =
  let marker = "; drained\n" in
  write_all writer marker 0;
  let buffer = Bytes.create 65536 in
  let rec go acc =
    match String.substr_index acc ~pattern:marker with
    | Some index -> String.prefix acc index
    | None -> (
        match Unix.read fd buffer 0 (Bytes.length buffer) with
        | 0 -> acc
        | count -> go (acc ^ Bytes.To_string.sub buffer ~pos:0 ~len:count))
  in
  go ""

(* A reset that keeps the commands of some symbols only gives the solver the others
   again before a later query, and holds back the commands after the check it was for
   until then. *)
let test_pruned_renew () =
  let query_read, query_write = Unix.pipe ~cloexec:true () in
  let response_read, response_write = Unix.pipe ~cloexec:true () in
  let session =
    of_owned_descriptors ~response_timeout:(Some 1.) ~input:response_read
      ~output:query_write ()
  in
  Stdlib.Fun.protect
    ~finally:(fun () ->
      stop session;
      best_effort (fun () -> Unix.close response_write);
      best_effort (fun () -> Unix.close query_read))
    (fun () ->
      let symbol name = Ast.QualIdent.from_ident (Ast.Ident.make Util.Loc.dummy name 0) in
      let declare name =
        with_owners session
          [ symbol name ]
          ~f:(fun () -> write session (Smt.SmtLibAst.mk_declare_sort (symbol name) 0))
      in
      let has sent name = String.is_substring sent ~substring:("." ^ name ^ " 0)") in
      declare "A";
      declare "B";
      ignore (drain ~writer:query_write query_read);
      renew ~keep:(Ast.QualIdent.equal (symbol "A")) session;
      let sent = drain ~writer:query_write query_read in
      assert (has sent "A" && not (has sent "B"));
      with_scope session ~f:(fun () -> declare "D");
      declare "C";
      assert (not (has (drain ~writer:query_write query_read) "C"));
      write_all response_write "sat\n" 0;
      ignore (check_sat session);
      let sent = drain ~writer:query_write query_read in
      assert (has sent "A" && has sent "B" && has sent "C" && not (has sent "D"));
      (* A reset gives the solver its options before the commands, new ones if given. *)
      let option value = [ Smt.SmtLibAst.mk_set_option ":smt.case_split" value ] in
      let position sent pattern = String.substr_index_exn sent ~pattern in
      set_options session (option "3");
      ignore (drain ~writer:query_write query_read);
      renew session;
      let sent = drain ~writer:query_write query_read in
      assert (position sent ":smt.case_split 3" < position sent ".A 0)");
      renew ~options:(option "1") session;
      let sent = drain ~writer:query_write query_read in
      assert (position sent ":smt.case_split 1" < position sent ".A 0)");
      assert (not (String.is_substring sent ~substring:":smt.case_split 3")))

(* The commands written in a branch's scope are returned, and writing them again puts
   them in the enclosing scope, which a reset then replays. *)
let test_branch_commands () =
  let query_read, query_write = Unix.pipe ~cloexec:true () in
  let response_read, response_write = Unix.pipe ~cloexec:true () in
  let session =
    of_owned_descriptors ~response_timeout:(Some 1.) ~input:response_read
      ~output:query_write ()
  in
  Stdlib.Fun.protect
    ~finally:(fun () ->
      stop session;
      best_effort (fun () -> Unix.close response_write);
      best_effort (fun () -> Unix.close query_read))
    (fun () ->
      let symbol name = Ast.QualIdent.from_ident (Ast.Ident.make Util.Loc.dummy name 0) in
      let declare name = write session (Smt.SmtLibAst.mk_declare_sort (symbol name) 0) in
      let has sent name = String.is_substring sent ~substring:("." ^ name ^ " 0)") in
      let (), commands = scoped_commands session ~f:(fun () -> declare "A") in
      assert (List.length commands = 1);
      ignore (drain ~writer:query_write query_read);
      rewrite session commands;
      assert (has (drain ~writer:query_write query_read) "A");
      renew session;
      assert (has (drain ~writer:query_write query_read) "A"))

(* A validity check asserts the negated goal in a scope of its own, which it closes after
   reading the answer. *)
let test_scoped_check () =
  let query_read, query_write = Unix.pipe ~cloexec:true () in
  let response_read, response_write = Unix.pipe ~cloexec:true () in
  let session =
    of_owned_descriptors ~response_timeout:(Some 1.) ~input:response_read
      ~output:query_write ()
  in
  Stdlib.Fun.protect
    ~finally:(fun () ->
      stop session;
      best_effort (fun () -> Unix.close response_write);
      best_effort (fun () -> Unix.close query_read))
    (fun () ->
      write_all response_write "unsat\n" 0;
      let height = stack_height session in
      assert (
        match check_valid session (Ast.Expr.mk_bool true) with
        | Valid -> true
        | Invalid | Inconclusive | Timeout -> false);
      let sent = drain ~writer:query_write query_read in
      let index substring = String.substr_index sent ~pattern:substring in
      assert (
        match (index "(push", index "(check-sat-assuming", index "(pop") with
        | Some push, Some check, Some pop -> push < check && check < pop
        | _ -> false);
      assert (stack_height session = height))

let rec ignore_stdin () =
  ignore (Unix.select [] [] [] 60.);
  ignore_stdin ()

let () =
  if
    Stdlib.Array.length Stdlib.Sys.argv > 1
    && String.equal Stdlib.Sys.argv.(1) "--ignore-stdin"
  then ignore_stdin ()
  else begin
    test_buffered_replies ();
    test_fragmented_reply ();
    test_unresponsive_solver ();
    test_partial_eof ();
    test_idempotent_stop ();
    test_forced_stop_and_reap ();
    test_original_error_survives_broken_pipe ();
    test_scope_cleanup_failure ~body_fails:true;
    test_scope_cleanup_failure ~body_fails:false;
    test_pruned_renew ();
    test_branch_commands ();
    test_scoped_check ()
  end
