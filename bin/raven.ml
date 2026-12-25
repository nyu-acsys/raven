open Base
open Raven
open Util
open Driver

(** The sites of the includes of the current run, for anchoring its diagnostics. *)
let include_map = create_includes ()

(** Whether runs keep and reuse the type-checked library, as a server's do. *)
let serving = ref false

(** How the run a server is answering sends a partial answer, if it is asked for one. *)
let server_partial : (phase:string -> string -> unit) option ref = ref None

(** How the run a server is answering learns that it is cancelled. *)
let server_cancellation : Diagnostics.cancellation option ref = ref None

(** The type-checked library of each extension and setting, kept by a server. *)
let library_snapshots = create_library_snapshots ()

(** Command line interface *)

open Cmdliner

let setup_config_cmd style_renderer level =
  (* Set up logger *)
  Fmt_tty.setup_std_outputs ?style_renderer ();
  Logs.set_level level;
  let pp_header ~pp_h ppf (l, h) =
    match l with
    | Logs.App -> (
        match h with
        | None -> ()
        | Some h -> Fmt.pf ppf "[%a] " Fmt.(styled Logs_fmt.app_style string) h)
    | Logs.Error ->
        pp_h ppf Logs_fmt.err_style (match h with None -> "Error" | Some h -> h)
    | Logs.Warning ->
        pp_h ppf Logs_fmt.warn_style (match h with None -> "Warning" | Some h -> h)
    | Logs.Info ->
        pp_h ppf Logs_fmt.info_style (match h with None -> "Info" | Some h -> h)
    | Logs.Debug ->
        pp_h ppf Logs_fmt.debug_style (match h with None -> "Debug" | Some h -> h)
  in
  let pp_h ppf style h = Fmt.pf ppf "[%a] " Fmt.(styled style string) h in
  Logs.set_reporter (Logs_fmt.reporter ~pp_header:(pp_header ~pp_h) ());
  ()

let setup_config =
  Term.(const setup_config_cmd $ Fmt_cli.style_renderer () $ Logs_cli.level ())

let input_file =
  let doc = "Input file." in
  Arg.(value & pos_all non_dir_file [] & info [] ~docv:"INPUT" ~doc)

let no_greeting =
  let doc = "Suppress greeting." in
  Arg.(value & flag & info [ "shh" ] ~doc)

let no_library =
  let doc = "Skip standard library." in
  Arg.(value & flag & info [ "nostdlib" ] ~doc)

let prog_stats =
  let doc =
    "Output only program stats: concrete instruction steps, ghost instruction steps, and \
     number of specification formulae"
  in
  Arg.(value & flag & info [ "stats" ] ~doc)

let smt_diagnostics =
  let doc = "Let Z3 produce diagostic output." in
  Arg.(value & flag & info [ "smt-info" ] ~doc)

let shared_solver =
  let doc =
    "Check all procedures in one solver state, rather than each in a reset solver."
  in
  Arg.(value & flag & info [ "shared-solver" ] ~doc)

let typecheck_only =
  let doc = "Only type-check input program but do not verify it." in
  Arg.(value & flag & info [ "typeonly" ] ~doc)

let backend =
  let doc =
    "Choose verification condition generation (vcg) or symbolic execution (symbolic). \
     Symbolic execution explores each path through a procedure separately, so its cost \
     can grow exponentially with the number of consecutive conditionals; see \
     --symbolic-joins."
  in
  Arg.(
    value
    & opt (enum [ ("vcg", `Vcg); ("symbolic", `Symbolic) ]) `Vcg
    & info [ "backend" ] ~docv:"BACKEND" ~doc)

let lsp_mode =
  let doc = "Format error messages for LSP integration." in
  Arg.(value & flag & info [ "lsp-mode" ] ~doc)

let lsp_annotations =
  let doc =
    "With --lsp-mode, print an object with the errors, included-file dependencies and \
     annotations for the editor, such as the contracts that members inherit from \
     interfaces, the verification status of each member, and what the names the program \
     uses refer to."
  in
  Arg.(value & flag & info [ "lsp-annotations" ] ~doc)

let base_dir =
  let doc =
    "Base directory for resolving include directives. Default: current working directory."
  in
  Arg.(value & opt string "" & info [ "base-dir" ] ~doc)

let smt_timeout =
  let doc = "Timeout for SMT solver in ms." in
  Arg.(value & opt int 10000 & info [ "smt-timeout" ] ~doc)

let branch_timeout =
  let doc =
    Printf.sprintf
      "Z3 timeout in ms for each branch feasibility check in the symbolic backend. Use 0 \
       to skip these checks. Default: %d."
      Backend.VerificationBackend.default_branch_timeout
  in
  Arg.(value & opt (some int) None & info [ "branch-timeout" ] ~doc)

let symbolic_joins =
  let doc =
    "Join straight-line symbolic branches with matching resource keys, and paths that \
     reach the same cut. A failing procedure that joined branches before a cut is \
     checked a second time, without those joins."
  in
  Arg.(value & flag & info [ "symbolic-joins" ] ~doc)

let max_errors =
  let doc =
    "Stop after reporting this many errors; 0 means no limit. Default: 20, but no limit \
     with --lsp-mode."
  in
  Arg.(value & opt (some int) None & info [ "max-errors" ] ~doc)

let only =
  let doc =
    "Verify only the member, module or interface of this qualified name, such as M.p, or \
     only the assertion of this name in a member, such as M.p.a for `assert a: ...` in \
     M.p, and assume the others."
  in
  Arg.(value & opt (some string) None & info [ "only" ] ~docv:"NAME" ~doc)

let counterexamples =
  let doc =
    "For a failed check, show local values and heap information. VCG also reports the \
     branches taken. Symbolic execution shows the owned heap at statement entry. When \
     the solver could not decide the check, a candidate model may contradict quantified \
     facts."
  in
  Arg.(value & flag & info [ "counterexamples" ] ~doc)

let fingerprints =
  let doc =
    "Output a fingerprint of each proof obligation: a digest of everything its check can \
     use, which changes when anything does that could change the result."
  in
  Arg.(value & flag & info [ "fingerprints" ] ~doc)

let cache_dir =
  let doc =
    "Keep the fingerprints of the verified proof obligations in this directory, and skip \
     the obligations whose fingerprints it has: those verified before, with everything \
     their checks can use unchanged."
  in
  Arg.(value & opt (some string) None & info [ "cache-dir" ] ~docv:"DIR" ~doc)

let extension_mode =
  let doc =
    "Extension mode: default, eris, crash, or auto. \"auto\" detects the right one from \
     the input program's own extension-specific syntax before the library, whose sources \
     the choice picks, is parsed; a program using no extension-specific syntax falls \
     back to \"default\"."
  in
  let supported_exts =
    ("auto", "auto") :: List.map ~f:(fun (e, _) -> (e, e)) Ext.ext_map
  in
  Arg.(value & opt (enum supported_exts) "default" & info [ "extension" ] ~doc)

let strict =
  let doc =
    "Warn about anything the verifier assumes rather than checks: recursive \
     lemmas/functions and loops in lemmas missing `decreases` clauses, `assume` and \
     `inhale` statements, explicit user use of `free`, and `atomic { ... }` blocks, \
     whose bodies are taken to be a single machine step on trust. Library sources are \
     excluded."
  in
  Arg.(value & flag & info [ "strict" ] ~doc)

let dump_library =
  let doc =
    "Write the embedded library sources (the standard library plus the active \
     extension's) into DIR, reproducing their paths, and exit. The files are \
     byte-identical to what this binary verifies against."
  in
  Arg.(value & opt (some string) None & info [ "dump-library" ] ~docv:"DIR" ~doc)

let print_library_source =
  let doc =
    "Write the embedded library source named PATH (as reported in diagnostics, e.g. \
     lib/library/resource_algebra.rav) to stdout, and exit. Lets an editor display a \
     library location that has no file on disk."
  in
  Arg.(value & opt (some string) None & info [ "print-library-source" ] ~docv:"PATH" ~doc)

let server =
  let doc =
    "Answer requests for runs on stdin, one JSON object per line with the run's working \
     directory and arguments, {\"id\", \"cwd\", \"args\"}, by one line each on stdout \
     with its exit code and output, {\"id\", \"exit\", \"stdout\", \"stderr\"}. The \
     library is checked once for all runs. Takes no other arguments."
  in
  Arg.(value & flag & info [ "server" ] ~doc)

let manifest =
  let doc =
    "Print, as one line of JSON, what this binary is and what a client can expect of it \
     -- its release version, the version of the machine-readable interface driven by \
     --lsp-mode, and the oldest Z3 it works against -- and exit. An editor integration \
     that can fetch verifier builds it was not shipped with reads this both from a \
     release and from a binary it already has, to decide whether it can drive it."
  in
  Arg.(value & flag & info [ "manifest" ] ~doc)

(** What [--manifest] emits. Also published as a release asset, so a client can check a
    release before spending a download on it; keep the two producing the same shape. *)
let manifest_json =
  `Assoc
    [
      ("version", `String Config.version);
      ("lsp_protocol", `Int Config.lsp_protocol_version);
      ("min_z3", `String Config.min_z3_version);
    ]

let greeting = "Raven version " ^ Config.version

let anchor_lsp_diagnostic err =
  (* Follow a location back through the `include` directives that pulled its file in,
     to a location in the file actually being checked. *)
  let rec anchor_loc loc =
    match Hashtbl.find include_map (Loc.file_name loc) with
    | Some loc1 -> anchor_loc loc1
    | None -> loc
  in
  (* An LSP diagnostic is reported against one document and is displayed at its range
     *in that document*, so a primary error whose own location lies in an included file
     has to be anchored at the `include` that brought it in -- otherwise the editor
     would show it at those coordinates in the wrong file. The message keeps saying what
     went wrong, and names where it really is.

     [RelatedLoc] entries are exempt: LSP's `relatedInformation` carries a URI per entry,
     so each one can point at its true file. Those are what make the offending line
     reachable, and rewriting them (as this used to, replacing both the location and the
     message with "originates in included file") is what made them useless. *)
  let anchor ((kind, loc, msg) as err) =
    match kind with
    | Error.RelatedLoc -> err
    | _ ->
        let loc' = anchor_loc loc in
        if Loc.(loc' = loc) then err
        else
          ( kind,
            loc',
            Printf.sprintf
              !"%{String} (in included file %{String}, line %{Int})"
              msg (Loc.display_file_name loc) (Loc.start_line loc) )
  in
  anchor err

(** The warnings of [diagnostics] and [errs], as an editor gets them. *)
let lsp_errors ~diagnostics errs =
  List.map (Diagnostics.warnings diagnostics @ errs) ~f:anchor_lsp_diagnostic

(** With `--lsp-annotations`, include editor annotations and dependency filenames. *)
let lsp_output ?pending config ~diagnostics errs =
  let errs = lsp_errors ~diagnostics errs in
  if config.lsp_annotations then
    let references, symbols = Diagnostics.references_to_json diagnostics in
    Yojson.Safe.to_string
      (`Assoc
         [
           ("errors", `List (List.map errs ~f:Error.to_lsp_json));
           ("annotations", Diagnostics.annotations_to_json diagnostics);
           ("members", Diagnostics.members_to_json ?pending diagnostics);
           ("references", references);
           ("symbols", symbols);
           ( "dependencies",
             `List
               (Hashtbl.keys include_map
               |> List.sort ~compare:String.compare
               |> List.map ~f:(fun file -> `String file)) );
         ])
  else Error.errors_to_lsp_string errs

let print_lsp_output config ~diagnostics errs =
  Stdlib.print_endline (lsp_output config ~diagnostics errs)

(** Reports [errs], and returns the exit code of the run. *)
let print_errors config ~diagnostics errs =
  if config.lsp_mode then begin
    print_lsp_output config ~diagnostics errs;
    0
  end
  else begin
    List.iter errs ~f:(fun e -> Logs.err (fun m -> m !"%{Error}" e));
    Logs.debug (fun m ->
        m "\n---------\n%s" @@ Backtrace.to_string (Backtrace.Exn.most_recent ()));
    1
  end

(** Serves the embedded library sources to whoever needs the text of a location that has
    no file on disk: `--dump-library` writes them all out, `--print-library-source` emits
    one. Both run after the extension is resolved, so the active extension's own library
    is included, and both use exactly the bytes this binary verifies against. *)
let serve_library_sources ~lib_sources ~dump_library ~print_library_source =
  let sources = Library.sources @ lib_sources in
  let dumped =
    Option.map dump_library ~f:(fun dir ->
        List.iter sources ~f:(fun (name, content) ->
            (* [Loc.join_path], not [Filename.concat]: keeps the reproduced tree
               '/'-separated on every platform, matching the paths the sources are named
               and reported by. *)
            let target = Loc.join_path dir name in
            let rec mkdirs d =
              if not (Stdlib.Sys.file_exists d) then begin
                mkdirs (Stdlib.Filename.dirname d);
                Unix.mkdir d 0o755
              end
            in
            mkdirs (Stdlib.Filename.dirname target);
            Stdio.Out_channel.write_all target ~data:content;
            Logs.app (fun m -> m "%s" target)))
  in
  let printed =
    Option.map print_library_source ~f:(fun name ->
        match List.Assoc.find sources ~equal:String.equal name with
        | Some content ->
            (* Binary mode: on Windows the default text mode would rewrite every '\n' on
               the way out, so an editor displaying this would not be displaying the
               bytes this binary actually verified -- the one property the flag exists to
               guarantee. `.gitattributes` pins these files to LF for the same reason. *)
            Stdlib.set_binary_mode_out Stdlib.stdout true;
            Stdlib.print_string content
        | None ->
            Logs.err (fun m ->
                m "No library source named '%s'. Known sources: %s" name
                  (String.concat ~sep:", " (List.map sources ~f:fst))))
  in
  Option.is_some dumped || Option.is_some printed

let main () input_files no_greeting no_library typecheck_only lsp_mode lsp_annotations
    base_dir prog_stats smt_timeout branch_timeout symbolic_joins smt_diagnostics
    shared_solver max_errors only counterexamples fingerprints cache_dir
    extension_mode_arg strict dump_library print_library_source manifest server backend =
  (* A server is started by [--server] alone, before the arguments are parsed. *)
  if server then `Error (true, "--server takes no other arguments")
  else if Option.exists branch_timeout ~f:(fun t -> t < 0) then
    `Error (true, "--branch-timeout must be nonnegative")
  else if Poly.equal backend `Vcg && (Option.is_some branch_timeout || symbolic_joins)
  then `Error (true, "--branch-timeout and --symbolic-joins need --backend=symbolic")
  else if manifest then begin
    (* Payload rather than logging, so it survives -q and needs no --shh: whoever asks
       is a program parsing this one line. *)
    Stdlib.print_endline (Yojson.Safe.to_string manifest_json);
    `Ok 0
  end
  else begin
    if not no_greeting then Logs.app (fun m -> m "%s" greeting) else ();
    let config =
      {
        no_library;
        typecheck_only;
        lsp_mode;
        lsp_annotations;
        prog_stats;
        base_dir;
        smt_timeout;
        backend =
          (match backend with
          | `Vcg -> Backend.VerificationBackend.Vcg
          | `Symbolic ->
              Backend.VerificationBackend.Symbolic
                {
                  branch_timeout =
                    Option.value branch_timeout
                      ~default:Backend.VerificationBackend.default_branch_timeout;
                  joins = symbolic_joins;
                });
        smt_diagnostics;
        shared_solver;
        max_errors;
        log_level = Logs.level ();
        strict;
        only;
        counterexamples;
        fingerprints;
        cache_dir;
      }
    in
    (* [EXT] "auto" is resolved from the input program's own syntax once it's parsed --
     see [parse_and_check_all] -- since the choice also picks which extension's library
     sources get parsed, and the program is parsed before the library.
     [--dump-library]/[--print-library-source] below have no program to detect from, so
     "auto" there just falls back to the plain "default" chain, same as a program using
     no extension-specific syntax would. *)
    let explicit_extension_mode =
      if String.(extension_mode_arg = "auto") then None
      else Some (List.Assoc.find_exn ~equal:String.( = ) Ext.ext_map extension_mode_arg)
    in
    let (module LibraryExt) =
      Ext.module_map (Option.value explicit_extension_mode ~default:Ext.ProphecyExt)
    in
    if
      serve_library_sources
        ~lib_sources:(List.map LibraryExt.lib_sources ~f:snd)
        ~dump_library ~print_library_source
    then `Ok 0
    else
      let extension_mode : [ `Explicit of Ext.supported_extensions | `Auto ] =
        match explicit_extension_mode with Some ext -> `Explicit ext | None -> `Auto
      in
      let diagnostics =
        Diagnostics.create ?max_errors:(max_errors_of config)
          ~collect_warnings:config.lsp_mode
          ~reference_files:
            (if config.lsp_mode && config.lsp_annotations then input_files else [])
          ?cancellation:!server_cancellation ()
      in
      try
        (* A server can answer what type checking found before verification is done, and
           which members are still to be checked. *)
        let on_typed =
          Option.map !server_partial ~f:(fun send () ->
              if config.lsp_mode then
                send ~phase:"typed" (lsp_output config ~diagnostics []))
        in
        let on_scheduled =
          Option.map !server_partial ~f:(fun send pending ->
              if config.lsp_mode then
                send ~phase:"scheduled" (lsp_output ~pending config ~diagnostics []))
        in
        (* And the members' statuses as each check is done. *)
        let on_progress =
          Option.map !server_partial ~f:(fun send pending ->
              if config.lsp_mode && config.lsp_annotations then
                send ~phase:"progress"
                  (Yojson.Safe.to_string
                     (`Assoc
                        [
                          ( "errors",
                            `List
                              (List.map
                                 (lsp_errors ~diagnostics
                                    (Diagnostics.report_errors diagnostics))
                                 ~f:Error.to_lsp_json) );
                          ("members", Diagnostics.members_to_json ~pending diagnostics);
                        ])))
        in
        parse_and_check_all ?on_typed ?on_scheduled ?on_progress
          ?library_snapshots:(Option.some_if !serving library_snapshots)
          ?cancellation:!server_cancellation ~includes:include_map ~extension_mode
          ~diagnostics config input_files;
        Logs.app (fun m -> m "Verification successful.");
        if
          config.lsp_mode
          && (config.lsp_annotations
             || not (List.is_empty (Diagnostics.warnings diagnostics)))
        then print_lsp_output config ~diagnostics [];
        `Ok 0
      with
      | Finished code -> `Ok code
      | Diagnostics.Cancelled -> `Ok 130
      | Unix.Unix_error (err, _, prog) ->
          let msg =
            Printf.sprintf
              "Could not start '%s' (%s). Raven requires Z3 (>= %s) to be installed and \
               on your PATH."
              prog (Unix.error_message err) Config.min_z3_version
          in
          `Ok (print_errors config ~diagnostics [ (Generic, Loc.dummy, msg) ])
      | (Sys_error _ | Failure _ | Invalid_argument _ | Assert_failure _) as exn ->
          let msg = String.map ~f:(function '"' -> '\'' | c -> c) (Exn.to_string exn) in
          let pos =
            match input_files with
            | file :: _ ->
                Loc.make
                  Lexing.{ pos_fname = file; pos_bol = 0; pos_cnum = 0; pos_lnum = 1 }
                  Lexing.{ pos_fname = file; pos_bol = 0; pos_cnum = 0; pos_lnum = 1 }
            | _ -> Loc.dummy
          in
          `Ok (print_errors config ~diagnostics [ (Internal, pos, msg) ])
      | Error.Msg es -> `Ok (print_errors config ~diagnostics es)
  end

let main_cmd =
  let info = Cmd.info "raven" ~version:Config.version in
  Cmd.v info
    Term.(
      ret
        (const main $ setup_config $ input_file $ no_greeting $ no_library
       $ typecheck_only $ lsp_mode $ lsp_annotations $ base_dir $ prog_stats $ smt_timeout
       $ branch_timeout $ symbolic_joins $ smt_diagnostics $ shared_solver $ max_errors
       $ only $ counterexamples $ fingerprints $ cache_dir $ extension_mode $ strict
       $ dump_library $ print_library_source $ manifest $ server $ backend))

(** Writes all of [text] to [fd]. *)
let write_all fd text =
  let rec write pos =
    if pos < String.length text then
      write (pos + Unix.write_substring fd text pos (String.length text - pos))
  in
  write 0

(** Runs [f] with stdout and stderr going to temporary files, and returns its result with
    what it output there. [f] gets the descriptor of stdout itself. *)
let capture_output (f : Unix.file_descr -> int) : int * string * string =
  let flush () =
    Stdlib.Format.pp_print_flush Stdlib.Format.std_formatter ();
    Stdlib.Format.pp_print_flush Stdlib.Format.err_formatter ();
    Stdlib.flush_all ()
  in
  flush ();
  let redirect fd =
    let file = Stdlib.Filename.temp_file "raven" ".out" in
    let saved = Unix.dup fd in
    let target = Unix.openfile file [ O_WRONLY; O_TRUNC ] 0o600 in
    Unix.dup2 target fd;
    Unix.close target;
    (file, saved)
  in
  let out_file, saved_out = redirect Unix.stdout in
  let err_file, saved_err = redirect Unix.stderr in
  let restore () =
    flush ();
    Unix.dup2 saved_out Unix.stdout;
    Unix.dup2 saved_err Unix.stderr;
    Unix.close saved_out;
    Unix.close saved_err
  in
  let code = Stdlib.Fun.protect ~finally:restore (fun () -> f saved_out) in
  let read file =
    let text = Stdio.In_channel.read_all file in
    Stdlib.Sys.remove file;
    text
  in
  (code, read out_file, read err_file)

(** What a server read from stdin and has not handled yet, and whether stdin is closed. *)
let server_input = ref ""

let server_input_closed = ref false

(** Reads what arrived on stdin, waiting for it at most [timeout] seconds, or without
    limit if it is negative. *)
let read_server_input ~timeout =
  let bytes = Bytes.create 65536 in
  let ready =
    Result.try_with (fun () -> Unix.select [ Unix.stdin ] [] [] timeout)
    |> Result.map ~f:(fun (ready, _, _) -> not (List.is_empty ready))
  in
  match ready with
  | Ok true ->
      begin match
        Result.try_with (fun () -> Unix.read Unix.stdin bytes 0 (Bytes.length bytes))
      with
      | Ok 0 | Error _ -> server_input_closed := true
      | Ok n -> server_input := !server_input ^ Bytes.To_string.sub bytes ~pos:0 ~len:n
      end
  | Ok false | Error _ -> ()

(** The next line on stdin, if it is not closed before. *)
let rec next_server_line () =
  match String.lsplit2 !server_input ~on:'\n' with
  | Some (line, rest) ->
      server_input := rest;
      Some line
  | None when !server_input_closed -> None
  | None ->
      read_server_input ~timeout:(-1.);
      next_server_line ()

(** The request a line cancels, [{"cancel": id}], if it is one. *)
let cancellation line =
  match Result.try_with (fun () -> Yojson.Safe.from_string line) with
  | Ok (`Assoc [ ("cancel", id) ]) -> Some id
  | _ -> None

(** Whether the request [id] is cancelled by a line on stdin. Cancellations of other
    requests, which are done, are dropped. *)
let cancelled id () =
  read_server_input ~timeout:0.;
  let lines = String.split !server_input ~on:'\n' in
  let complete, partial = (List.drop_last_exn lines, List.last_exn lines) in
  let cancellations, others =
    List.partition_map complete ~f:(fun line ->
        match cancellation line with Some id -> First id | None -> Second line)
  in
  server_input := String.concat ~sep:"\n" (others @ [ partial ]);
  List.exists cancellations ~f:(Yojson.Safe.equal id)

(** Answers requests on stdin, one JSON object per line, [{"id", "cwd", "args"}]: the
    working directory and command-line arguments of a run. Each answer is one line on
    stdout, [{"id", "exit", "stdout", "stderr"}]: the run's exit code and output. A
    request with ["partial": true] is first answered by [{"id", "partial", "phase"}]: in
    phase ["typed"] once the program is type-checked without errors, with what a run with
    `--typeonly` would output, and in phase ["scheduled"] once it is known which members
    are still to be checked, with the output at that point, where they are ["pending"],
    and in phase ["progress"] after each check, with the errors and the members' statuses
    then. A run is cancelled by [{"cancel": id}], and then answered by
    [{"id", "cancelled": true}]. The library is type-checked once for all runs. *)
let serve () =
  serving := true;
  let answer fields =
    Stdio.Out_channel.output_string Stdio.stdout
      (Yojson.Safe.to_string (`Assoc fields) ^ "\n");
    Stdio.Out_channel.flush Stdio.stdout
  in
  let rec loop () =
    match next_server_line () with
    | None -> ()
    | Some line when Option.is_some (cancellation line) -> loop ()
    | Some line ->
        let request =
          Result.try_with (fun () ->
              let json = Yojson.Safe.from_string line in
              let open Yojson.Safe.Util in
              ( member "id" json,
                member "cwd" json |> to_string,
                member "args" json |> to_list |> List.map ~f:to_string,
                member "partial" json |> to_bool_option |> Option.value ~default:false ))
        in
        begin match request with
        | Error _ ->
            answer [ ("id", `Null); ("error", `String ("Not a request: " ^ line)) ]
        | Ok (id, cwd, _, _)
          when not (Stdlib.Sys.file_exists cwd && Stdlib.Sys.is_directory cwd) ->
            answer [ ("id", id); ("error", `String ("No such directory: " ^ cwd)) ]
        | Ok (id, cwd, args, partial) ->
            Unix.chdir cwd;
            let poll = cancelled id in
            let was_cancelled = ref false in
            server_cancellation :=
              Some
                {
                  input = Unix.stdin;
                  poll =
                    (fun () ->
                      was_cancelled := !was_cancelled || poll ();
                      !was_cancelled);
                };
            let code, out, err =
              capture_output (fun stdout ->
                  if partial then
                    server_partial :=
                      Some
                        (fun ~phase text ->
                          let line =
                            Yojson.Safe.to_string
                              (`Assoc
                                 [
                                   ("id", id);
                                   ("partial", `String text);
                                   ("phase", `String phase);
                                 ])
                            ^ "\n"
                          in
                          write_all stdout line);
                  Cmd.eval' ~argv:(Array.of_list ("raven" :: args)) main_cmd)
            in
            server_partial := None;
            server_cancellation := None;
            if !was_cancelled then answer [ ("id", id); ("cancelled", `Bool true) ]
            else
              answer
                [
                  ("id", id);
                  ("exit", `Int code);
                  ("stdout", `String out);
                  ("stderr", `String err);
                ]
        end;
        loop ()
  in
  loop ()

let () =
  match Stdlib.Sys.argv with
  | [| _; "--server" |] -> serve ()
  | _ -> Stdlib.exit (Cmd.eval' main_cmd)
