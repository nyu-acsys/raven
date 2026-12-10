(** Configuration and command line options *)

(** Version string *)
let version = "1.7.0"

(** Version of the machine-readable interface an editor integration drives raven through:
    the JSON diagnostic schema emitted under [--lsp-mode], and the flags such a client
    relies on. Deliberately independent of [version] -- a client that can fetch and run a
    raven it was not shipped with needs to know whether it can still understand that
    binary, and most releases change nothing here. Bump it only when an existing client
    would notice the difference. 2: a client may pass [--extension auto]. 3: a client may
    pass [--lsp-annotations], and strict-mode warnings are structured diagnostics. 4: a
    client may pass [--max-errors], which otherwise has no limit under [--lsp-mode],
    [--only] and [--counterexamples]; an entry of kind ["Limit"], without a location,
    notes that the errors were cut off, one of kind ["Counterexample"] gives the values
    where the preceding error occurs, and ones of kind ["Branch"] the arms its path takes;
    [--lsp-annotations] also reports the members, modules and named assertions with their
    verification status, and the names the program uses with what they refer to; a client
    may pass [--cache-dir], and run raven as a server with [--server]. 5: a client may
    pass [--backend]. *)
let lsp_protocol_version = 5

(** Oldest Z3 raven is known to work against. A client that supplies its own z3 alongside
    a raven it downloaded needs this to tell whether the pair is viable. *)
let min_z3_version = "4.13.0"

(** The command line options *)
let cmd_options_spec = []
