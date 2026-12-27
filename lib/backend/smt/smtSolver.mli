(** [Timeout]: the solver ran out of time; [Inconclusive]: it gave up for another reason,
    such as quantifiers. *)
type validity_result = Valid | Invalid | Inconclusive | Timeout

val parse_sat_result : string -> (SmtLibAst.sat_result, string) result

module SmtSession : sig
  type session

  val write : session -> SmtLibAst.command -> unit
  (** Writes declarations, options, and assertions. Control commands are rejected. *)

  val write_comment : session -> string -> unit
  val assert_expr : ?name:string -> session -> SmtLibAst.term -> unit
  val check_sat : session -> SmtLibAst.sat_result

  val check_valid :
    ?name:string -> ?timeout:int -> session -> SmtLibAst.term -> validity_result
  (** [timeout], if supplied, is a positive per-query Z3 timeout in milliseconds. It can
      only shorten the session's usual timeout. *)

  val check_valid_with_model :
    ?name:string ->
    ?timeout:int ->
    session ->
    SmtLibAst.term ->
    model:((SmtLibAst.term list -> Sexplib.Sexp.t list option) -> 'a) ->
    validity_result * 'a option
  (** Like [check_valid], and if the check fails, what [model] makes of the solver's
      model, which it can ask for the values of terms, in their order, as often as it
      needs: a counterexample, certain only for [Invalid]. *)

  val solver_version : session -> string
  (** The solver's version, as it reports it. *)

  val is_closed : session -> bool
  (** Whether the session was stopped. A session that started Z3 itself replaces it when
      it does not respond in time, so that checking goes on; one given its descriptors is
      stopped. *)

  val with_scope : session -> f:(unit -> 'a) -> 'a
  (** Restores the solver scope on return or exception. Cleanup preserves body errors. *)

  type entry
  (** A command written in a scope. *)

  val scoped_commands :
    ?include_checks:bool ->
    ?prelude:(unit -> unit) ->
    session ->
    f:(unit -> 'a) ->
    'a * entry list
  (** Runs [prelude] and then [f] in a new scope, returning [f]'s result with the commands
      [f] wrote in the scope, outside nested ones. With [include_checks=false] it omits
      validity checks' tags and negated goals. *)

  val rewrite : ?guard:Ast.Expr.t -> session -> entry list -> unit
  (** Writes the commands again in the current scope and epoch. With [guard], assertions
      are conditional on that guard. *)

  val scope_depth : session -> int

  val cut_definitions : session -> after_depth:int -> entry list
  (** Declarations and definitions that survive a cut, from the active scopes opened after
      [after_depth]. *)

  val scope_commands : session -> after_depth:int -> entry list
  (** The commands written in the scopes opened above [after_depth], but checks. *)

  val rewrite_cut_alternatives : session -> (Ast.Expr.t * entry list) list -> unit
  (** Replays cut definitions from alternative paths. Declarations and shared definitions
      are emitted once. Other definitions are guarded by the paths that produced them. *)

  val new_epoch : session -> unit
  (** Starts an epoch and disables older epochs until scope exit or [resume_epochs]. *)

  type epoch_checkpoint

  val checkpoint_epochs : session -> epoch_checkpoint

  val resume_epochs : session -> epoch_checkpoint -> unit
  (** Enables the epochs that were active at the checkpoint and those created since. The
      checkpoint's solver scope must still be open. *)

  val keeping : session -> f:(unit -> 'a) -> 'a
  (** Writes the assertions of [f] unguarded by epochs: definitions that cuts keep. *)

  val with_owners : session -> Ast.QualIdent.t list -> f:(unit -> 'a) -> 'a
  (** Writes the commands of [f] as those that declare or axiomatize the symbols [owners].
  *)

  val set_options : session -> SmtLibAst.command list -> unit
  (** Gives the solver options, before any other command, and again at each reset. *)

  val renew :
    ?keep:(Ast.QualIdent.t -> bool) -> ?options:SmtLibAst.command list -> session -> unit
  (** Resets the solver and replays the session's scopes and commands, so that what the
      checks before left in the solver's search state does not affect the checks after. Of
      the commands written by [with_owners], only those of a symbol in [keep] are
      replayed, also when the solver is replaced later. [options] replace those the solver
      had. *)

  module ForTesting : sig
    type read_error =
      | Response_timeout
      | End_of_stream
      | Session_closed
      | Io_error of exn

    val of_owned_descriptors :
      ?pid:int ->
      ?log_out_chan:Stdio.Out_channel.t ->
      response_timeout:float option ->
      input:Unix.file_descr ->
      output:Unix.file_descr ->
      unit ->
      session
    (** Transfers ownership of the descriptors, process, and optional log. *)

    val read_response : session -> (string, read_error) result
    val stack_height : session -> int
  end
end

type session = SmtSession.session

val init : ?logging:bool -> ?cancellation:Util.Diagnostics.cancellation -> int -> session
(** Starts a solver with a query and response timeout in milliseconds; zero means
    unlimited. While waiting for an answer, it watches the [cancellation] of a server's
    run. *)

val stop : session -> unit
(** Closes and reaps the session. Repeated calls are harmless. *)
