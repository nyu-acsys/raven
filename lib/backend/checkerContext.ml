open Base
open Ast
open Util
open Smt
module Session = SmtSolver.SmtSession

type focus = { extents : Loc.t list; assertion : string option }
(** What `--only` selects: the procedures declared within the [extents], and in them only
    the [assertion] of that name, if any. *)

type fingerprinting = {
  run_key : string;  (** What the run fixes: the build of Raven, and the solver. *)
  symbol_text : Module.symbol -> string;
  report : bool;  (** Whether the fingerprints are output. *)
}
(** How the proof obligations' fingerprints are computed (see [Fingerprints]). *)

type context = {
  session : SmtSolver.session;
  literal_rules : LiteralUnfolding.registry;
  limited_functions : qual_ident qual_ident_map;
  literals : LiteralUnfolding.t option;
  opaque_definitions : expr list qual_ident_map;
  revealed : qual_ident list;
  solver_options : bitvectors:bool -> SmtLibAst.command list;
      (** For checks that involve bit vectors or not. *)
  bitvectors : QualIdentSet.t;  (** The obligations that involve bit vectors. *)
  renew_solver : bool;
      (** Whether each procedure is checked in a reset solver, unaffected by the checks
          before. *)
  path_conditions : expr list;
  auto_dependencies : Dependencies.Graph.t;
  diagnostics : Diagnostics.t;  (** The run's, for the verification errors. *)
  focus : focus option;
  select_member : (Diagnostics.MemberStatus.procedure -> bool) option;
  counterexamples : bool;  (** Whether failed checks report a counterexample. *)
  fingerprinting : fingerprinting option;
  cache : VerificationCache.t option;
  fingerprints : string qual_ident_map;  (** Those of the obligations, when computed. *)
  coverage : QualIdentSet.t qual_ident_map;
      (** The symbols the check of each obligation can use (see [Fingerprints.coverage]).
      *)
  used_fingerprints : string list;
      (** The fingerprints of the obligations found in the cache or verified. *)
  failed : bool;  (** Whether a check of the procedure being checked failed. *)
  on_scheduled : (Diagnostics.MemberStatus.procedure list -> unit) option;
      (** Gets the procedures and named assertions still to be checked, once it is known
          which are. *)
  on_progress : (Diagnostics.MemberStatus.procedure list -> unit) option;
      (** Gets those still to be checked after each check of a procedure. *)
  pending : Diagnostics.MemberStatus.procedure list;
      (** The procedures and named assertions still to be checked, if they are reported.
      *)
  heap_fields : (string, string) Hashtbl.t;
      (** The field each field's heap variable is named after, by the heap's name. *)
  sequence_functions : type_expr -> (qual_ident * qual_ident) option;
      (** The [length] and [index] functions of a type that has them, like a sequence. *)
  branches : Counterexample.branch list;
      (** The conditionals entered in the procedure being checked, latest first. *)
  arms : (int * bool) list;
      (** The arms of the conditionals the current statement is in, innermost first. *)
  next_branch : int;
}

type 'a t = context -> context * 'a

let create ?focus ?select_member ?(counterexamples = false) ?(renew_solver = true)
    ?fingerprinting ?cache ?on_scheduled ?on_progress ~solver_options ~diagnostics session
    =
  {
    session;
    literal_rules = LiteralUnfolding.empty;
    limited_functions = Map.empty (module QualIdent);
    literals = None;
    opaque_definitions = Map.empty (module QualIdent);
    revealed = [];
    solver_options;
    bitvectors = Set.empty (module QualIdent);
    renew_solver;
    path_conditions = [];
    auto_dependencies = Dependencies.Graph.empty;
    diagnostics;
    focus;
    select_member;
    counterexamples;
    fingerprinting;
    cache;
    fingerprints = Map.empty (module QualIdent);
    coverage = Map.empty (module QualIdent);
    used_fingerprints = [];
    failed = false;
    on_scheduled;
    on_progress;
    pending = [];
    heap_fields = Hashtbl.create (module String);
    sequence_functions = (fun _ -> None);
    branches = [];
    arms = [];
    next_branch = 0;
  }

(** Resets the solver for checking the obligation [qual_name], if each is checked in a
    reset solver, with only the symbols the check can use. *)
let renew_solver qual_name : unit t =
 fun context ->
  if context.renew_solver then begin
    let keep =
      Option.map (Map.find context.coverage qual_name) ~f:(fun covered q ->
          QualIdent.equal q qual_name || Set.mem covered q)
    in
    Session.renew ?keep
      ~options:(context.solver_options ~bitvectors:(Set.mem context.bitvectors qual_name))
      context.session
  end;
  (context, ())

(** Writes the commands of [m] as those of the symbols [owners]. *)
let with_owners owners (m : 'a t) : 'a t =
 fun context -> Session.with_owners context.session owners ~f:(fun () -> m context)

(** Records entering the conditional at [loc] with the test [test], and returns its id. *)
let enter_branch ~(loc : Loc.t) (test : expr) : int t =
 fun context ->
  let id = context.next_branch in
  let branch = { Counterexample.id; stmt_loc = loc; test; arm = List.hd context.arms } in
  ({ context with branches = branch :: context.branches; next_branch = id + 1 }, id)

(** Runs [m] in the arm of the conditional [id], the [then] arm if [arm]. *)
let in_arm id arm (m : 'a t) : 'a t =
 fun context ->
  let context', a = m { context with arms = (id, arm) :: context.arms } in
  ({ context' with arms = context.arms }, a)

(** Whether [proc] is checked. *)
let in_focus (proc : Diagnostics.MemberStatus.procedure) : bool t =
 fun context ->
  ( context,
    Option.for_all context.select_member ~f:(fun select -> select proc)
    && Option.for_all context.focus ~f:(fun focus ->
        List.exists focus.extents ~f:(fun extent ->
            Diagnostics.MemberStatus.contains extent proc.proc_loc)) )

(** Whether the assertion named [name], if it is named, is checked; [None] if every
    assertion is. *)
let focused_assertion : string option t =
 fun context -> (context, Option.bind context.focus ~f:(fun focus -> focus.assertion))

(* Ends checking once the errors exceed the limit or the solver is gone. *)
let stop_if_aborted context =
  if context.diagnostics.aborted || Session.is_closed context.session then
    Error.fail_with (Diagnostics.report_errors context.diagnostics)
  else (context, ())

(** Records the verification error [diag]. Aborts when it is one more than the limit, or
    when the solver was stopped, since nothing more can be checked. *)
let record_error (diag : Error.t list) : unit t =
 fun context ->
  Diagnostics.record_error context.diagnostics diag;
  stop_if_aborted context

(** Records what a run with the [tentative] copy of the diagnostics found, as
    [record_error] would have. *)
let commit_tentative tentative : unit t =
 fun context ->
  Diagnostics.commit context.diagnostics ~tentative;
  stop_if_aborted context

(** Records the [outcome] of checking the procedure [proc]. *)
let record_result (proc : Diagnostics.MemberStatus.procedure)
    (outcome : Diagnostics.MemberStatus.outcome) : unit t =
 fun context ->
  Diagnostics.record_result context.diagnostics proc outcome;
  let failed =
    match outcome with
    | Failed | Timeout -> true
    | Cached | Verified | Pending -> context.failed
  in
  ({ context with failed }, ())

(** The fingerprint of the obligation [qual_name], if fingerprints are computed, and
    whether the cache has it. *)
let fingerprint qual_name : (string * bool) option t =
 fun context ->
  ( context,
    Option.map (Map.find context.fingerprints qual_name) ~f:(fun fingerprint ->
        ( fingerprint,
          Option.exists context.cache ~f:(fun cache ->
              VerificationCache.mem cache fingerprint) )) )

(** Notes that the procedure [proc] and the named assertions [assertions] in it are
    checked, and reports what is still to be checked. *)
let checked (proc : Diagnostics.MemberStatus.procedure)
    (assertions : Diagnostics.MemberStatus.procedure list) : unit t =
 fun context ->
  match context.on_progress with
  | None -> (context, ())
  | Some on_progress ->
      let done_ (p : Diagnostics.MemberStatus.procedure) =
        List.exists (proc :: assertions)
          ~f:(fun (q : Diagnostics.MemberStatus.procedure) ->
            String.equal p.proc_name q.proc_name && Loc.equal p.proc_loc q.proc_loc)
      in
      let pending = List.filter context.pending ~f:(Fn.non done_) in
      on_progress pending;
      ({ context with pending }, ())

(** Notes that the obligation of [fingerprint] was found in the cache or verified. *)
let use_fingerprint fingerprint : unit t =
 fun context ->
  ({ context with used_fingerprints = fingerprint :: context.used_fingerprints }, ())

let write cmd : unit t =
  let open State.Syntax in
  match cmd with
  | SmtLibAst.Assert _ ->
      Error.internal_error Loc.dummy
        "Cannot write assert command directly; use assume_expr instead"
  | _ ->
      let+ context = get_state in
      Session.write context.session cmd

let write_comment comment : unit t =
  let open State.Syntax in
  let+ context = get_state in
  Session.write_comment context.session comment

let with_scope (computation : 'a t) : 'a t =
 fun context -> Session.with_scope context.session ~f:(fun () -> computation context)

(** The marker declarations and the rules using them share the procedure's scope. *)
let with_procedure name (computation : 'a t) : 'a t =
  let open State.Syntax in
  let* () = renew_solver name in
  with_scope (fun context ->
      let literals =
        Option.bind
          (Map.find context.coverage name)
          ~f:
            (LiteralUnfolding.start
               ~opaque:(Map.mem context.opaque_definitions)
               context.session context.literal_rules)
      in
      let context', result =
        computation
          {
            context with
            literals;
            revealed = [];
            branches = [];
            arms = [];
            failed = false;
          }
      in
      ({ context' with revealed = context.revealed; literals = context.literals }, result))

(** Starts a new epoch: the assertions made so far are retired until the current scope is
    closed. A procedure with cuts starts its first epoch on entry. *)
let new_epoch : unit t =
 fun context ->
  Session.new_epoch context.session;
  (context, ())

let checkpoint_epochs : Session.epoch_checkpoint t =
 fun context -> (context, Session.checkpoint_epochs context.session)

let resume_epochs checkpoint : unit t =
 fun context ->
  Session.resume_epochs context.session checkpoint;
  (context, ())

(** Writes the [commands] again, in the current scope. *)
let rewrite ?guard commands : unit t =
 fun context ->
  Session.rewrite ?guard context.session commands;
  (context, ())

let scope_depth : int t = fun context -> (context, Session.scope_depth context.session)

let cut_definitions ~after_depth : Session.entry list t =
 fun context -> (context, Session.cut_definitions context.session ~after_depth)

let scope_commands ~after_depth : Session.entry list t =
 fun context -> (context, Session.scope_commands context.session ~after_depth)

let rewrite_cut_alternatives alternatives : unit t =
 fun context ->
  Session.rewrite_cut_alternatives context.session alternatives;
  (context, ())

let push_path_condn term =
  let open State.Syntax in
  map_state ~f:(fun context ->
      { context with path_conditions = term :: context.path_conditions })

let pop_path_condn =
  let open State.Syntax in
  map_state ~f:(fun context ->
      { context with path_conditions = List.tl_exn context.path_conditions })

let under_path_conditions context expr =
  match context.path_conditions with
  | [] -> expr
  | conditions -> Expr.mk_impl (Expr.mk_and conditions) expr

let seed_literals context expr =
  Option.iter context.literals ~f:(fun active ->
      LiteralUnfolding.seed
        ~visible:(fun name ->
          (not (Map.mem context.opaque_definitions name))
          || List.mem context.revealed name ~equal:QualIdent.equal)
        context.session active expr)

(* Only change arguments independent of the quantified variables. A rule
   like f(n) = f(n - 1) would restart unfolding on the limited symbol. *)
let is_frame variables trigger body =
  let open Expr in
  let fixed arg =
    let vars = local_vars arg in
    List.for_all variables ~f:(fun v -> not (Set.mem vars v.Type.var_name))
  in
  let same_index x y = alpha_equal x y || (fixed x && fixed y) in
  let rec check = function
    | App (Impl, [ _; conclusion ], _) -> check conclusion
    | App (Eq, [ (App (Var f, xs, _) as lhs); (App (Var g, ys, _) as rhs) ], _) ->
        QualIdent.equal f g
        && (alpha_equal trigger lhs || alpha_equal trigger rhs)
        && List.for_all2_exn xs ys ~f:same_index
    | _ -> false
  in
  check body

(* A pointwise fact can constrain a restricted result without introducing another
   recursive application. Only copy such facts from established auto lemmas. *)
let is_pointwise limited trigger body =
  let open Expr in
  map
    ~stop:(fun () e -> Option.some_if (alpha_equal trigger e) true)
    ~enter:(fun () _ variables -> ((), variables))
    ~app:(fun () op args _ ->
      (match op with Var f -> not (Map.mem limited f) | _ -> true)
      && List.for_all args ~f:Fn.id)
    ~binder:(fun () _ _ triggers body _ ->
      body && List.for_all triggers ~f:(List.for_all ~f:Fn.id))
    () body

(* Keep the original axiom for full applications, and constrain restricted calls
   using the same fact when this does not restart recursive unfolding. *)
let rec add_limited_facts ~copy_pointwise limited expr =
  let open Expr in
  match expr with
  | Binder (Forall, variables, [ [ (App (Var f, _, _) as trigger) ] ], body, _) ->
      begin match Map.find limited f with
      | Some id
        when is_frame variables trigger body
             || (copy_pointwise && is_pointwise limited trigger body) ->
          let copy = subst_idents (Map.singleton (module QualIdent) f id) expr in
          mk_and [ expr; copy ]
      | _ -> expr
      end
  | App (And, args, attr) ->
      App (And, List.map args ~f:(add_limited_facts ~copy_pointwise limited), attr)
  | App (Impl, [ guard; body ], attr) ->
      App (Impl, [ guard; add_limited_facts ~copy_pointwise limited body ], attr)
  | _ -> expr

let assume_expr ?name ?(totalize_injectivity = false) ?(copy_pointwise = false) expr :
    unit t =
  let open State.Syntax in
  let+ context = get_state in
  let expr =
    if totalize_injectivity then
      ArrayInjectivity.rewrite ~declare:(Session.write context.session) expr
    else expr
  in
  let expr =
    if Map.is_empty context.limited_functions then expr
    else add_limited_facts ~copy_pointwise context.limited_functions expr
  in
  let expr = under_path_conditions context expr |> Expr.drop_trivially_true in
  seed_literals context expr;
  Session.assert_expr ?name context.session expr

(** Runs [computation] in a scope of its own, and returns its result with the commands it
    wrote there. The scope assumes [guard], which is not among the commands. *)
let in_scope_of_branch ?include_checks ?guard (computation : 'a t) :
    ('a * Session.entry list) t =
 fun context ->
  let prelude () =
    Option.iter guard ~f:(fun guard ->
        let (_ : context * unit) = assume_expr guard context in
        ())
  in
  let (context, result), commands =
    Session.scoped_commands ?include_checks ~prelude context.session ~f:(fun () ->
        computation context)
  in
  (context, (result, commands))

(** Assumes the definition of a variable's value, which cuts keep. *)
let assume_definition expr : unit t =
  let open State.Syntax in
  let+ context = get_state in
  let expr = under_path_conditions context expr |> Expr.drop_trivially_true in
  Session.keeping context.session ~f:(fun () ->
      seed_literals context expr;
      Session.assert_expr context.session expr)

let reveal names : unit t =
 fun context ->
  let revealed = List.filter names ~f:(Map.mem context.opaque_definitions) in
  ({ context with revealed }, ())

(* Only the query uses these definitions. Proved facts can outlive the block,
   and branch replay never exports the definitions themselves. *)
let with_revealed context check =
  match context.revealed with
  | [] -> check ()
  | names ->
      Session.with_scope context.session ~f:(fun () ->
          let assume e = Session.assert_expr context.session e in
          List.iter names ~f:(fun name ->
              List.iter (Map.find_multi context.opaque_definitions name) ~f:assume;
              Option.iter context.literals ~f:(fun active ->
                  LiteralUnfolding.reveal context.session active name));
          check ())

let check_valid ?name ?timeout expr : SmtSolver.validity_result t =
  let open State.Syntax in
  let+ context = get_state in
  Logs.debug (fun m -> m "Checking validity of %a" Expr.pr_verbose expr);
  let expr = under_path_conditions context expr in
  seed_literals context expr;
  with_revealed context (fun () ->
      Session.check_valid ?name ?timeout context.session expr)

(** The errors of a failed check of [spec]: those it carries, or a generic one, so that no
    failure goes unreported. *)
let assertion_failure ~result spec callable loc =
  let diagnostics =
    match Stmt.spec_error_msg spec callable loc with
    | [] -> [ (Error.Verification Error.Assertion, loc, "This assertion may not hold") ]
    | diagnostics -> diagnostics
  in
  match (result, diagnostics) with
  | SmtSolver.Timeout, (kind, loc, msg) :: rest ->
      (kind, loc, msg ^ ". The solver timed out (see --smt-timeout)") :: rest
  | _ -> diagnostics

(** What a counterexample of a check made where the variables are at [state] asks for, if
    counterexamples are reported. *)
let counterexample_query (state : var_decl list) : Counterexample.query option t =
 fun context ->
  ( context,
    if context.counterexamples && not (List.is_empty state) then
      Some
        (Counterexample.query
           ~heap_field:(Hashtbl.find context.heap_fields)
           ~sequence_functions:context.sequence_functions ~branches:context.branches
           ~arms:context.arms state)
    else None )

(** Records from the symbol table [tbl] which types have the [length] and [index]
    functions of a sequence: those of the module of a type [M.T], if [M] declares both. *)
let set_sequence_functions (tbl : SymbolTbl.t) : unit t =
 fun context ->
  let sequence_functions (typ : type_expr) =
    match typ with
    | App (Var typ_name, [], _) when not (List.is_empty (QualIdent.path typ_name)) ->
        let member name =
          QualIdent.append (QualIdent.pop typ_name) (Ident.make Loc.dummy name 0)
        in
        let length = member "length" and index = member "index" in
        (* A member of a functor's instance is found through the instance. *)
        let is_func qual_ident =
          match SymbolTbl.resolve_and_find ~read_only:true qual_ident tbl with
          | Some (_, _, Module.CallDef { call_def = FuncDef _; _ }, _) -> true
          | _ -> false
        in
        Option.some_if (is_func length && is_func index) (length, index)
    | _ -> None
  in
  ({ context with sequence_functions }, ())

(** Records the fields of the program, from the symbol table [tbl], by the names of their
    heap variables. *)
let set_heap_fields (tbl : SymbolTbl.t) : unit t =
 fun context ->
  Map.iteri tbl.tbl_symbols ~f:(fun ~key ~data ->
      match data with
      | Module.FieldDef field when Option.is_none field.field_alias ->
          Hashtbl.set context.heap_fields
            ~key:(ProgUtils.serialize (QualIdent.to_string key) ^ "$Heap")
            ~data:(Ident.name field.field_name)
      | _ -> ());
  (context, ())

(** Like [check_valid], and what [model] makes of the model if the check fails (see
    [SmtSolver.SmtSession.check_valid_with_model]). *)
let check_valid_with_model ?name ~model expr : (SmtSolver.validity_result * 'a option) t =
  let open State.Syntax in
  let+ context = get_state in
  let expr = under_path_conditions context expr in
  seed_literals context expr;
  with_revealed context (fun () ->
      Session.check_valid_with_model ?name context.session expr ~model)
