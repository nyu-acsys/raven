(** Supplies the implicit ghost arguments of calls from the predicate instances held where
    the call is made, when witness computation could not find them in the state: a
    predicate's ordinary argument is no term of the heap.

    A call that omits an implicit parameter [v] of its callee gets, for [v], the argument
    of the one held instance that agrees with an atom [p(..., v, ...)] of the callee's
    precondition on its other arguments. This is the call with that argument written
    explicitly: the precondition is checked for it as for any other argument. Instances
    held only under a conditional or implication count when no other instance fits.
    Instances are held from the procedure's preconditions, inhales, folds and the
    postconditions of calls, until an exhale, unfold or call precondition consumes them or
    an assignment changes a variable they mention; they are tracked through blocks and
    branches, but not into or out of loops and extension statements, like the instances
    that unfolds open (see [Lowering.track_unfolds]). *)

open Base
open Ast

type held = {
  pred : string;  (** The resolved predicate. *)
  args : Expr.t list;
  spellings : string list;  (** The arguments, as compared. *)
  mentions : (Ident.t, Ident.comparator_witness) Set.t;
      (** The variables of the arguments and of the conditions it is held under. *)
  guarded : bool;  (** Whether it is held only under a condition. *)
}

let same left right =
  String.equal left.pred right.pred
  && List.equal String.equal left.spellings right.spellings

let make_held ?(guards = []) pred args =
  {
    pred;
    args;
    spellings = List.map args ~f:Expr.to_string;
    mentions =
      List.fold (args @ guards)
        ~init:(Set.empty (module Ident))
        ~f:(fun mentions arg -> Set.union mentions (Expr.local_vars arg));
    guarded = not (List.is_empty guards);
  }

(** The conjuncts of [expr] outside any binder, conditional or implication. *)
let rec conjuncts (expr : Expr.t) =
  match expr with
  | App (And, args, _) -> List.concat_map args ~f:conjuncts
  | _ -> [ expr ]

(** The conjuncts of [expr] outside any binder, with the conditions of the conditionals
    and implications they are under. *)
let rec guarded_conjuncts ?(guards = []) (expr : Expr.t) =
  match expr with
  | App (And, args, _) -> List.concat_map args ~f:(guarded_conjuncts ~guards)
  | App (Ite, [ c; a; b ], _) ->
      guarded_conjuncts ~guards:(c :: guards) a
      @ guarded_conjuncts ~guards:(c :: guards) b
  | App (Impl, [ c; b ], _) -> guarded_conjuncts ~guards:(c :: guards) b
  | _ -> [ (guards, expr) ]

(** The predicate or invariant that [expr] is an instance of, resolved, with its arguments
    and the number of its explicit parameters, which the implicit ones follow. *)
let atom (expr : Expr.t) : (string * Expr.t list * int) option Rewriter.t =
  let open Rewriter.Syntax in
  match expr with
  | App (Var name, (_ :: _ as args), _) ->
      let+ found = Rewriter.resolve_and_find_opt name in
      Option.bind found ~f:(fun (resolved, symbol) ->
          match Rewriter.Symbol.orig_symbol symbol with
          | CallDef
              {
                call_decl = { call_decl_kind = Pred | Invariant; call_decl_formals; _ };
                _;
              } ->
              Some (QualIdent.to_string resolved, args, List.length call_decl_formals)
          | _ -> None)
  | _ -> Rewriter.return None

(** The instances that [specs] hold, after [renaming], if not consumed: those under
    conditionals and implications only if [guarded]. *)
let instances ?(guarded = false) renaming (specs : Stmt.spec list) =
  let open Rewriter.Syntax in
  let forms =
    List.concat_map specs ~f:(fun spec ->
        let form = Expr.alpha_renaming spec.Stmt.spec_form renaming in
        if guarded then guarded_conjuncts form
        else List.map (conjuncts form) ~f:(fun form -> ([], form)))
  in
  let+ atoms =
    Rewriter.List.map forms ~f:(fun (guards, form) ->
        let+ atom = atom form in
        Option.map atom ~f:(fun (pred, args, _) -> make_held ~guards pred args))
  in
  List.filter_opt atoms

(** [held] and [gained]; an instance held under a condition does not replace one with the
    same arguments held unconditionally. *)
let gain gained held =
  let gained =
    List.filter gained ~f:(fun g ->
        not (g.guarded && List.exists held ~f:(fun h -> (not h.guarded) && same g h)))
  in
  gained
  @ List.filter held ~f:(fun h ->
      not (List.exists gained ~f:(fun g -> same g h && (h.guarded || not g.guarded))))

(** [held] without one instance of each of [consumed]. *)
let consume consumed held =
  List.fold consumed ~init:held ~f:(fun held c ->
      let rec drop = function
        | [] -> []
        | h :: rest -> if same h c then rest else h :: drop rest
      in
      drop held)

let invalidate assigned held =
  List.filter held ~f:(fun h -> not (List.exists assigned ~f:(Set.mem h.mentions)))

let variable_of (vd : Type.var_decl) (expr : Expr.t) =
  match expr with
  | App (Var name, [], _) -> Ident.equal (QualIdent.unqualify name) vd.var_name
  | _ -> false

(** The argument for the omitted implicit parameter [v], given [renaming] of the callee's
    supplied parameters, if the held instances determine it where witness computation
    cannot: [v] is, in the precondition's resources, only an explicit argument of
    predicates, each of whose instances held agree with the atom on the other arguments,
    and all of them give the same value. [`None_fits] if no instance agrees. *)
let candidate held renaming ~omitted (precond : Stmt.spec list) (v : Type.var_decl) =
  let open Rewriter.Syntax in
  let mentions arg (o : Type.var_decl) = Set.mem (Expr.local_vars arg) o.var_name in
  let forms =
    List.concat_map precond ~f:(fun spec ->
        conjuncts (Expr.alpha_renaming spec.Stmt.spec_form renaming))
    |> List.filter ~f:(fun form -> mentions form v)
    (* A pure conjunct is no source of witnesses: only resources compete. *)
    |> List.filter ~f:(fun form -> not (Type.equal (Expr.to_type form) Type.bool))
  in
  let+ atoms = Rewriter.List.map forms ~f:atom in
  (* The values that the held instances give for [v] through one atom, if it is one. *)
  let values = function
    | None -> None
    | Some (pred, args, explicit) -> (
        match
          List.filter_mapi args ~f:(fun i arg -> Option.some_if (mentions arg v) i)
        with
        | [ position ]
          when position < explicit && variable_of v (List.nth_exn args position) ->
            (* Other omitted parameters, as whole arguments, match anything: they are
               filled next, from the same instance. *)
            let wildcard arg = List.exists omitted ~f:(fun o -> variable_of o arg) in
            let compared =
              List.filteri args ~f:(fun i arg -> i <> position && not (wildcard arg))
              |> List.map ~f:Expr.to_string
            in
            if
              List.exists args ~f:(fun arg ->
                  (not (wildcard arg)) && List.exists omitted ~f:(mentions arg))
            then None
            else
              Some
                (List.filter_map held ~f:(fun h ->
                     if
                       (not (String.equal h.pred pred))
                       || List.length h.args <> List.length args
                     then None
                     else
                       let held_compared =
                         List.filteri h.spellings ~f:(fun i _ ->
                             i <> position && not (wildcard (List.nth_exn args i)))
                       in
                       Option.some_if
                         (List.equal String.equal held_compared compared)
                         (List.nth_exn h.args position)))
        | _ -> None)
  in
  match Option.all (List.map atoms ~f:values) with
  | None | Some [] -> `Undetermined
  | Some (first :: rest) ->
      let spelled values = List.map values ~f:Expr.to_string in
      let agreed =
        List.filter first ~f:(fun value ->
            List.for_all rest ~f:(fun values ->
                List.mem (spelled values) (Expr.to_string value) ~equal:String.equal))
      in
      begin match
        List.dedup_and_sort agreed ~compare:(fun a b ->
            String.compare (Expr.to_string a) (Expr.to_string b))
      with
      | [ argument ] -> `Found argument
      | [] -> `None_fits
      | _ -> `Ambiguous
      end

(** [call_desc] with the omitted implicit arguments that [held] determines, and the
    instances held after the call. *)
let call held (stmt : Stmt.t) (call_desc : Stmt.call_desc) =
  let open Rewriter.Syntax in
  let* callee = Rewriter.resolve_and_find_opt call_desc.call_name in
  let procedure =
    Option.bind callee ~f:(fun (_, symbol) ->
        match Rewriter.Symbol.orig_symbol symbol with
        | CallDef { call_decl = { call_decl_kind = Proc | Lemma; _ }; _ } -> Some symbol
        | _ -> None)
  in
  match procedure with
  | Some symbol when not call_desc.call_is_spawn ->
      let* call_decl = Rewriter.Symbol.reify_callable_decl symbol in
      let renaming_of pairs =
        List.fold pairs
          ~init:(Map.empty (module QualIdent))
          ~f:(fun renaming ((formal : Type.var_decl), arg) ->
            Map.set renaming ~key:(QualIdent.from_ident formal.var_name) ~data:arg)
      in
      let renaming = renaming_of (Callable.call_arguments call_decl call_desc) in
      (* Each omitted argument is filled independently of the others. *)
      let rec fill renaming found = function
        | [] -> Rewriter.return (renaming, found)
        | (v : Type.var_decl) :: rest -> (
            let omitted =
              List.filter (Callable.omitted_formals call_decl call_desc) ~f:(fun o ->
                  not (List.Assoc.mem found o.Type.var_name ~equal:Ident.equal))
            in
            let find held =
              candidate held renaming ~omitted call_decl.call_decl_precond v
            in
            (* Instances held only under a condition count when no other one fits. *)
            let* argument =
              let* unconditional = find (List.filter held ~f:(fun h -> not h.guarded)) in
              match unconditional with
              | `Found argument -> Rewriter.return (Some argument)
              | `Ambiguous | `Undetermined -> Rewriter.return None
              | `None_fits ->
                  let+ conditional = find (List.filter held ~f:(fun h -> h.guarded)) in
                  begin match conditional with
                  | `Found argument -> Some argument
                  | `Ambiguous | `Undetermined | `None_fits -> None
                  end
            in
            match argument with
            | Some argument ->
                fill
                  (Map.set renaming ~key:(QualIdent.from_ident v.var_name) ~data:argument)
                  ((v.var_name, argument) :: found)
                  rest
            | None -> fill renaming found rest)
      in
      let* renaming, found =
        fill renaming [] (Callable.omitted_formals call_decl call_desc)
      in
      let call_desc =
        Callable.fill_implicit_args call_decl call_desc ~fill:(fun v ->
            List.Assoc.find found v.var_name ~equal:Ident.equal)
      in
      let complete = List.is_empty (Callable.omitted_formals call_decl call_desc) in
      let* consumed = instances renaming call_decl.call_decl_precond in
      let held = consume consumed held in
      let assigned = List.map call_desc.call_lhs ~f:QualIdent.unqualify in
      let held = invalidate assigned held in
      let* held =
        if not complete then Rewriter.return held
        else
          let returns, lhs =
            ( List.take call_decl.call_decl_returns (List.length call_desc.call_lhs),
              call_desc.call_lhs )
          in
          let renaming =
            List.fold (List.zip_exn returns lhs) ~init:renaming
              ~f:(fun renaming ((r : Type.var_decl), x) ->
                Map.set renaming
                  ~key:(QualIdent.from_ident r.var_name)
                  ~data:(Expr.mk_var ~typ:r.var_type x))
          in
          let dropped =
            List.drop call_decl.call_decl_returns (List.length call_desc.call_lhs)
          in
          let+ gained = instances ~guarded:true renaming call_decl.call_decl_postcond in
          let gained =
            List.filter gained ~f:(fun h ->
                not
                  (List.exists dropped ~f:(fun (r : Type.var_decl) ->
                       Set.mem h.mentions r.var_name)))
          in
          gain gained held
      in
      Rewriter.return ({ stmt with stmt_desc = Basic (Call call_desc) }, held)
  | _ ->
      let assigned = List.map call_desc.call_lhs ~f:QualIdent.unqualify in
      Rewriter.return (stmt, invalidate assigned held)

let empty_renaming = Map.empty (module QualIdent)

(** The variables [stmt] assigns, if it is a basic statement. *)
let assigned_vars (stmt : Stmt.t) : Ident.t list =
  let idents = List.map ~f:QualIdent.unqualify in
  match stmt.stmt_desc with
  | Basic (Assign { assign_lhs; _ }) -> idents assign_lhs
  | Basic (Bind { bind_lhs; _ }) -> idents bind_lhs
  | Basic (Havoc { havoc_var; _ }) -> idents [ havoc_var ]
  | Basic (Call { call_lhs; _ }) -> idents call_lhs
  | Basic (New { new_lhs; _ }) -> idents [ new_lhs ]
  | Basic (FieldRead { field_read_lhs; _ }) -> idents [ field_read_lhs ]
  | Basic (AUAction { auaction_kind = OpenAU { lhs; _ } }) ->
      List.concat_map lhs ~f:(fun e -> Set.to_list (Expr.local_vars e))
  | _ -> []

let is_false (e : expr) = match e with App (Bool false, [], _) -> true | _ -> false

(** [stmt] with the implicit arguments of its calls supplied, given the instances [held]
    before it, and those held after it: [None] where no execution continues, after
    [assume false]. *)
let rec track (held : held list) (stmt : Stmt.t) : (Stmt.t * held list option) Rewriter.t
    =
  let open Rewriter.Syntax in
  match stmt.stmt_desc with
  | Block block ->
      (* Code after [assume false] is checked against nothing held. *)
      let+ held, body =
        Rewriter.List.fold_left block.block_body ~init:(Some held, [])
          ~f:(fun (held, body) s ->
            let+ s, after = track (Option.value held ~default:[]) s in
            (Option.bind held ~f:(fun _ -> after), s :: body))
      in
      ({ stmt with stmt_desc = Block { block with block_body = List.rev body } }, held)
  | Cond cond ->
      let* cond_then, after_then = track held cond.cond_then in
      let+ cond_else, after_else = track held cond.cond_else in
      let joined =
        match (after_then, after_else) with
        | _ when cond.cond_if_assumes_false -> after_else
        | None, after | after, None -> after
        | Some after_then, Some after_else ->
            Some (List.filter after_then ~f:(fun h -> List.exists after_else ~f:(same h)))
      in
      ({ stmt with stmt_desc = Cond { cond with cond_then; cond_else } }, joined)
  | Basic (Spec ((Assume | Inhale), spec)) when is_false spec.spec_form ->
      Rewriter.return (stmt, None)
  | Basic (Call call_desc) ->
      let+ stmt, held = call held stmt call_desc in
      (stmt, Some held)
  | Basic (Use use_desc) ->
      let* atom =
        atom (Expr.mk_app ~typ:Type.perm (Var use_desc.use_name) use_desc.use_args)
      in
      let instance = Option.map atom ~f:(fun (pred, args, _) -> make_held pred args) in
      let held =
        match (use_desc.use_kind, instance) with
        | Fold, Some instance -> gain [ instance ] held
        | Unfold, Some instance -> consume [ instance ] held
        | _, None -> held
      in
      Rewriter.return (stmt, Some held)
  | Basic (Spec (Inhale, spec)) ->
      let+ gained = instances ~guarded:true empty_renaming [ spec ] in
      (stmt, Some (gain gained held))
  | Basic (Spec (Exhale, spec)) ->
      let+ consumed = instances empty_renaming [ spec ] in
      (stmt, Some (consume consumed held))
  | Basic (Spec (Cut, _)) -> Rewriter.return (stmt, Some [])
  | Basic _ -> Rewriter.return (stmt, Some (invalidate (assigned_vars stmt) held))
  | Loop _ | StmtExt _ ->
      let+ stmt =
        Rewriter.Stmt.descend stmt ~f:(fun s ->
            let+ s, _ = track [] s in
            s)
      in
      (stmt, Some [])

(** [callable] with the implicit arguments of its calls supplied where its preconditions
    and the instances held along the way determine them. *)
let rewrite_callable (callable : Callable.t) : Callable.t Rewriter.t =
  let open Rewriter.Syntax in
  let* held =
    instances ~guarded:true empty_renaming callable.call_decl.call_decl_precond
  in
  Rewriter.Callable.rewrite_stmts callable ~f:(fun body ->
      let+ body, _ = track held body in
      body)
