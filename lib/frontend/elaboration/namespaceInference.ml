open Base
open Ast

type t = {
  namespaces : NamespaceContract.namespace_decl Map.M(QualIdent).t;
  equations : NamespaceEquations.t;
  entailment : NamespaceEntailment.t;
  regions : NamespaceRegions.t;
  callables : NamespaceContract.callable_summary Map.M(QualIdent).t;
}
(** Draft inference; installing a frozen contract requires subsequent validation. *)

let namespace draft name = Map.find draft.namespaces name
let callable draft name = Map.find draft.callables name

type callable_seed = {
  kind : Callable.call_kind;
  origin : NamespaceOrigins.t option;
  forwarding : NamespaceOrigins.t option;
  formals : Type.var_decl list;
  returns : Type.var_decl list;
  required : Callable.mask;
  inferred : Callable.mask;
  granted : Callable.mask;
  guarded : (Expr.t list * Callable.mask_entry) list;
      (** Grants that hold only in the cases they are paired with. *)
  opens : Callable.mask option;
  openings : Callable.mask;  (** The invariants the body unfolds. *)
  calls : (QualIdent.t * QualIdent.subst * Expr.t option list) list;
      (** The callables the body calls, by their original names, with the substitution of
          the instance named and the arguments, [None] for an omitted one. *)
}

type collection = {
  namespaces : NamespaceContract.namespace_decl Map.M(QualIdent).t;
  seeds : callable_seed Map.M(QualIdent).t;
  body_references : Set.M(QualIdent).t;
  defaulted : Set.M(QualIdent).t;
      (** The mask members an implementation leaves to their default. *)
}

let formal_names formals =
  List.map formals ~f:(fun formal -> formal.Type.var_name) |> Set.of_list (module Ident)

let expressible_formals decl atomic =
  List.filter decl.Callable.call_decl_formals ~f:(fun formal ->
      not (atomic && formal.Type.var_implicit))
  |> formal_names

let application_entries (name, kind, args) =
  let dependencies = (Callable.MaskHead.Dependencies name, args) in
  match kind with
  | Callable.Invariant -> [ Callable.invariant_mask_entry name args; dependencies ]
  | Pred -> [ dependencies ]
  | Func | Proc | Lemma -> assert false

let required_expression formals expression =
  let open Rewriter.Syntax in
  let+ applications = Masks.expr_inv_applications ~explicit_only:true expression in
  List.concat_map applications ~f:(fun (name, kind, args) ->
      application_entries (name, kind, Masks.truncate_to_formal_expressible formals args))
  |> Callable.mask_canon

let required_specs decl =
  let open Rewriter.Syntax in
  let+ masks =
    Rewriter.List.map decl.Callable.call_decl_precond ~f:(fun spec ->
        required_expression (expressible_formals decl spec.spec_atomic) spec.spec_form)
  in
  Callable.mask_canon (List.concat masks)

(* The procedures of the atomic-update tokens in [expression]. *)
let token_procedures expression =
  Expr.map
    ~enter:(fun () _ variables -> ((), variables))
    ~app:(fun () constructor children _ ->
      let nested = List.concat children in
      match constructor with Expr.AUPred name -> name :: nested | _ -> nested)
    ~binder:(fun () _ _ _ body _ -> body)
    () expression

let symbolic_tokens expression =
  List.map (token_procedures expression) ~f:(fun name ->
      (Callable.MaskHead.Dependencies name, []))

(** The requirements of [proc]'s atomic precondition, with symbolic entries for the tokens
    nested in it, in the names of [proc]'s instance. *)
let atomic_requirements ~loc proc =
  let open Rewriter.Syntax in
  let* symbol = Rewriter.find proc in
  (* Instantiated callable locals remain in the template's physical scope. *)
  let scope = Rewriter.Symbol.orig_qid symbol in
  let decl =
    match Rewriter.Symbol.orig_symbol symbol with
    | Module.CallDef { call_decl; _ } -> call_decl
    | _ -> Util.Error.internal_error loc "Expected an atomic-update callable"
  in
  let atomic = List.filter decl.call_decl_precond ~f:(fun spec -> spec.spec_atomic) in
  let scope_member =
    match decl.call_decl_formals with
    | formal :: _ -> formal.Type.var_name
    | [] -> ProgUtils.callable_au_token_ident ~loc (QualIdent.unqualify proc)
  in
  let* required =
    Rewriter.in_scope_of
      (QualIdent.append scope scope_member)
      (required_specs { decl with call_decl_precond = atomic })
  in
  let nested =
    List.concat_map atomic ~f:(fun spec -> symbolic_tokens spec.Stmt.spec_form)
  in
  let requalify = QualIdent.requalify (Rewriter.Symbol.subst symbol) in
  Rewriter.List.map (required @ nested) ~f:(fun (head, args) ->
      let+ args =
        Rewriter.List.map args ~f:(Rewriter.Expr.rewrite_qual_idents ~f:requalify)
      in
      (Callable.map_mask_head head ~f:requalify, args))

(* A token yields only its procedure's atomic precondition, which implementations share,
   so that precondition bounds what it exposes. Tokens nested there stay symbolic. *)
let latent_dependencies expression =
  let open Rewriter.Syntax in
  let+ bounds =
    Rewriter.List.map (token_procedures expression) ~f:(fun name ->
        let+ required = atomic_requirements ~loc:(QualIdent.to_loc name) name in
        List.map required ~f:(fun (head, _) -> (head, [])))
  in
  Callable.mask_canon (List.concat bounds)

let exposed_specs decl =
  let open Rewriter.Syntax in
  let* ordinary = required_specs decl in
  Rewriter.List.fold_left decl.Callable.call_decl_precond ~init:ordinary
    ~f:(fun mask spec ->
      let+ latent = latent_dependencies spec.spec_form in
      Callable.mask_union mask latent)

let exposed_expression formals expression =
  let open Rewriter.Syntax in
  let* ordinary = required_expression formals expression in
  let+ latent = latent_dependencies expression in
  Callable.mask_union ordinary latent

(* Extension expressions in their core form, which elaboration produces later. *)
let rec lower_extensions expression =
  let open Rewriter.Syntax in
  match expression with
  | Expr.App (ExprExt expr_ext, args, attr) ->
      let* args = Rewriter.List.map args ~f:lower_extensions in
      let* ext_hooks = Rewriter.current_ext_hooks in
      ext_hooks.rewrite_expr_ext expr_ext args attr
  | _ -> Rewriter.Expr.descend expression ~f:lower_extensions

(* The applications [expression] guarantees, each with the pure cases it holds under. *)
let rec guaranteed cases expression =
  match expression with
  | Expr.App (And, args, _) -> List.concat_map args ~f:(guaranteed cases)
  | Binder (Exists, _, _, body, _) -> guaranteed cases body
  | App (Ite, [ condition; left; right ], _) ->
      guaranteed (condition :: cases) left
      @ guaranteed (Expr.mk_not condition :: cases) right
  | App (Impl, [ condition; body ], _) -> guaranteed (condition :: cases) body
  | App (Var _, _, _) -> [ (List.rev cases, expression) ]
  | _ -> []

(** The grants of [decl]'s postcondition: those it always establishes, and those it
    establishes only in some cases, with these cases. *)
let granted_specs decl =
  let open Rewriter.Syntax in
  let+ grants =
    Rewriter.List.map decl.Callable.call_decl_postcond ~f:(fun spec ->
        let* form =
          Rewriter.eval_with_user_state ~init:() (lower_extensions spec.Stmt.spec_form)
        in
        let expressible =
          Set.union
            (expressible_formals decl spec.spec_atomic)
            (formal_names decl.call_decl_returns)
        in
        let in_terms_of_contract expression =
          Set.is_subset (Expr.local_vars expression) ~of_:expressible
        in
        let+ grants =
          Rewriter.List.map (guaranteed [] form) ~f:(fun (cases, application) ->
              let+ applications = Masks.expr_grant_applications application in
              List.filter_map applications ~f:(fun (name, kind, args) ->
                  let prefix = Masks.truncate_to_formal_expressible expressible args in
                  if
                    List.length prefix <> List.length args
                    || not (List.for_all cases ~f:in_terms_of_contract)
                  then None
                  else
                    match kind with
                    | Callable.Invariant ->
                        Some (cases, Callable.invariant_mask_entry name args)
                    | Pred -> Some (cases, (Callable.MaskHead.Dependencies name, args))
                    | Func | Proc | Lemma -> None))
        in
        List.concat grants)
  in
  let unconditional, guarded =
    List.partition_map (List.concat grants) ~f:(function
      | [], grant -> First grant
      | cases, grant -> Second (cases, grant))
  in
  (Callable.mask_canon unconditional, guarded)

let ancestry (decl : Callable.call_decl) =
  Option.value_map decl.call_decl_ancestry ~default:NamespaceContract.Root
    ~f:(fun clause -> NamespaceContract.Declared clause)

let allocate symbol =
  let open Rewriter.Syntax in
  let* () =
    match symbol with
    | Module.CallDef { call_decl = { call_decl_kind = Pred | Invariant; _ } as decl; _ }
      ->
        let* owner = Rewriter.current_scope_id in
        let name = QualIdent.append owner decl.call_decl_name in
        let* alias = Rewriter.Option.map decl.call_decl_alias ~f:Rewriter.resolve in
        let* state = Rewriter.current_user_state in
        let namespace : NamespaceContract.namespace_decl =
          {
            name;
            formals = decl.call_decl_formals;
            definition = Abstract;
            ancestry = ancestry decl;
            alias;
          }
        in
        Rewriter.set_user_state
          { state with namespaces = Map.set state.namespaces ~key:name ~data:namespace }
    | Module.MaskDef mask ->
        (* A mask member's definition is its mask. An implementation may leave it to its
           default; an interface's stays symbolic. *)
        let* owner = Rewriter.current_scope_id in
        let name = QualIdent.append owner mask.mask_name in
        let* owner_symbol = Rewriter.find_absolute owner in
        let in_interface =
          match owner_symbol with
          | Some (Module.ModDef { mod_decl; _ }) -> mod_decl.mod_decl_is_interface
          | _ -> false
        in
        let* definition =
          match mask.mask_body with
          | None -> Rewriter.return NamespaceContract.Abstract
          | Some body ->
              let+ mask = Masks.resolve_mask body in
              NamespaceContract.Defined mask
        in
        let* state = Rewriter.current_user_state in
        let namespace : NamespaceContract.namespace_decl =
          {
            name;
            formals = mask.mask_formals;
            definition;
            ancestry = NamespaceContract.Root;
            alias = None;
          }
        in
        let defaulted =
          if in_interface || Option.is_some mask.mask_body then state.defaulted
          else Set.add state.defaulted name
        in
        Rewriter.set_user_state
          {
            state with
            namespaces = Map.set state.namespaces ~key:name ~data:namespace;
            defaulted;
          }
    | _ -> Rewriter.return ()
  in
  Rewriter.return symbol

let rec collect_body_references (stmt : Stmt.t) =
  let open Rewriter.Syntax in
  let reference =
    match stmt.stmt_desc with
    | Basic (Call { call_name; _ }) -> Some call_name
    | Basic (Use { use_name; _ }) -> Some use_name
    | Basic (AUAction { auaction_kind = OpenAU { proc_qi; _ } }) -> Some proc_qi
    | _ -> None
  in
  match reference with
  | Some name ->
      let* state = Rewriter.current_user_state in
      let+ () =
        Rewriter.set_user_state
          { state with body_references = Set.add state.body_references name }
      in
      stmt
  | None -> Rewriter.Stmt.descend ~f:collect_body_references stmt

(* The invariants [stmt] unfolds and the callables it calls, with their arguments. *)
let body_uses ~stmt_ext_contents (stmt : Stmt.t) =
  let rec uses (stmt : Stmt.t) (openings, calls) =
    match stmt.stmt_desc with
    | Block block -> List.fold block.block_body ~init:(openings, calls) ~f:(Fn.flip uses)
    | Cond cond -> uses cond.cond_else (uses cond.cond_then (openings, calls))
    | Loop loop -> uses loop.loop_postbody (uses loop.loop_prebody (openings, calls))
    | StmtExt ext ->
        let _, nested = stmt_ext_contents ext in
        List.fold nested ~init:(openings, calls) ~f:(Fn.flip uses)
    | Basic (Use { use_kind = Unfold; use_name; use_args; _ }) ->
        ((use_name, use_args) :: openings, calls)
    | Basic (Call ({ call_name; call_args; _ } as call)) ->
        ( openings,
          (call_name, List.map call_args ~f:Option.some @ call.call_implicit_args)
          :: calls )
    | Basic _ -> (openings, calls)
  in
  uses stmt ([], [])

(* What the body of [call] opens and calls, resolved in its scope. *)
let resolved_uses (call : Callable.t) =
  let open Rewriter.Syntax in
  match call.call_def with
  | ProcDef { proc_body = Some body } ->
      let* ext_hooks = Rewriter.current_ext_hooks in
      let openings, calls =
        body_uses ~stmt_ext_contents:ext_hooks.stmt_ext_contents body
      in
      let* openings =
        Rewriter.List.map openings ~f:(fun (name, args) ->
            let+ resolved = Rewriter.resolve_and_find_opt ~read_only:true name in
            match resolved with
            | Some (name, symbol) -> (
                match Rewriter.Symbol.orig_symbol symbol with
                | Module.CallDef { call_decl = { call_decl_kind = Invariant; _ }; _ } ->
                    Some (Callable.invariant_mask_entry name args)
                | _ -> None)
            | None -> None)
      in
      let+ calls =
        Rewriter.List.map calls ~f:(fun (name, args) ->
            let+ resolved = Rewriter.resolve_and_find_opt ~read_only:true name in
            Option.map resolved ~f:(fun (_, symbol) ->
                (Rewriter.Symbol.orig_qid symbol, Rewriter.Symbol.subst symbol, args)))
      in
      (List.filter_opt openings, List.filter_opt calls)
  | ProcDef { proc_body = None } | FuncDef _ -> Rewriter.return ([], [])

let collect symbol =
  let open Rewriter.Syntax in
  let* () =
    match symbol with
    | Module.CallDef ({ call_decl = { call_decl_alias = None; _ } as decl; _ } as call) ->
        let* owner = Rewriter.current_scope_id in
        let name = QualIdent.append owner decl.call_decl_name in
        let* origin =
          match decl.call_decl_kind with
          | Proc | Lemma -> NamespaceOrigins.find ~owner decl
          | Func | Pred | Invariant -> Rewriter.return None
        in
        let* _ = Rewriter.enter_callable call in
        let* () =
          match call.call_def with
          | ProcDef { proc_body = Some body } ->
              let+ _ = collect_body_references body in
              ()
          | ProcDef { proc_body = None } | FuncDef _ -> Rewriter.return ()
        in
        let* openings, calls = resolved_uses call in
        let* definition, inferred, granted, opens =
          match decl.call_decl_kind with
          | Pred | Invariant ->
              let+ definition =
                match call.call_def with
                | FuncDef { func_body = Some body } ->
                    let+ mask =
                      exposed_expression (formal_names decl.call_decl_formals) body
                    in
                    NamespaceContract.Defined mask
                | FuncDef { func_body = None } ->
                    begin match decl.call_decl_bound with
                    | None -> Rewriter.return NamespaceContract.Abstract
                    | Some clause ->
                        let+ bound = Masks.resolve_mask (Callable.bound_mask clause) in
                        NamespaceContract.Bounded bound
                    end
                | ProcDef _ -> assert false
              in
              ( Some definition,
                [
                  ( Callable.MaskHead.Dependencies name,
                    List.map decl.call_decl_formals ~f:Expr.from_var_decl );
                ],
                ([], []),
                None )
          | Proc | Lemma ->
              let* inferred = required_specs decl in
              let* granted = granted_specs decl in
              let+ opens =
                Rewriter.Option.map (Callable.opens_clause decl) ~f:(fun clause ->
                    Masks.resolve_mask (Callable.bound_mask clause))
              in
              (None, inferred, granted, opens)
          | Func -> Rewriter.return (None, [], ([], []), None)
        in
        let same_modes =
          List.equal (fun left right ->
              Bool.equal left.Type.var_ghost right.Type.var_ghost
              && Bool.equal left.var_implicit right.var_implicit)
        in
        let* forwarding =
          match (decl.call_decl_kind, call.call_def) with
          | Pred, FuncDef { func_body = Some (Expr.App (Expr.Var target, args, _)) }
            when match
                   List.zip args (decl.call_decl_formals @ decl.call_decl_returns)
                 with
                 | Unequal_lengths -> false
                 | Ok pairs ->
                     List.for_all pairs ~f:(fun (argument, formal) ->
                         match argument with
                         | Expr.App (Expr.Var variable, [], _) ->
                             QualIdent.equal variable
                               (QualIdent.from_ident formal.Type.var_name)
                         | _ -> false) ->
              let* target, symbol = Rewriter.resolve_and_find target in
              begin match Rewriter.Symbol.orig_symbol symbol with
              | Module.CallDef
                  { call_decl = { call_decl_kind = Pred; _ } as target_decl; _ }
                when same_modes target_decl.call_decl_formals decl.call_decl_formals
                     && same_modes target_decl.call_decl_returns decl.call_decl_returns ->
                  Rewriter.return
                    (if QualIdent.equal target name then None
                     else
                       Some
                         NamespaceOrigins.
                           {
                             name = Rewriter.Symbol.orig_qid symbol;
                             substitution = Rewriter.Symbol.subst symbol;
                           })
              | _ -> Rewriter.return None
              end
          | _ -> Rewriter.return None
        in
        let* exposed =
          match decl.call_decl_kind with
          | Callable.Proc | Lemma -> exposed_specs decl
          | Func | Pred | Invariant -> Rewriter.return inferred
        in
        let* _ = Rewriter.exit_callable call in
        let* state = Rewriter.current_user_state in
        let namespaces =
          match definition with
          | None -> state.namespaces
          | Some definition ->
              Map.update state.namespaces name ~f:(fun previous ->
                  { (Option.value_exn previous) with definition })
        in
        let seed =
          {
            kind = decl.call_decl_kind;
            origin;
            forwarding;
            formals = decl.call_decl_formals;
            returns = decl.call_decl_returns;
            required = Option.value opens ~default:inferred;
            inferred = exposed;
            granted = fst granted;
            guarded = snd granted;
            opens;
            openings;
            calls;
          }
        in
        Rewriter.set_user_state
          { state with namespaces; seeds = Map.set state.seeds ~key:name ~data:seed }
    | _ -> Rewriter.return ()
  in
  Rewriter.return symbol

let resource_names mask = List.map mask ~f:(fun (head, _) -> Callable.mask_head_name head)

let body_resources (state : collection) callables =
  let open Rewriter.Syntax in
  let summary_resources (summary : NamespaceContract.callable_summary) =
    resource_names (summary.requires @ summary.grants @ summary.exact_grants)
    @ List.concat_map summary.guarded_grants ~f:(fun grant -> resource_names grant.grants)
  in
  let* names =
    Rewriter.List.map (Set.to_list state.body_references) ~f:(fun name ->
        Rewriter.in_scope_of name
          (let+ resolved = Rewriter.resolve_and_find_opt ~read_only:true name in
           match resolved with
           | Some (name, symbol) ->
               begin match Rewriter.Symbol.orig_symbol symbol with
               | Module.CallDef
                   { call_decl = { call_decl_kind = Pred | Invariant; _ }; _ } ->
                   [ name ]
               | Module.CallDef { call_decl = { call_decl_kind = Proc | Lemma; _ }; _ } ->
                   let original = Rewriter.Symbol.orig_qid symbol in
                   let names =
                     match Map.find state.seeds original with
                     | Some seed ->
                         resource_names
                           (seed.required @ seed.inferred @ seed.granted
                          @ List.map seed.guarded ~f:snd)
                     | None ->
                         Option.value_map (Map.find callables original) ~default:[]
                           ~f:summary_resources
                   in
                   List.map names ~f:(QualIdent.requalify (Rewriter.Symbol.subst symbol))
               | _ -> []
               end
           | None -> []))
  in
  let names = List.concat names |> List.dedup_and_sort ~compare:QualIdent.compare in
  let+ names =
    Rewriter.List.map names ~f:(fun name ->
        let+ canonical = NamespaceEntailment.canonical_name ~physical:true name in
        if QualIdent.equal canonical name then [ name ] else [ name; canonical ])
  in
  List.concat names

(** Copy instantiated equations through the symbol's substitution, without inspecting
    instantiated bodies. Abstract declarations stay symbolic. *)
let complete_namespaces (state : collection) callables =
  let open Rewriter.Syntax in
  let* body_resources = body_resources state callables in
  let pending =
    List.concat_map (Map.data state.namespaces) ~f:NamespaceContract.references
    @ List.concat_map (Map.data state.seeds) ~f:(fun seed ->
        resource_names
          (seed.inferred @ seed.required @ seed.granted @ List.map seed.guarded ~f:snd))
    @ body_resources
  in
  (* A referenced root can be regional through an otherwise unused child. *)
  let descendants =
    Map.fold state.namespaces
      ~init:(Map.empty (module QualIdent))
      ~f:(fun ~key:name ~data:decl descendants ->
        match decl.ancestry with
        | Declared _ when QualIdent.is_qualified name ->
            Map.add_multi descendants ~key:(QualIdent.pop name) ~data:name
        | Declared _ | Root | Unresolved -> descendants)
  in
  let rec complete namespaces owners = function
    | [] -> Rewriter.return namespaces
    | name :: pending when Map.mem namespaces name -> complete namespaces owners pending
    | name :: pending ->
        let* declaration, owners, siblings =
          Rewriter.in_scope_of name
            (let* _, symbol = Rewriter.resolve_and_find name in
             let original = Rewriter.Symbol.orig_qid symbol in
             let requalify = QualIdent.requalify (Rewriter.Symbol.subst symbol) in
             let* declaration =
               match Map.find state.namespaces original with
               | None ->
                   let+ reified = Rewriter.Symbol.reify symbol in
                   begin match reified with
                   | Module.MaskDef mask ->
                       {
                         NamespaceContract.name;
                         formals = mask.mask_formals;
                         definition = Abstract;
                         ancestry = Root;
                         alias = None;
                       }
                   | Module.CallDef { call_decl = decl; _ } ->
                       {
                         NamespaceContract.name;
                         formals = decl.call_decl_formals;
                         definition = Abstract;
                         ancestry = ancestry decl;
                         alias = decl.call_decl_alias;
                       }
                   | _ ->
                       Util.Error.internal_error (QualIdent.to_loc name)
                         "Expected a resource or mask member in a namespace"
                   end
               | Some template ->
                   let* declaration =
                     NamespaceContract.map_state_namespace_decl
                       ~name:(fun name -> Rewriter.return (requalify name))
                       ~expr:(Rewriter.Expr.rewrite_qual_idents ~f:requalify)
                       ~typ:(Rewriter.Type.rewrite_qual_idents ~f:requalify)
                       template
                   in
                   let+ definition =
                     match declaration.definition with
                     | Abstract -> Rewriter.return NamespaceContract.Abstract
                     | Bounded body ->
                         let+ body = Masks.resolve_mask body in
                         NamespaceContract.Bounded body
                     | Defined body ->
                         let+ body = Masks.resolve_mask body in
                         NamespaceContract.Defined body
                   in
                   { declaration with name; definition }
             in
             if QualIdent.is_local original then Rewriter.return (declaration, owners, [])
             else
               let owner = QualIdent.pop original in
               let projected = requalify owner in
               if Set.mem owners projected then Rewriter.return (declaration, owners, [])
               else
                 Rewriter.return
                   ( declaration,
                     Set.add owners projected,
                     List.map (Map.find_multi descendants owner) ~f:requalify ))
        in
        complete
          (Map.set namespaces ~key:name ~data:declaration)
          owners
          (NamespaceContract.references declaration @ siblings @ pending)
  in
  complete state.namespaces (Set.empty (module QualIdent)) pending

let covers entry grant =
  match Callable.mask_entry_meet entry grant with
  | Some meet -> Callable.compare_mask_entry meet grant = 0
  | None -> false

let summarize equations seed =
  let expanded = NamespaceEquations.expand_required equations seed.required in
  let requires =
    match (seed.kind, seed.opens) with
    | (Callable.Proc | Lemma), None ->
        List.filter expanded ~f:(fun (head, _) -> Callable.is_invariant_head head)
    | Pred, _ -> seed.inferred
    | (Func | Invariant), _ | (Proc | Lemma), Some _ -> expanded
  in
  let inferred = NamespaceEquations.expand_required equations seed.inferred in
  let omitted =
    List.filter inferred ~f:(fun entry ->
        not (List.exists requires ~f:(fun permitted -> covers permitted entry)))
  in
  let granted =
    match seed.kind with
    | Callable.Pred ->
        List.map seed.inferred ~f:(fun (head, _) ->
            (head, List.map (seed.formals @ seed.returns) ~f:Expr.from_var_decl))
    | _ -> seed.granted
  in
  let grants, guarded_grants =
    List.partition_tf granted ~f:(fun grant ->
        Poly.(seed.kind = Callable.Pred)
        || List.exists requires ~f:(fun entry -> covers entry grant)
        || List.is_empty omitted)
  in
  let guard ~cases ((head, _) as grant) =
    let covered =
      List.exists requires ~f:(fun entry -> covers entry grant) || List.is_empty omitted
    in
    let conditions =
      if covered then []
      else
        List.map omitted ~f:(fun (other, _) ->
            {
              NamespaceContract.left = [ (head, []) ];
              right = [ (other, []) ];
              loc = QualIdent.to_loc (Callable.mask_head_name head);
              instances = None;
            })
    in
    { NamespaceContract.grants = [ grant ]; conditions; cases }
  in
  let guarded_grants =
    List.map guarded_grants ~f:(guard ~cases:[])
    @
    match seed.kind with
    | Callable.Pred -> []
    | _ -> List.map seed.guarded ~f:(fun (cases, grant) -> guard ~cases grant)
  in
  {
    NamespaceContract.kind = seed.kind;
    NamespaceContract.formals = seed.formals;
    returns = seed.returns;
    requires;
    grants;
    exact_grants = [];
    guarded_grants;
    separation = [];
  }

let inherit_summary seed origin summary =
  let open Rewriter.Syntax in
  let requalify = QualIdent.requalify origin.NamespaceOrigins.substitution in
  let* summary =
    NamespaceContract.map_state_callable_summary
      ~name:(fun name -> Rewriter.return (requalify name))
      ~expr:(Rewriter.Expr.rewrite_qual_idents ~f:requalify)
      ~typ:(Rewriter.Type.rewrite_qual_idents ~f:requalify)
      summary
  in
  let pairs =
    match
      List.zip
        (summary.NamespaceContract.formals @ summary.returns)
        (seed.formals @ seed.returns)
    with
    | Ok pairs -> pairs
    | Unequal_lengths ->
        Util.Error.internal_error
          (QualIdent.to_loc origin.name)
          "Inherited mask contracts have different binder arities"
  in
  let renaming = Expr.formal_renaming pairs in
  let summary =
    NamespaceContract.map_callable_summary ~name:Fn.id ~typ:Fn.id
      ~expr:(fun expression -> Expr.alpha_renaming expression renaming)
      summary
  in
  Rewriter.return { summary with formals = seed.formals; returns = seed.returns }

(** Predicate contracts retain symbolic resource identities; bodies supply only needs
    bounds. *)
let freeze_predicates ~equations ~seeds imported =
  let open Rewriter.Syntax in
  let rec cyclic seen name =
    if Set.mem seen name then true
    else
      match Map.find seeds name with
      | Some { forwarding = Some origin; _ } -> cyclic (Set.add seen name) origin.name
      | Some { forwarding = None; _ } | None -> false
  in
  let rec freeze completed name =
    match Map.find completed name with
    | Some summary -> Rewriter.return (completed, summary)
    | None ->
        let seed = Map.find_exn seeds name in
        let* completed, summary =
          match seed.forwarding with
          | Some origin when not (cyclic (Set.empty (module QualIdent)) name) ->
              let* completed, parent = freeze completed origin.name in
              let+ summary =
                Rewriter.in_scope_of name (inherit_summary seed origin parent)
              in
              (completed, summary)
          | Some _ | None -> Rewriter.return (completed, summarize equations seed)
        in
        Rewriter.return (Map.set completed ~key:name ~data:summary, summary)
  in
  Rewriter.List.fold_left (Map.to_alist seeds) ~init:imported
    ~f:(fun completed (name, seed) ->
      match seed.kind with
      | Callable.Pred ->
          let+ completed, _ = freeze completed name in
          completed
      | _ -> Rewriter.return completed)

(** Resolve declaration budgets before substituting their implementation resources. *)
let freeze_budgets ~equations ~seeds ~profile imported =
  let open Rewriter.Syntax in
  let rec freeze path completed name =
    match Map.find completed name with
    | Some summary -> Rewriter.return (completed, summary)
    | None ->
        if Set.mem path name then
          Util.Error.internal_error (QualIdent.to_loc name)
            "Cyclic inherited mask contract";
        let path = Set.add path name in
        let seed =
          match Map.find seeds name with
          | Some seed -> seed
          | None ->
              Util.Error.internal_error (QualIdent.to_loc name)
                ("Missing declaration for inherited mask contract "
               ^ QualIdent.to_string name)
        in
        let* completed, summary =
          match seed.origin with
          | None ->
              let+ summary = profile seed (summarize equations seed) in
              (completed, summary)
          | Some origin ->
              let* completed, parent = freeze path completed origin.name in
              let+ summary =
                Rewriter.in_scope_of name (inherit_summary seed origin parent)
              in
              (completed, summary)
        in
        Rewriter.return (Map.set completed ~key:name ~data:summary, summary)
  in
  let imported =
    Map.filter_keys imported ~f:(fun name ->
        match Map.find seeds name with
        | Some { kind = Callable.Pred; _ } | None -> true
        | Some _ -> false)
  in
  Rewriter.List.fold_left (Map.keys seeds) ~init:imported ~f:(fun completed name ->
      let+ completed, _ = freeze (Set.empty (module QualIdent)) completed name in
      completed)

let grant_profile context (seed : callable_seed)
    (summary : NamespaceContract.callable_summary) =
  let open Rewriter.Syntax in
  match seed.kind with
  | Callable.Func | Pred | Invariant -> Rewriter.return summary
  | Proc | Lemma ->
      let* exposure =
        NamespaceEntailment.exposure context ~supplied:summary.requires seed.inferred
      in
      let* unconditional =
        NamespaceEntailment.normalize_predicates context seed.granted
      in
      let* guarded =
        Rewriter.List.map seed.guarded ~f:(fun (cases, grant) ->
            let+ grants = NamespaceEntailment.normalize_predicates context [ grant ] in
            List.map grants ~f:(fun grant -> (cases, grant)))
      in
      let candidates =
        List.map unconditional ~f:(fun grant -> ([], grant)) @ List.concat guarded
      in
      let* profiles =
        Rewriter.List.map candidates ~f:(fun (cases, ((head, args) as grant)) ->
            let loc = QualIdent.to_loc (Callable.mask_head_name head) in
            let supplied =
              NamespaceEntailment.covered_regions context ~by:summary.requires [ grant ]
            in
            let* regional =
              if supplied then Rewriter.return (Some [])
              else
                NamespaceEntailment.grant_conditions ~exact:false ~loc context ~exposure
                  grant
            in
            let* exact =
              match head with
              | Callable.MaskHead.Dependencies _ -> Rewriter.return false
              | Invariant name ->
                  let full =
                    Option.exists (NamespaceRegions.declaration context.regions name)
                      ~f:(fun decl -> List.length args = List.length decl.formals)
                  in
                  if not full then Rewriter.return false
                  else if supplied then Rewriter.return true
                  else
                    let+ conditions =
                      NamespaceEntailment.grant_conditions ~exact:true ~loc context
                        ~exposure grant
                    in
                    Option.exists conditions ~f:List.is_empty
            in
            let conditions =
              match regional with
              | Some conditions -> conditions
              | None ->
                  List.map exposure ~f:(fun (other, _) ->
                      NamespaceContract.
                        {
                          left = [ (head, []) ];
                          right = [ (other, []) ];
                          loc;
                          instances = None;
                        })
            in
            Rewriter.return (cases, grant, regional, exact, conditions))
      in
      (* A grant that holds only in some cases stays guarded by them. *)
      let unconditional (cases, _, regional, _, _) =
        List.is_empty cases && Option.exists regional ~f:List.is_empty
      in
      let grants =
        List.filter_map profiles ~f:(fun ((_, grant, _, _, _) as profile) ->
            Option.some_if (unconditional profile) grant)
      in
      let exact_grants =
        List.filter_map profiles ~f:(fun (cases, grant, _, exact, _) ->
            Option.some_if (exact && List.is_empty cases) grant)
      in
      let guarded_grants =
        List.filter_map profiles ~f:(fun ((cases, grant, _, _, conditions) as profile) ->
            if unconditional profile then None
            else Some NamespaceContract.{ grants = [ grant ]; conditions; cases })
      in
      Rewriter.return { summary with grants; exact_grants; guarded_grants }

(* The mask a call needs: the callee's budget, as a procedure without [opens] keeps only
   the invariants its precondition names, in the names of the instance called and in terms
   of the call's arguments. *)
let call_needs ~equations (state : collection) callables (original, subst, args) =
  let open Rewriter.Syntax in
  let budget =
    match Map.find state.seeds original with
    | Some seed ->
        (* A budget derived from preconditions is what [summarize] makes of it. *)
        let required =
          match seed.opens with
          | Some _ -> seed.required
          | None ->
              NamespaceEquations.expand_required equations seed.required
              |> List.filter ~f:(fun (head, _) -> Callable.is_invariant_head head)
        in
        Some (required, seed.formals)
    | None ->
        Option.map (Map.find callables original) ~f:(fun summary ->
            (summary.NamespaceContract.requires, summary.formals))
  in
  match budget with
  | None -> Rewriter.return []
  | Some (required, formals) ->
      let requalify = QualIdent.requalify subst in
      let+ required =
        Rewriter.List.map required ~f:(fun (head, entry_args) ->
            let+ entry_args =
              Rewriter.List.map entry_args
                ~f:(Rewriter.Expr.rewrite_qual_idents ~f:requalify)
            in
            (Callable.map_mask_head head ~f:requalify, entry_args))
      in
      NamespaceEquations.instantiate_given formals args required

(** The default of the mask member [name], with parameters [member_formals]: what the
    bodies of the callables whose budgets name it unfold and call, expressed in its
    parameters. An argument that is no parameter of the callable truncates the entry; a
    member applied to other than distinct parameters keeps only the arguments it can
    rename. An occurrence of the member at its own parameters adds nothing, and one at
    other arguments makes the default independent of them. *)
let mask_default ~equations (state : collection) callables ~name ~member_formals =
  let open Rewriter.Syntax in
  let member_vars =
    List.map member_formals ~f:(fun formal -> QualIdent.from_ident formal.Type.var_name)
  in
  let+ contributions =
    Rewriter.List.map (Map.data state.seeds) ~f:(fun seed ->
        let applications =
          List.filter_map (Option.value seed.opens ~default:[]) ~f:(fun (head, args) ->
              match head with
              | Callable.MaskHead.Dependencies member when QualIdent.equal member name ->
                  Some args
              | _ -> None)
        in
        if List.is_empty applications then Rewriter.return []
        else
          let+ calls =
            Rewriter.List.map seed.calls ~f:(call_needs ~equations state callables)
          in
          (* What the callable's other entries already give is no part of the member. *)
          let declared =
            List.filter (Option.value seed.opens ~default:[]) ~f:(fun (head, _) ->
                match head with
                | Callable.MaskHead.Dependencies member ->
                    not (QualIdent.equal member name)
                | Invariant _ -> true)
          in
          let declared =
            declared @ NamespaceEquations.expand_required equations declared
          in
          let declares (head, args) =
            List.exists declared ~f:(fun (other, other_args) ->
                Callable.equal_mask_head head other
                && List.equal Expr.alpha_equal args other_args)
          in
          let given need =
            declares need
            || List.for_all
                 (NamespaceEquations.expand_required equations [ need ])
                 ~f:declares
          in
          let needs =
            List.map
              (seed.openings @ List.concat calls)
              ~f:(fun (head, args) ->
                ( head,
                  Masks.truncate_to_formal_expressible (formal_names seed.formals) args ))
            |> List.filter ~f:(fun need -> not (given need))
          in
          List.concat_map applications ~f:(fun args ->
              (* The callable's variables the application passes once, by the member's
                 parameter they stand for. *)
              let pairs =
                List.zip_exn
                  (List.take args (List.length member_formals))
                  (List.take member_formals (List.length args))
                |> List.filter_map ~f:(fun (arg, member) ->
                    match arg with
                    | Expr.App (Var variable, [], _) when QualIdent.is_local variable ->
                        Some (variable, Expr.from_var_decl member)
                    | _ -> None)
              in
              let renaming =
                List.filter pairs ~f:(fun (variable, _) ->
                    List.count pairs ~f:(fun (other, _) -> QualIdent.equal other variable)
                    = 1)
                |> Map.of_alist_exn (module QualIdent)
              in
              let expressible =
                Map.keys renaming
                |> List.map ~f:QualIdent.unqualify
                |> Set.of_list (module Ident)
              in
              List.map needs ~f:(fun (head, args) ->
                  let args = Masks.truncate_to_formal_expressible expressible args in
                  (head, List.map args ~f:(fun arg -> Expr.alpha_renaming arg renaming)))))
  in
  let needs = List.concat contributions in
  let own, others =
    List.partition_tf needs ~f:(fun (head, _) ->
        match head with
        | Callable.MaskHead.Dependencies member -> QualIdent.equal member name
        | Invariant _ -> false)
  in
  let at_own_parameters args =
    match
      List.for_all2 args member_vars ~f:(fun arg member ->
          match arg with
          | Expr.App (Var variable, [], _) -> QualIdent.equal variable member
          | _ -> false)
    with
    | Ok equal -> equal
    | Unequal_lengths -> false
  in
  if List.for_all own ~f:(fun (_, args) -> at_own_parameters args) then
    Callable.mask_canon others
  else Callable.mask_canon (List.map others ~f:(fun (head, _) -> (head, [])))

let infer ?(namespaces = []) ?(callables = []) program =
  let open Rewriter.Syntax in
  let init : collection =
    {
      namespaces =
        Map.of_alist_exn
          (module QualIdent)
          (List.map namespaces ~f:(fun declaration ->
               (declaration.NamespaceContract.name, declaration)));
      seeds = Map.empty (module QualIdent);
      body_references = Set.empty (module QualIdent);
      defaulted = Set.empty (module QualIdent);
    }
  in
  let* state =
    Rewriter.eval_with_user_state ~init
      (let* _ = Rewriter.Module.rec_rewrite_symbols ~f:allocate program in
       let* _ = Rewriter.Module.rec_rewrite_symbols ~f:collect program in
       Rewriter.current_user_state)
  in
  let imported_callables = Map.of_alist_exn (module QualIdent) callables in
  (* Defaults expand callees' budgets, starting with the members they define still
     abstract; a default that another one names settles over the rounds. *)
  let defaults state =
    let* equations =
      let+ namespaces = complete_namespaces state imported_callables in
      NamespaceEquations.solve (Map.data namespaces)
    in
    Rewriter.List.fold_left (Set.to_list state.defaulted) ~init:state
      ~f:(fun (next : collection) name ->
        let declaration = Map.find_exn next.namespaces name in
        let+ default =
          mask_default ~equations state imported_callables ~name
            ~member_formals:declaration.NamespaceContract.formals
        in
        {
          next with
          namespaces =
            Map.set next.namespaces ~key:name
              ~data:{ declaration with definition = Defined default };
        })
  in
  let rec settle (state : collection) rounds =
    let* next = defaults state in
    if
      rounds = 0
      || Map.equal
           (fun left right -> NamespaceContract.compare_namespace_decl left right = 0)
           state.namespaces next.namespaces
    then Rewriter.return next
    else settle next (rounds - 1)
  in
  let* state =
    if Set.is_empty state.defaulted then Rewriter.return state
    else settle state (Set.length state.defaulted)
  in
  let* namespaces = complete_namespaces state imported_callables in
  let regions =
    match NamespaceRegions.create (Map.data namespaces) with
    | Ok regions -> regions
    | Error error -> Util.Error.type_error error.loc error.message
  in
  let* () =
    NamespaceRegionValidation.validate ~regions ~namespaces:(Map.data namespaces) program
  in
  let equations = NamespaceEquations.solve (Map.data namespaces) in
  let imported =
    Map.of_alist_exn (module QualIdent) callables
    |> Map.filter_keys ~f:(fun name -> not (Map.mem state.seeds name))
  in
  let* predicates = freeze_predicates ~equations ~seeds:state.seeds imported in
  let* resource_context =
    NamespaceEntailment.create ~callables:(Map.to_alist predicates) (Map.data namespaces)
  in
  let* seeds =
    Rewriter.List.map (Map.to_alist state.seeds) ~f:(fun (name, seed) ->
        match seed.kind with
        | Callable.Pred -> Rewriter.return (name, seed)
        | _ ->
            let* required =
              NamespaceEntailment.normalize_predicates resource_context seed.required
            in
            let* inferred =
              NamespaceEntailment.normalize_predicates resource_context seed.inferred
            in
            let* granted =
              NamespaceEntailment.normalize_predicates resource_context seed.granted
            in
            let+ guarded =
              Rewriter.List.map seed.guarded ~f:(fun (cases, grant) ->
                  let+ grants =
                    NamespaceEntailment.normalize_predicates resource_context [ grant ]
                  in
                  List.map grants ~f:(fun grant -> (cases, grant)))
            in
            ( name,
              { seed with required; inferred; granted; guarded = List.concat guarded } ))
  in
  let* callables =
    freeze_budgets ~equations
      ~profile:(grant_profile resource_context)
      ~seeds:(Map.of_alist_exn (module QualIdent) seeds)
      predicates
  in
  let* callables =
    Rewriter.List.map (Map.to_alist callables) ~f:(fun (name, summary) ->
        let+ requires =
          NamespaceEntailment.normalize_predicates resource_context
            summary.NamespaceContract.requires
        in
        (name, { summary with NamespaceContract.requires }))
  in
  let callables = Map.of_alist_exn (module QualIdent) callables in
  let+ entailment =
    NamespaceEntailment.create ~callables:(Map.to_alist callables) (Map.data namespaces)
  in
  { namespaces; equations; entailment; regions; callables }

(* Imported equations can expose aliases only after expansion. *)
let normalize_required draft mask =
  NamespaceEquations.normalize_required
    ~resolve:(NamespaceEntailment.normalize_predicates draft.entailment)
    draft.equations mask

(** Reify only summary metadata; callable bodies are never needed at a call site. *)
let find_callable ?(normalize = true) draft name =
  let open Rewriter.Syntax in
  let* _, symbol = Rewriter.resolve_and_find name in
  let original = Rewriter.Symbol.orig_qid symbol in
  match Map.find draft.callables original with
  | None -> Rewriter.return None
  | Some summary ->
      let requalify = QualIdent.requalify (Rewriter.Symbol.subst symbol) in
      let* summary =
        NamespaceContract.map_state_callable_summary
          ~name:(fun name -> Rewriter.return (requalify name))
          ~expr:(Rewriter.Expr.rewrite_qual_idents ~f:requalify)
          ~typ:(Rewriter.Type.rewrite_qual_idents ~f:requalify)
          summary
      in
      let* requires =
        if normalize then normalize_required draft summary.requires
        else Rewriter.return summary.requires
      in
      let* exact_grants = NamespaceEntailment.canonical_mask summary.exact_grants in
      let exact_grants =
        NamespaceEntailment.resolve_namespaces draft.entailment exact_grants
      in
      let* grants = NamespaceEntailment.canonical_mask summary.grants in
      let grants = NamespaceEntailment.resolve_namespaces draft.entailment grants in
      let* separation =
        Rewriter.List.map summary.separation ~f:(fun requirement ->
            let* left = Masks.resolve_mask requirement.NamespaceContract.left in
            let* right = Masks.resolve_mask requirement.right in
            let+ instances =
              match requirement.instances with
              | None -> Rewriter.return None
              | Some instances ->
                  let* instance_left = Masks.resolve_mask instances.instance_left in
                  let+ instance_right = Masks.resolve_mask instances.instance_right in
                  Some { instances with instance_left; instance_right }
            in
            { requirement with left; right; instances })
      in
      let* guarded_grants =
        Rewriter.List.map summary.guarded_grants ~f:(fun profile ->
            let+ grants =
              NamespaceEntailment.canonical_mask profile.NamespaceContract.grants
            in
            {
              profile with
              grants = NamespaceEntailment.resolve_namespaces draft.entailment grants;
            })
      in
      let summary =
        {
          summary with
          NamespaceContract.requires;
          grants;
          exact_grants;
          guarded_grants;
          separation;
        }
      in
      let+ grants =
        if List.is_empty summary.guarded_grants then Rewriter.return grants
        else
          let* available =
            NamespaceEntailment.available_grants draft.entailment ~assumptions:[] summary
          in
          Masks.resolve_mask available
      in
      Some
        {
          summary with
          NamespaceContract.grants =
            NamespaceEntailment.resolve_namespaces draft.entailment grants;
        }
