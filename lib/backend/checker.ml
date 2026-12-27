open Smt
open Ast
open Base

(* open Ast *)
(* open Frontend *)
open SmtLibAst
open Util
open CheckerContext
include VerificationMember

type procedure_runner =
  qual_ident -> Callable.t -> Stmt.t -> Diagnostics.MemberStatus.procedure -> unit t

let define_type (fully_qual_name : qual_ident) (typ : Ast.Module.type_def) : unit t =
  let open State.Syntax in
  let* cmd =
    match typ.type_def_expr with
    | None -> State.return @@ Some (SmtLibAst.mk_declare_sort fully_qual_name 0)
    | Some typ_expr -> (
        match typ_expr with
        | App (Data (name, variant_decls), _, _) -> State.return None
        | _ -> State.return @@ Some (SmtLibAst.mk_define_sort fully_qual_name [] typ_expr)
        )
  in

  match cmd with None -> State.return () | Some cmd -> write cmd

let define_datatypes (fully_qual_names_and_typs : (qual_ident * Ast.Module.type_def) list)
    : unit t =
  let open State.Syntax in
  let* adt_defs =
    State.List.map fully_qual_names_and_typs ~f:(fun (fully_qual_name, typ) ->
        match typ.type_def_expr with
        | None -> State.return None
        | Some typ_expr ->
            begin match typ_expr with
            | App (Data (name, variant_decls), _, _) ->
                let+ variant_list =
                  State.List.map variant_decls ~f:(fun v ->
                      let destr_list =
                        List.map v.variant_args ~f:(fun v_d ->
                            let destr_qual_ident =
                              QualIdent.append
                                (QualIdent.pop fully_qual_name)
                                v_d.var_name
                            in
                            (destr_qual_ident, v_d.var_type))
                      in

                      let constr_qual_ident =
                        QualIdent.append (QualIdent.pop fully_qual_name) v.variant_name
                      in

                      State.return (constr_qual_ident, destr_list))
                in

                let adt_def = (fully_qual_name, [], variant_list) in
                Some adt_def
            | _ -> State.return None
            end)
  in

  let adt_defs = List.filter_opt adt_defs in

  let cmd =
    match adt_defs with
    | [] -> assert false
    | [ adt_def ] -> SmtLibAst.mk_declare_datatype adt_def
    | _ -> SmtLibAst.mk_declare_datatypes adt_defs
  in

  let* _ = write cmd in

  State.return ()

(* A recursive call in a definition must not trigger another unfolding. Group
   only body references: contracts and auto lemmas can join unrelated functions. *)
let limited_functions symbols =
  let module Graph = Dependencies.Graph in
  let bodies =
    List.filter_map symbols ~f:(function
      | ( name,
          Module.CallDef
            {
              call_decl = { call_decl_kind = Func; _ };
              call_def = FuncDef { func_body = Some body };
            } ) ->
          Some (name, body)
      | _ -> None)
  in
  let names = Set.of_list (module QualIdent) (List.map bodies ~f:fst) in
  let graph =
    List.fold bodies ~init:Graph.empty ~f:(fun graph (name, body) ->
        Graph.add_edges graph name (Set.inter names (Expr.symbols body)))
  in
  let limited name =
    let base = QualIdent.unqualify name in
    QualIdent.make (QualIdent.path name)
      (Ident.with_name base (Ident.name base ^ "$limited"))
  in
  List.fold (Graph.topsort graph)
    ~init:(Map.empty (module QualIdent))
    ~f:(fun groups -> function
      | [ f ] when not (Set.mem (Graph.succs graph f) f) -> groups
      | group ->
          let subst =
            Map.of_alist_exn
              (module QualIdent)
              (List.map group ~f:(fun name -> (name, limited name)))
          in
          List.fold group ~init:groups ~f:(fun groups name ->
              Map.set groups ~key:name ~data:subst))

let check_callable ~check_procedure ~limited (fully_qual_name : qual_ident)
    (callable : Ast.Callable.t) : unit t =
  let open State.Syntax in
  let call_decl = callable.call_decl in

  match callable.call_def with
  | FuncDef { func_body = None } -> (
      if Poly.(call_decl.call_decl_kind = Pred || call_decl.call_decl_kind = Invariant)
      then State.return ()
      else
        let ret_tuple =
          Expr.mk_tuple
            (List.map call_decl.call_decl_returns ~f:(fun arg -> Expr.from_var_decl arg))
        in

        let alpha_renaming_map =
          let fn_call_expr =
            Expr.mk_app ~typ:(Expr.to_type ret_tuple) (Var fully_qual_name)
              (List.map call_decl.call_decl_formals ~f:(fun arg -> Expr.from_var_decl arg))
          in

          if List.length call_decl.call_decl_returns = 1 then
            Map.singleton
              (module QualIdent)
              (QualIdent.from_ident (List.hd_exn call_decl.call_decl_returns).var_name)
              fn_call_expr
          else
            List.foldi call_decl.call_decl_returns
              ~init:(Map.empty (module QualIdent))
              ~f:(fun i acc arg ->
                Map.set acc
                  ~key:(QualIdent.from_ident arg.var_name)
                  ~data:
                    (if Int.(List.length call_decl.call_decl_returns = 1) then
                       fn_call_expr
                     else Expr.mk_tuple_lookup fn_call_expr i))
        in

        let post_cond_expr =
          Expr.mk_binder Forall call_decl.call_decl_formals
            ~trigs:
              [
                [
                  Expr.mk_app ~typ:Ast.Type.bot (Var fully_qual_name)
                    (List.map call_decl.call_decl_formals ~f:(fun arg ->
                         Expr.from_var_decl arg));
                ];
              ]
            (Expr.mk_impl
               (Expr.mk_and
                  (List.map call_decl.call_decl_precond ~f:(fun pre ->
                       Expr.alpha_renaming pre.spec_form alpha_renaming_map)))
               (Expr.mk_and
                  (List.map call_decl.call_decl_postcond ~f:(fun post ->
                       Expr.alpha_renaming post.spec_form alpha_renaming_map))))
        in

        match call_decl.call_decl_postcond with
        | [] -> State.return ()
        | _ -> assume_expr post_cond_expr)
  | FuncDef { func_body = Some expr } -> (
      match call_decl.call_decl_kind with
      | Pred | Invariant -> State.return ()
      | _ ->
          let define axiom =
            if Callable.is_opaque call_decl then
              map_state ~f:(fun ctx ->
                  {
                    ctx with
                    opaque_definitions =
                      Map.add_multi ctx.opaque_definitions ~key:fully_qual_name
                        ~data:axiom;
                  })
            else assume_expr axiom
          in
          let* expr =
            match Map.find limited fully_qual_name with
            | None ->
                let+ () =
                  map_state ~f:(fun ctx ->
                      {
                        ctx with
                        literal_rules =
                          LiteralUnfolding.register_definition ctx.literal_rules
                            fully_qual_name call_decl expr;
                      })
                in
                expr
            | Some subst ->
                let app name =
                  Expr.mk_app ~typ:(Expr.to_type expr) (Var name)
                    (List.map call_decl.call_decl_formals ~f:Expr.from_var_decl)
                in
                let full = app fully_qual_name in
                let limited_name = Map.find_exn subst fully_qual_name in
                let restricted = app limited_name in
                (* Only an independently occurring full application activates the link. *)
                let* () =
                  define
                    (Expr.mk_binder Forall call_decl.call_decl_formals ~trigs:[ [ full ] ]
                       (Expr.mk_eq full restricted))
                in
                let body = Expr.subst_idents subst expr in
                let+ () =
                  map_state ~f:(fun ctx ->
                      {
                        ctx with
                        limited_functions =
                          (if Callable.is_opaque call_decl then ctx.limited_functions
                           else
                             Map.set ctx.limited_functions ~key:fully_qual_name
                               ~data:limited_name);
                        literal_rules =
                          LiteralUnfolding.register ctx.literal_rules fully_qual_name
                            call_decl restricted body;
                      })
                in
                body
          in
          let spec_expr =
            let extra_validInhale_trigs =
              let qual_ident_suffix = QualIdent.unqualify fully_qual_name in
              let heap_utils_valid_ident = ProgUtils.heap_utils_valid_ident Loc.dummy in
              let heap_utils_valid_inhale_ident =
                ProgUtils.heap_utils_valid_inhale_ident Loc.dummy
              in
              let fully_qual_name_path =
                QualIdent.from_list (QualIdent.path fully_qual_name)
              in

              if Ident.(qual_ident_suffix = heap_utils_valid_inhale_ident) then begin
                Logs.debug (fun m ->
                    m
                      "Checker.check_callable: qual_ident_suffix matched with \
                       heap_utils_valid_inhale_ident: %a"
                      Ident.pr qual_ident_suffix);
                let valid_ident_fully_qual_name =
                  QualIdent.append fully_qual_name_path heap_utils_valid_ident
                in
                [
                  [
                    Expr.mk_app ~typ:Ast.Type.bot (Var valid_ident_fully_qual_name)
                      (List.map call_decl.call_decl_formals ~f:(fun arg ->
                           Expr.from_var_decl arg));
                  ];
                ]
              end
              else
                (* if Ident.(qual_ident_suffix = heap_utils_valid_ident) then begin
                let valid_inhale_ident_fully_qual_name =
                  QualIdent.append fully_qual_name_path heap_utils_valid_inhale_ident
                in [ [
                  Expr.mk_app ~typ:Ast.Type.bot (Var valid_inhale_ident_fully_qual_name)
                      (List.map call_decl.call_decl_formals ~f:(fun arg ->
                           Expr.from_var_decl arg)
                      );
                ] ]
              end else *)
                []
            in

            Expr.mk_binder Forall call_decl.call_decl_formals
              ~trigs:
                ([
                   [
                     Expr.mk_app ~typ:Ast.Type.bot (Var fully_qual_name)
                       (List.map call_decl.call_decl_formals ~f:(fun arg ->
                            Expr.from_var_decl arg));
                   ];
                 ]
                @ extra_validInhale_trigs)
              (Expr.mk_eq
                 (Expr.mk_app ~typ:(Expr.to_type expr) (Var fully_qual_name)
                    (List.map call_decl.call_decl_formals ~f:(fun arg ->
                         Expr.from_var_decl arg)))
                 expr)
          in

          (* The func's contract is checked and assumed by its companion auto lemma
           (see [Elaboration.rewrite_add_func_contract_lemmas]), not here. *)
          define spec_expr)
  | ProcDef proc_def -> (
      match proc_def.proc_body with
      | Some stmt when not (is_free callable.call_decl.call_decl_status) ->
          let proc = procedure fully_qual_name call_decl in
          let* in_focus = in_focus proc in
          let* fingerprint = fingerprint fully_qual_name in
          let* focused = focused_assertion in
          if not in_focus then State.return ()
          else
            begin match fingerprint with
            | Some (_, true) ->
                (* Verified before; its statuses are recorded by [record_cached]. *)
                State.return ()
            | _ ->
                let* context = get_state in
                Diagnostics.check_cancelled context.diagnostics;
                let* () = check_procedure fully_qual_name callable stmt proc in
                let* () =
                  checked proc
                    (List.map (named_assertions stmt) ~f:(fun (spec, name, stmt) ->
                         assertion_result spec name fully_qual_name stmt))
                in
                let* context = get_state in
                if Option.is_none focused && not context.failed then
                  Option.value_map fingerprint ~default:(State.return ())
                    ~f:(fun (fingerprint, _) -> use_fingerprint fingerprint)
                else State.return ()
            end
      | _ ->
          Logs.debug (fun m ->
              m "Skipping %b" (is_free callable.call_decl.call_decl_status));
          State.return ())

let is_auto_lemma = Dependencies.is_auto_lemma

(** Assumes the contract of the auto lemma [callable]. *)
let assume_auto_lemma (fully_qual_name : qual_ident) (callable : Ast.Callable.t) : unit t
    =
  let open State.Syntax in
  let call_decl = callable.call_decl in
  let* _ =
    write_comment (Stdlib.Format.asprintf "Auto lemma: %a" QualIdent.pr fully_qual_name)
  in
  let under_precond postcond =
    match call_decl.call_decl_precond with
    | [] -> postcond
    | precond ->
        Expr.mk_impl
          (Expr.mk_and (List.map precond ~f:(fun spec -> spec.spec_form)))
          postcond
  in
  let quantified ?trigs postconds =
    Expr.mk_binder ~loc:call_decl.call_decl_loc ?trigs Forall call_decl.call_decl_formals
      (under_precond
         (Expr.mk_and (List.map postconds ~f:(fun spec -> spec.Stmt.spec_form))))
  in
  (* A postcondition with triggers is quantified on its own, with its triggers. *)
  let triggered, untriggered =
    List.partition_tf call_decl.call_decl_postcond ~f:(fun spec ->
        not (List.is_empty spec.Stmt.spec_trigs))
  in
  let axioms =
    (if List.is_empty untriggered then [] else [ quantified untriggered ])
    @ List.map triggered ~f:(fun spec -> quantified ~trigs:spec.spec_trigs [ spec ])
  in
  State.List.iter axioms ~f:(assume_expr ~copy_pointwise:true)

(** Whether the function [qual_name] is emitted as a macro (`define-fun`) rather than as a
    declared function with a defining axiom: it is declared `inline`. The marker is a
    hint, ignored for a function that is recursive. *)
let is_macro (g : Dependencies.Graph.t) (qual_name : qual_ident)
    (callable : Ast.Callable.t) : bool =
  match callable with
  | {
   call_def = FuncDef { func_body = Some _ };
   call_decl =
     { call_decl_kind = Func; call_decl_is_inline = true; call_decl_returns = [ _ ]; _ };
  } ->
      not
        (Set.mem
           (Dependencies.Graph.reachable g (Dependencies.Graph.succs g qual_name))
           qual_name)
  | _ -> false

(** Reifies a symbol and expands type aliases introduced by instantiation. *)
let reify (tbl : SymbolTbl.t) (qual_name : qual_ident) : Module.symbol =
  let open Rewriter.Syntax in
  let normalize_definition = function
    | Type.App (Data _, _, _) as tp ->
        Rewriter.Type.descend ~f:!Rewriter.expand_type_expr_ref tp
    | tp -> !Rewriter.expand_type_expr_ref tp
  in
  let reify_symbol =
    let* symbol = Rewriter.find_and_reify qual_name in
    match symbol with
    | Module.TypeDef typ ->
        let identity = SymbolTbl.identity ~preserve_abstract_owners:true qual_name tbl in
        if QualIdent.equal identity qual_name then
          let+ type_def_expr =
            Rewriter.Option.map typ.type_def_expr ~f:normalize_definition
          in
          Module.TypeDef { typ with type_def_expr }
        else
          (* A transparent alias keeps its target's sort, including for data types. *)
          let+ target_type = normalize_definition (Type.mk_var identity) in
          Module.TypeDef { typ with type_def_expr = Some target_type }
    | _ -> Rewriter.return symbol
  in
  let tbl1 = SymbolTbl.goto qual_name tbl in
  snd (Rewriter.eval ~update:false reify_symbol tbl1)

(** Records the statuses of the obligation [qual_name], verified before with the
    [fingerprint], and of its named assertions, without checking it. *)
let record_cached tbl qual_name fingerprint : unit t =
  let open State.Syntax in
  match reify tbl qual_name with
  | Module.CallDef { call_def = ProcDef { proc_body = Some stmt }; call_decl } ->
      let* in_focus = in_focus (procedure qual_name call_decl) in
      let* focused = focused_assertion in
      if not in_focus then State.return ()
      else
        let* () =
          if Option.is_none focused then
            record_result (procedure qual_name call_decl) Cached
          else State.return ()
        in
        let* () =
          State.List.iter (named_assertions stmt) ~f:(fun (spec, name, stmt) ->
              if Option.for_all focused ~f:(String.equal name) then
                record_result (assertion_result spec name qual_name stmt) Cached
              else State.return ())
        in
        use_fingerprint fingerprint
  | _ -> State.return ()

(** The status records of the obligation [qual_name] and of its named assertions, if it is
    checked. *)
let scheduled tbl qual_name : Diagnostics.MemberStatus.procedure list t =
  let open State.Syntax in
  match reify tbl qual_name with
  | Module.CallDef { call_def = ProcDef { proc_body = Some stmt }; call_decl }
    when not (is_free call_decl.call_decl_status) ->
      let* in_focus = in_focus (procedure qual_name call_decl) in
      let+ focused = focused_assertion in
      if not in_focus then []
      else
        (if Option.is_none focused then [ procedure qual_name call_decl ] else [])
        @ List.filter_map (named_assertions stmt) ~f:(fun (spec, name, stmt) ->
            Option.some_if
              (Option.for_all focused ~f:(String.equal name))
              (assertion_result spec name qual_name stmt))
  | _ -> State.return []

(** Declares and checks a single SCC ([dep], as returned by [Dependencies.analyze]) at
    whatever scope is currently open -- the caller ([check_members]) is responsible for
    getting that scope right first. Function symbols get their [declare-fun] before
    anything in the group is checked (so mutually-recursive references resolve), likewise
    datatypes before their constructors/destructors are used; both match [check_member]'s
    own needs. *)
let declare_and_check_dep ~check_procedure (tbl : SymbolTbl.t) (g : Dependencies.Graph.t)
    (dep : QualIdent.t list) : unit t =
  let open Rewriter.Syntax in
  let declare_fn (fully_qual_name : qual_ident) (sym : Module.symbol) : unit t =
    match sym with
    | CallDef c ->
        begin match c.call_def with
        | FuncDef _ ->
            let call_decl = c.call_decl in
            let cmd =
              SmtLibAst.mk_declare_fun ~loc:call_decl.call_decl_loc fully_qual_name
                (List.map call_decl.call_decl_formals ~f:(fun arg -> arg.var_type))
                (Ast.Type.mk_prod call_decl.call_decl_loc
                   (List.map call_decl.call_decl_returns ~f:(fun arg -> arg.var_type)))
            in
            write cmd
        | ProcDef _ -> assert false
        end
    | _ -> assert false
  in

  let dep_sym = List.map dep ~f:(fun qual_name -> (qual_name, reify tbl qual_name)) in

  let macros =
    List.filter_map dep_sym ~f:(function
      | qual_name, Module.CallDef callable when is_macro g qual_name callable ->
          Some (qual_name, callable)
      | _ -> None)
  in
  let is_macro_name qual_name =
    List.exists macros ~f:(fun (q, _) -> QualIdent.equal q qual_name)
  in

  let dep_sym_fn =
    List.filter dep_sym ~f:(function
      | qual_name, Module.CallDef { call_def = FuncDef _; _ } ->
          not (is_macro_name qual_name)
      | _ -> false)
  in

  let limited = limited_functions dep_sym_fn in
  let check_member qual_name symbol =
    (* Logs.info (fun m -> m "Checking: %a" QualIdent.pr qual_name); *)
    match symbol with
    | Module.CallDef callable ->
        check_callable ~check_procedure ~limited qual_name callable
    | TypeDef typ -> define_type qual_name typ
    | VarDef var_def -> (
        let* _ = write (mk_declare_const qual_name var_def.var_decl.var_type) in
        match var_def.var_init with
        | None -> Rewriter.return ()
        | Some expr ->
            assume_expr
              (Expr.mk_eq (Expr.mk_app ~typ:(Expr.to_type expr) (Var qual_name) []) expr))
    (* A constructor/destructor is declared as part of its own datatype's
         `declare-datatypes`, above in [data_types] -- see [Dependencies.analyze]'s
         [ConstrDef]/[DestrDef] cases, which point a reference to one at that
         datatype so it's discovered even when nothing else names the type. Nothing
         further to do for the constructor/destructor symbol itself here. *)
    | ConstrDef _ | DestrDef _ -> Rewriter.return ()
    (* Resource families are metadata for the procedure runner. *)
    | FieldDef _ -> Rewriter.return ()
    (* A mask member has no logical meaning; masks are checked before lowering. *)
    | MaskDef _ -> Rewriter.return ()
    | _ ->
        Error.unsupported_error Loc.dummy
          ("Unsupported symbol: " ^ Symbol.to_string symbol)
  in

  let* _ =
    State.List.iter dep_sym_fn ~f:(fun (qual_name, sym) ->
        with_owners [ qual_name ]
          (let* () = declare_fn qual_name sym in
           match Map.find limited qual_name with
           | None -> State.return ()
           | Some subst -> declare_fn (Map.find_exn subst qual_name) sym))
  in

  let data_types =
    List.filter_map dep_sym ~f:(function
      | ( qual_ident,
          Module.TypeDef ({ type_def_expr = Some (App (Data _, _, _)); _ } as typ_def) )
        ->
          Some (qual_ident, typ_def)
      | _ -> None)
  in

  let* _ =
    if List.is_empty data_types then Rewriter.return ()
    else
      let+ _ = with_owners (List.map data_types ~f:fst) (define_datatypes data_types) in
      ()
  in

  (* Macros of the same component are defined after those their bodies use, which is
     possible as none of them is recursive. *)
  let rec define_macros defined pending =
    match
      List.partition_tf pending ~f:(fun (qual_name, _) ->
          Set.for_all (Dependencies.Graph.succs g qual_name) ~f:(fun q ->
              Set.mem defined q || not (is_macro_name q)))
    with
    | [], [] -> Rewriter.return ()
    | [], _ :: _ -> Error.internal_error Loc.dummy "Checker: cyclic macro definitions"
    | ready, pending ->
        let* _ =
          State.List.iter ready ~f:(fun (qual_name, (callable : Ast.Callable.t)) ->
              with_owners [ qual_name ]
              @@
              match (callable.call_def, callable.call_decl.call_decl_returns) with
              | FuncDef { func_body = Some body }, [ ret ] ->
                  let* () =
                    map_state ~f:(fun ctx ->
                        {
                          ctx with
                          literal_rules =
                            LiteralUnfolding.register_macro ctx.literal_rules qual_name
                              callable.call_decl body;
                        })
                  in
                  write
                    (SmtLibAst.mk_define_fun ~loc:callable.call_decl.call_decl_loc
                       qual_name
                       (List.map callable.call_decl.call_decl_formals ~f:(fun arg ->
                            (QualIdent.from_ident arg.var_name, arg.var_type)))
                       ret.var_type body)
              | _ -> Error.internal_error Loc.dummy "Checker: macro without body")
        in
        define_macros
          (List.fold ready ~init:defined ~f:(fun acc (q, _) -> Set.add acc q))
          pending
  in
  let* _ = define_macros (Set.empty (module QualIdent)) macros in

  (* An auto lemma is assumed only once every member of the SCC that its proof depends on
     has been checked, so that no proof can rely on its own conclusion. *)
  let members = Set.of_list (module QualIdent) dep in
  let proof_deps qid =
    let rec reach seen = function
      | [] -> seen
      | v :: todo ->
          let next =
            Set.filter (Dependencies.Graph.succs g v) ~f:(fun w ->
                Set.mem members w && not (Set.mem seen w))
          in
          reach (Set.union seen next) (Set.to_list next @ todo)
    in
    reach (Set.singleton (module QualIdent) qid) [ qid ]
  in
  let auto_lemmas =
    List.filter_map dep_sym ~f:(function
      | qual_name, Module.CallDef callable when is_auto_lemma callable ->
          Some (qual_name, callable, proof_deps qual_name)
      | _ -> None)
  in
  let assume_ready checked pending =
    let ready, pending =
      List.partition_tf pending ~f:(fun (_, _, deps) -> Set.is_subset deps ~of_:checked)
    in
    let+ _ =
      State.List.iter ready ~f:(fun (qual_name, callable, _) ->
          with_owners [ qual_name ] (assume_auto_lemma qual_name callable))
    in
    pending
  in
  let+ _ =
    State.List.fold_left dep_sym
      ~init:(Set.empty (module QualIdent), auto_lemmas)
      ~f:(fun (checked, pending) (qual_name, sym) ->
        let* _ =
          (* A macro's definition already says everything its axiom would. *)
          if is_macro_name qual_name then Rewriter.return ()
          else with_owners [ qual_name ] (check_member qual_name sym)
        in
        let checked = Set.add checked qual_name in
        let+ pending = assume_ready checked pending in
        (checked, pending))
  in
  ()

(** A tree grouping the SCCs of [placed] by the module-path scope
    [Dependencies.compute_placements] assigned each one, mirroring the nesting those paths
    describe: [own_rev] holds every SCC placed at exactly this node's path (most recently
    added first -- built by prepending, like [child_order_rev], to keep construction
    linear rather than quadratic; both get reversed once, in [walk], on the way out),
    [children] the subtrees for paths one component longer. Two SCCs placed at the same
    path need not be adjacent in [placed]'s (whole-program) topological order -- something
    with a different, unrelated placement can easily fall between them -- so grouping by
    path has to happen explicitly like this rather than by diffing each SCC's path against
    the one before it. *)
module PathTree = struct
  type t = {
    mutable own_rev : QualIdent.t list list;
    children : (Ident.t, t) Hashtbl.t;
    mutable child_order_rev : Ident.t list;
  }

  let create () : t =
    { own_rev = []; children = Hashtbl.create (module Ident); child_order_rev = [] }

  let rec scope (root : t) (path : Ident.t list) : t =
    match path with
    | [] -> root
    | id :: rest ->
        let child =
          match Hashtbl.find root.children id with
          | Some child -> child
          | None ->
              let child = create () in
              Hashtbl.set root.children ~key:id ~data:child;
              root.child_order_rev <- id :: root.child_order_rev;
              child
        in
        scope child rest

  let of_placed (placed : (Ident.t list * QualIdent.t list) list) : t =
    let root = create () in
    List.iter placed ~f:(fun (path, dep) ->
        let node = scope root path in
        node.own_rev <- dep :: node.own_rev);
    root
end

(** Walks the [PathTree] built from [placed], declaring/checking each node's own SCCs (in
    their relative dependency order -- a subsequence of a topological order is itself a
    valid topological order) before descending into its children, each under its own
    nested [push]/[pop]: nothing a node's own SCCs need can live in one of its children (a
    symbol's placement is always an ancestor of everywhere it's used, never a sibling or a
    descendant -- see [Dependencies.compute_placements]), so it's always safe to declare a
    node's own members first and only then open its children's scopes. *)
let check_members ~check_procedure (placed : (Ident.t list * QualIdent.t list) list)
    (g : Dependencies.Graph.t) tbl =
  Logs.debug (fun m ->
      m "Checker.check_members: placed= %a"
        (Util.Print.pr_list_nl (fun ppf (path, dep) ->
             Stdlib.Format.fprintf ppf "@[%a@] : %a"
               (Util.Print.pr_list_comma Ident.pr)
               path
               (Util.Print.pr_list_comma QualIdent.pr)
               dep))
        placed);
  let open Rewriter.Syntax in
  let rec walk (node : PathTree.t) : unit t =
    let* _ =
      State.List.iter (List.rev node.own_rev)
        ~f:(declare_and_check_dep ~check_procedure tbl g)
    in
    State.List.iter (List.rev node.child_order_rev) ~f:(fun id ->
        let child = Hashtbl.find_exn node.children id in
        with_scope
        @@
        let* _ =
          write_comment (Stdlib.Format.asprintf "Checking members in %a" Ident.pr id)
        in
        walk child)
  in
  walk (PathTree.of_placed placed)

let check_module ?extra_dependencies ~(check_procedure : procedure_runner)
    (module_defs : Ast.Module.t list) (lemma_calls : Dependencies.Graph.t)
    (tbl : SymbolTbl.t) (context : context) : context =
  let dependencies, deps_graph, auto_graph, auto_dependencies =
    Dependencies.analyze ?extra_dependencies tbl module_defs lemma_calls
      context.auto_dependencies
  in
  let fingerprints =
    Option.value_map context.fingerprinting ~default:[] ~f:(fun fingerprinting ->
        Fingerprints.compute ~run_key:fingerprinting.run_key
          ~symbol_text:fingerprinting.symbol_text ~reify:(reify tbl) ~deps:deps_graph
          ~auto:auto_graph dependencies)
  in
  if Option.exists context.fingerprinting ~f:(fun fingerprinting -> fingerprinting.report)
  then
    List.iter
      (List.sort fingerprints ~compare:(fun f1 f2 ->
           QualIdent.compare f1.Fingerprints.obligation f2.obligation))
      ~f:(fun { obligation; fingerprint; _ } ->
        Logs.app (fun m -> m "%s %a" fingerprint QualIdent.pr obligation));
  let coverage =
    Fingerprints.coverage ~reify:(reify tbl) ~deps:deps_graph ~auto:auto_graph
      dependencies
  in
  let context =
    {
      context with
      coverage = Map.of_alist_reduce (module QualIdent) coverage ~f:Fn.const;
      bitvectors = BitVectors.obligations ~reify:(reify tbl) coverage;
      fingerprints =
        Map.of_alist_reduce
          (module QualIdent)
          (List.map fingerprints ~f:(fun f -> (f.obligation, f.fingerprint)))
          ~f:Fn.const;
    }
  in
  (* With a cache, only what the obligations left to check can use is declared: the
     symbols their fingerprints cover, and what those depend on. *)
  let dependencies, context =
    match context.cache with
    | None -> (dependencies, context)
    | Some cache ->
        let cached, unchecked =
          List.partition_tf fingerprints ~f:(fun f ->
              VerificationCache.mem cache f.fingerprint)
        in
        let used =
          Dependencies.Graph.reachable
            (Dependencies.Graph.union deps_graph auto_graph)
            (Set.union_list
               (module QualIdent)
               (List.map unchecked ~f:(fun f -> Set.add f.covered f.obligation)))
        in
        let context, () =
          State.eval
            (State.List.iter cached ~f:(fun f ->
                 record_cached tbl f.obligation f.fingerprint))
            context
        in
        ( List.filter dependencies ~f:(fun (_, scc) -> List.exists scc ~f:(Set.mem used)),
          context )
  in
  (* What is left to check, the obligations that are not cached. *)
  let context =
    match context.on_scheduled with
    | None -> context
    | Some on_scheduled ->
        let cached q =
          Option.exists (Map.find context.fingerprints q) ~f:(fun fingerprint ->
              Option.exists context.cache ~f:(fun cache ->
                  VerificationCache.mem cache fingerprint))
        in
        let context, pending =
          State.eval
            (State.List.map
               (List.concat_map dependencies ~f:snd |> List.filter ~f:(Fn.non cached))
               ~f:(scheduled tbl))
            context
        in
        on_scheduled (List.concat pending);
        { context with pending = List.concat pending }
  in

  Logs.debug (fun m ->
      m "Dependencies: %a"
        (Util.Print.pr_list_sep " ]]\n" (fun ppf (path, dep) ->
             Stdlib.Format.fprintf ppf "@[%a@] : %a"
               (Util.Print.pr_list_comma Ident.pr)
               path
               (Util.Print.pr_list_comma QualIdent.pr)
               dep))
        dependencies);

  let context = { context with auto_dependencies } in
  let context, () = set_heap_fields tbl context in
  let context, () = set_sequence_functions tbl context in

  let context, () =
    State.eval (check_members ~check_procedure dependencies deps_graph tbl) context
  in
  Option.iter context.cache ~f:(fun cache ->
      VerificationCache.save cache ~used:context.used_fingerprints);
  if Diagnostics.has_errors context.diagnostics then
    Error.fail_with (Diagnostics.report_errors context.diagnostics)
  else context
