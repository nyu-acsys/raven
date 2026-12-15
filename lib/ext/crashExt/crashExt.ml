(** Crash and recovery reasoning, after Perennial: a procedure's [crashes] clause is the
    condition its resources satisfy wherever a crash can be observed. A procedure without
    one has the crash condition [true]. *)

open Base
open Ast
open Util
open ExtApi

module CrashExt (Cont : Ext) = struct
  include Cont

  type Stmt.contract_ext +=
    | Crashes = CrashPoints.Crashes
    | CrashPart = CrashPoints.CrashPart
    | Lends = CrashPoints.Lends
    | Repays = CrashPoints.Repays
    | CrashProof = CrashPoints.CrashProof

  type Callable.call_modifier +=
    | Recovery = CrashPoints.Recovery
    | DurablePred = CrashPoints.DurablePred

  let call_modifier_to_string = function
    | Recovery -> "recovery"
    | DurablePred -> "durable"
    | modifier -> Cont.call_modifier_to_string modifier

  let call_modifier_is_recognized = function
    | Recovery | DurablePred -> true
    | modifier -> Cont.call_modifier_is_recognized modifier

  let type_check_call_modifier (call_decl : Callable.call_decl)
      (modifier : Callable.call_modifier) =
    match modifier with
    | Recovery ->
        if
          not
            (List.exists call_decl.call_decl_contract_ext ~f:(function
              | Crashes _ -> true
              | _ -> false))
        then
          Error.type_error call_decl.call_decl_loc
            "A recovery procedure needs a crash condition";
        if List.exists call_decl.call_decl_precond ~f:(fun spec -> spec.Stmt.spec_atomic)
        then
          Error.type_error call_decl.call_decl_loc
            "A recovery procedure cannot have an atomic specification";
        Rewriter.return Recovery
    | DurablePred ->
        if not (Poly.equal call_decl.call_decl_kind Pred) then
          Error.type_error call_decl.call_decl_loc
            "Only a predicate can be declared durable";
        Rewriter.return DurablePred
    | _ -> Cont.type_check_call_modifier call_decl modifier

  type Module.field_ext += Durable = CrashPoints.Durable

  type Stmt.stmt_ext +=
    | CrashWith = CrashPoints.CrashWith
    | CrashFrom = CrashPoints.CrashFrom
    | Lend = CrashPoints.Lend
    | Repay = CrashPoints.Repay

  let pr_loan_ref (printers : Stmt.ext_printers) ppf (r : CrashPoints.loan_ref) =
    printers.pr_expr ppf r.instance;
    Option.iter r.key ~f:(Stdlib.Format.fprintf ppf "[%a]" printers.pr_expr)

  let loan_ref_symbols (r : CrashPoints.loan_ref) =
    Set.union_list
      (module QualIdent)
      (List.map (r.instance :: Option.to_list r.key) ~f:Expr.symbols)

  let rewrite_loan_ref ~f (r : CrashPoints.loan_ref) =
    let open Rewriter.Syntax in
    let+ instance = f r.instance and+ key = Rewriter.Option.map r.key ~f in
    { CrashPoints.instance; key }

  let pr_stmt_ext (printers : Stmt.ext_printers) ppf stmt_ext =
    match stmt_ext with
    | CrashWith proof ->
        Stdlib.Format.fprintf ppf "@[<2>crash with %a@]" printers.pr_stmt proof
    | CrashFrom e -> Stdlib.Format.fprintf ppf "@[<2>crash from %a;@]" printers.pr_expr e
    | Lend r -> Stdlib.Format.fprintf ppf "@[<2>lend %a;@]" (pr_loan_ref printers) r
    | Repay r -> Stdlib.Format.fprintf ppf "@[<2>repay %a;@]" (pr_loan_ref printers) r
    | _ -> Cont.pr_stmt_ext printers ppf stmt_ext

  (* The proof runs in a discarded branch: it changes nothing. *)
  let stmt_ext_symbols = function
    | CrashWith _ -> Set.empty (module QualIdent)
    | CrashFrom e -> Expr.symbols e
    | Lend r | Repay r -> loan_ref_symbols r
    | stmt_ext -> Cont.stmt_ext_symbols stmt_ext

  let stmt_ext_local_vars_modified = function
    | CrashWith _ | CrashFrom _ | Lend _ | Repay _ -> []
    | stmt_ext -> Cont.stmt_ext_local_vars_modified stmt_ext

  let stmt_ext_fields_accessed = function
    | CrashWith _ | CrashFrom _ | Lend _ | Repay _ -> []
    | stmt_ext -> Cont.stmt_ext_fields_accessed stmt_ext

  let stmt_ext_is_recognized = function
    | CrashWith _ | CrashFrom _ | Lend _ | Repay _ -> true
    | stmt_ext -> Cont.stmt_ext_is_recognized stmt_ext

  let stmt_ext_contents = function
    | CrashWith proof -> ([], [ proof ])
    | CrashFrom _ | Lend _ | Repay _ -> ([], [])
    | stmt_ext -> Cont.stmt_ext_contents stmt_ext

  let stmt_ext_atomicity = function
    | CrashWith _ | CrashFrom _ | Lend _ | Repay _ -> Stmt.NoStep
    | stmt_ext -> Cont.stmt_ext_atomicity stmt_ext

  let stmt_ext_rewrite ~(f : expr -> expr Rewriter.t) ~(c : Stmt.t -> Stmt.t Rewriter.t)
      (stmt_ext : Stmt.stmt_ext) : Stmt.stmt_ext Rewriter.t =
    let open Rewriter.Syntax in
    match stmt_ext with
    | CrashWith proof ->
        let+ proof = c proof in
        CrashWith proof
    | CrashFrom e ->
        let+ e = f e in
        CrashFrom e
    | Lend r ->
        let+ r = rewrite_loan_ref ~f r in
        Lend r
    | Repay r ->
        let+ r = rewrite_loan_ref ~f r in
        Repay r
    | _ -> Cont.stmt_ext_rewrite ~f ~c stmt_ext

  (* A token is a ghost field location whose full ownership is exclusive. Type-checked by
     hand: a contract cannot read a field. *)
  let check_location ~error ~(valid : qual_ident -> type_expr -> bool Rewriter.t)
      (token : expr) (disam_tbl : ProgUtils.DisambiguationTbl.t)
      (type_check_stmt_functs : type_check_stmt_functs) : expr Rewriter.t =
    let open Rewriter.Syntax in
    let loc = Expr.to_loc token in
    let error () = Error.type_error loc error in
    match token with
    | App (Read, [ target; App (Var field, [], field_attr) ], attr) -> (
        let* target =
          type_check_stmt_functs.disambiguate_and_check_expr target
            (Type.set_ghost true Type.ref)
            disam_tbl
        in
        let* resolved = Rewriter.resolve_and_find_opt ~read_only:true field in
        match resolved with
        | None -> error ()
        | Some (field, symbol) -> (
            let* symbol = Rewriter.Symbol.reify symbol in
            match symbol with
            | Module.FieldDef field_def when field_def.field_is_ghost ->
                let* field_type =
                  Rewriter.in_scope_of field
                    (type_check_stmt_functs.expand_type_expr field_def.field_type)
                in
                let* valid = valid field field_type in
                if not valid then error ()
                else
                  let field_expr =
                    Expr.set_type (Expr.App (Var field, [], field_attr)) field_type
                  in
                  Rewriter.return
                    (Expr.set_type
                       (Expr.App (Read, [ target; field_expr ], attr))
                       (Type.field_val field_type |> Type.set_ghost true))
            | _ -> error ()))
    | _ -> error ()

  let check_token =
    check_location
      ~error:
        "A crash part's token must be a location of a ghost field that is not a resource \
         algebra" ~valid:(fun _ field_type ->
        let open Rewriter.Syntax in
        let+ is_ra = ProgUtils.is_ra_type field_type in
        not is_ra)

  (* A lent flag's field is declared with the invariant: the crash pass finds it there. *)
  let check_lent_flag =
    check_location
      ~error:
        "A crash part's lent flag must be a location of a ghost field of type Bool or \
         Map[K, Bool] of the invariant's module" ~valid:(fun field field_type ->
        let open Rewriter.Syntax in
        let+ module_name = Rewriter.current_module_name in
        (Type.equal field_type (Type.mk_fld Loc.dummy Type.bool)
        ||
        match Type.field_val field_type with
        | App (Map, [ _; value ], _) -> Type.equal value Type.bool
        | _ -> false)
        && (not (List.is_empty (QualIdent.path field)))
        && QualIdent.equal (QualIdent.pop field) module_name)

  (* A loan's invariant must have a crash part that may be lent, by key if its flag is a
     map. *)
  let check_loan ~loc (r : CrashPoints.loan_ref)
      (disam_tbl : ProgUtils.DisambiguationTbl.t)
      (type_check_stmt_functs : type_check_stmt_functs) : CrashPoints.loan_ref Rewriter.t
      =
    let open Rewriter.Syntax in
    let* instance =
      type_check_stmt_functs.disambiguate_and_check_expr r.instance
        (Type.set_ghost true Type.perm)
        disam_tbl
    in
    let* callee =
      match instance with
      | App (Var qi, _, _) -> CrashPoints.find_callable qi
      | _ -> Rewriter.return None
    in
    let flag =
      match callee with
      | Some { call_decl = { call_decl_kind = Invariant; _ } as decl; _ } ->
          CrashPoints.lent_flag decl
      | _ -> None
    in
    let+ key =
      match
        (Option.map flag ~f:(fun flag -> Expr.to_type flag |> Type.set_ghost false), r.key)
      with
      | None, _ ->
          Error.type_error loc "A loan needs an invariant whose crash part may be lent"
      | Some (App (Map, [ key_type; _ ], _)), Some key ->
          let+ key =
            type_check_stmt_functs.disambiguate_and_check_expr key
              (Type.set_ghost true key_type)
              disam_tbl
          in
          Some key
      | Some (App (Map, _, _)), None ->
          Error.type_error loc
            "A loan of a crash part lent by key needs the key: I(args)[k]"
      | Some _, Some _ ->
          Error.type_error loc "A loan of a crash part lent as a whole takes no key"
      | Some _, None -> Rewriter.return None
    in
    { CrashPoints.instance; key }

  let type_check_stmt_ext (call_decl : Callable.call_decl) (stmt_ext : Stmt.stmt_ext)
      (loc : location) (disam_tbl : ProgUtils.DisambiguationTbl.t)
      (type_check_stmt_functs : type_check_stmt_functs) :
      (Stmt.stmt_desc * ProgUtils.DisambiguationTbl.t) Rewriter.t =
    let open Rewriter.Syntax in
    match stmt_ext with
    | CrashWith proof ->
        let proof = Stmt.mk_block_stmt ~loc:proof.stmt_loc ~kind:Stmt.Ghost [ proof ] in
        let+ proof, disam_tbl =
          type_check_stmt_functs.check_stmt call_decl proof disam_tbl
        in
        (Stmt.StmtExt (CrashWith proof), disam_tbl)
    | CrashFrom e ->
        let* e =
          type_check_stmt_functs.disambiguate_and_check_expr e
            (Type.set_ghost true Type.perm)
            disam_tbl
        in
        let+ _ = CrashPoints.crash_from_parts e in
        (Stmt.StmtExt (CrashFrom e), disam_tbl)
    | Lend e ->
        let+ e = check_loan ~loc e disam_tbl type_check_stmt_functs in
        (Stmt.StmtExt (Lend e), disam_tbl)
    | Repay e ->
        let+ e = check_loan ~loc e disam_tbl type_check_stmt_functs in
        (Stmt.StmtExt (Repay e), disam_tbl)
    | _ ->
        Cont.type_check_stmt_ext call_decl stmt_ext loc disam_tbl type_check_stmt_functs

  (* The crash-point pass consumes every proof. *)
  let rewrite_stmt_ext (stmt_ext : Stmt.stmt_ext) (loc : location) : Stmt.t Rewriter.t =
    match stmt_ext with
    | CrashWith _ ->
        Error.internal_error loc "crash with reached the rewrite phase unconsumed"
    | CrashFrom _ -> Error.type_error loc CrashPoints.crash_from_msg
    | Lend _ | Repay _ ->
        Error.internal_error loc "A loan reached the rewrite phase unconsumed"
    | _ -> Cont.rewrite_stmt_ext stmt_ext loc

  let field_ext_to_string = function
    | Durable -> "durable"
    | field_ext -> Cont.field_ext_to_string field_ext

  let field_ext_is_recognized = function
    | Durable -> true
    | field_ext -> Cont.field_ext_is_recognized field_ext

  let type_check_field_ext (field : Module.field_def) (field_ext : Module.field_ext) =
    match field_ext with
    | Durable -> Rewriter.return Durable
    | _ -> Cont.type_check_field_ext field field_ext

  let contract_ext_to_string (contract_ext : Stmt.contract_ext) : string =
    match contract_ext with
    | Crashes spec -> "crashes " ^ Expr.to_string spec.Stmt.spec_form
    | CrashPart { part; token; lent; proof = _ } ->
        "crashes "
        ^ Expr.to_string part.Stmt.spec_form
        ^ " with " ^ Expr.to_string token
        ^ Option.value_map lent ~default:"" ~f:(fun lent ->
            " lent " ^ Expr.to_string lent)
    | Lends r -> "lends " ^ CrashPoints.loan_ref_to_string r
    | Repays r -> "repays " ^ CrashPoints.loan_ref_to_string r
    | CrashProof proof -> "crashes with " ^ Stmt.to_string proof
    | _ -> Cont.contract_ext_to_string contract_ext

  let contract_ext_is_recognized = function
    | Crashes _ | CrashPart _ | Lends _ | Repays _ | CrashProof _ -> true
    | contract_ext -> Cont.contract_ext_is_recognized contract_ext

  let contract_ext_rewrite_exprs ~(f : expr -> expr Rewriter.t)
      (contract_ext : Stmt.contract_ext) : Stmt.contract_ext Rewriter.t =
    let open Rewriter.Syntax in
    match contract_ext with
    | Crashes spec ->
        let+ spec_form = f spec.Stmt.spec_form in
        Crashes { spec with spec_form }
    | CrashPart { part; token; lent; proof } ->
        let+ spec_form = f part.Stmt.spec_form
        and+ token = f token
        and+ lent = Rewriter.Option.map lent ~f in
        CrashPart { part = { part with spec_form }; token; lent; proof }
    | Lends r ->
        let+ r = rewrite_loan_ref ~f r in
        Lends r
    | Repays r ->
        let+ r = rewrite_loan_ref ~f r in
        Repays r
    | CrashProof _ -> Rewriter.return contract_ext
    | _ -> Cont.contract_ext_rewrite_exprs ~f contract_ext

  let type_check_contract_ext (call_decl : Callable.call_decl)
      (contract_ext : Stmt.contract_ext) (loc : location)
      (disam_tbl : ProgUtils.DisambiguationTbl.t)
      (type_check_stmt_functs : type_check_stmt_functs) : Stmt.contract_ext Rewriter.t =
    let open Rewriter.Syntax in
    match contract_ext with
    | Crashes spec ->
        begin match call_decl.call_decl_kind with
        | Proc -> ()
        | Lemma when call_decl.call_decl_is_loop -> ()
        | _ -> Error.type_error loc "Only a procedure can have a crash condition"
        end;
        let+ spec_form =
          type_check_stmt_functs.disambiguate_and_check_expr spec.spec_form
            (Type.set_ghost true Type.perm)
            disam_tbl
        in
        Crashes { spec with spec_form }
    | CrashPart { part; token; lent; proof } ->
        if not (Poly.equal call_decl.call_decl_kind Invariant) then
          Error.type_error loc "Only an invariant can have a crash part";
        let* spec_form =
          type_check_stmt_functs.disambiguate_and_check_expr part.spec_form
            (Type.set_ghost true Type.perm)
            disam_tbl
        in
        let* token = check_token token disam_tbl type_check_stmt_functs in
        let+ lent =
          Rewriter.Option.map lent ~f:(fun lent ->
              check_lent_flag lent disam_tbl type_check_stmt_functs)
        in
        (* A part lent by key quantifies over the key. *)
        begin match
          Option.map lent ~f:(fun lent -> Expr.to_type lent |> Type.set_ghost false)
        with
        | Some (App (Map, [ key_type; _ ], _)) ->
            begin match spec_form with
            | Binder (Forall, [ key ], _, _, _)
              when Type.equal (Type.set_ghost false key.var_type) key_type ->
                ()
            | _ ->
                Error.type_error (Expr.to_loc spec_form)
                  "A crash part lent by key must be a quantifier over one key of the \
                   flag's key type"
            end
        | _ -> ()
        end;
        (* The proof is checked as the body of the lemma it goes into. *)
        CrashPart { part = { part with spec_form }; token; lent; proof }
    | (Lends e | Repays e) as clause ->
        if not (Poly.equal call_decl.call_decl_kind Proc) then
          Error.type_error loc "Only a procedure can lend or repay";
        let+ e = check_loan ~loc e disam_tbl type_check_stmt_functs in
        begin match clause with Lends _ -> Lends e | _ -> Repays e
        end
    | CrashProof proof ->
        if not (Poly.equal call_decl.call_decl_kind Proc) then
          Error.type_error loc "Only a procedure can have a default crash proof";
        let+ proof, _ = type_check_stmt_functs.check_stmt call_decl proof disam_tbl in
        CrashProof proof
    | _ ->
        Cont.type_check_contract_ext call_decl contract_ext loc disam_tbl
          type_check_stmt_functs

  let rewrite_contract_ext_loop_transfer ~(subst : expr -> expr)
      (contract_ext : Stmt.contract_ext) : Stmt.contract_ext =
    match contract_ext with
    | Crashes spec -> Crashes { spec with spec_form = subst spec.spec_form }
    | _ -> Cont.rewrite_contract_ext_loop_transfer ~subst contract_ext

  (* Crash points go into structured bodies: a loop's move with its body into the loop's
     procedure. *)
  let rewrite_structured_module m =
    let open Rewriter.Syntax in
    let* m = Cont.rewrite_structured_module m in
    Rewriter.Module.rewrite_callables m ~f:CrashPoints.rewrite_callable

  let rewrite_module ~same_scc m =
    let open Rewriter.Syntax in
    let* m = Cont.rewrite_module ~same_scc m in
    let* m = Rewriter.Module.rewrite_callables m ~f:Durability.check_callable in
    let* m = Rewriter.Module.rewrite_callables m ~f:CrashInvariants.check_callable in
    Rewriter.Module.rewrite_callables m ~f:Recovery.check_callable
end
