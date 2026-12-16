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
  type Expr.expr_ext += CrashKey = CrashPoints.CrashKey

  let expr_ext_to_string = function
    | CrashKey -> "crash part at a key"
    | expr_ext -> Cont.expr_ext_to_string expr_ext

  let pr_expr_ext ~names ~pr ppf (expr_ext : Expr.expr_ext) args =
    match (expr_ext, args) with
    | CrashKey, [ instance; key ] -> Stdlib.Format.fprintf ppf "%a[%a]" pr instance pr key
    | _ -> Cont.pr_expr_ext ~names ~pr ppf expr_ext args

  let expr_ext_is_recognized = function
    | CrashKey -> true
    | expr_ext -> Cont.expr_ext_is_recognized expr_ext

  (* The key type of the crash part of [instance], an invariant's application, if it is
     keyed. *)
  let crash_key_type (instance : expr) : type_expr option Rewriter.t =
    let open Rewriter.Syntax in
    let* callee =
      match instance with
      | App (Var qi, _, _) -> CrashPoints.find_callable qi
      | _ -> Rewriter.return None
    in
    match callee with
    | Some { call_decl = { call_decl_kind = Invariant; _ } as decl; _ } ->
        begin match CrashPoints.crash_part decl with
        | Some (_, token) ->
            let+ keyed = CrashPoints.keyed_token token in
            Option.map keyed ~f:snd
        | None -> Rewriter.return None
        end
    | _ -> Rewriter.return None

  (* [I(args)[k]] of an invariant whose crash part is keyed. *)
  let claim_expr (constr : Expr.constr) (expr_list : expr list)
      (expr_attr : Expr.expr_attr) =
    let open Rewriter.Syntax in
    let* own =
      match expr_list with
      | [ instance; _ ] when is_lookup_constr constr ->
          let+ key_type = crash_key_type instance in
          Option.map key_type ~f:(fun _ -> (CrashKey, expr_list))
      | _ -> Rewriter.return None
    in
    combine_claims expr_attr.expr_loc own (Cont.claim_expr constr expr_list expr_attr)

  let type_check_expr (expr_ext : Expr.expr_ext) (expr_list : expr list)
      (expr_attr : Expr.expr_attr) (expected_typ : type_expr)
      (functs : type_check_expr_functs) =
    let open Rewriter.Syntax in
    match (expr_ext, expr_list) with
    | CrashKey, [ instance; key ] ->
        let* key_type = crash_key_type instance in
        let key_type =
          Option.value_or_thunk key_type ~default:(fun () ->
              Error.internal_error expr_attr.expr_loc
                "A claimed crash key has no key type")
        in
        let* key = functs.check_expr key (Type.set_ghost true key_type) in
        let perm = Type.set_ghost true Type.perm in
        functs.set_checked_type
          (App (ExprExt CrashKey, [ instance; key ], expr_attr))
          perm perm expected_typ
    | _ -> Cont.type_check_expr expr_ext expr_list expr_attr expected_typ functs

  let rewrite_expr_ext (expr_ext : Expr.expr_ext) (expr_list : expr list)
      (expr_attr : Expr.expr_attr) =
    match expr_ext with
    | CrashKey -> Error.type_error expr_attr.expr_loc CrashPoints.crash_key_msg
    | _ -> Cont.rewrite_expr_ext expr_ext expr_list expr_attr

  type Stmt.stmt_ext +=
    | CrashWith = CrashPoints.CrashWith
    | CrashFrom = CrashPoints.CrashFrom
    | Lend = CrashPoints.Lend
    | Repay = CrashPoints.Repay

  let pr_loan_ref (printers : Stmt.ext_printers) ppf (r : CrashPoints.loan_ref) =
    Option.iter r.over ~f:(fun ((k : Type.var_decl), cond) ->
        Stdlib.Format.fprintf ppf "forall %a: %a :: %a ==> " Ident.pr k.var_name
          printers.pr_type k.var_type printers.pr_expr cond);
    printers.pr_expr ppf r.instance;
    Option.iter r.key ~f:(Stdlib.Format.fprintf ppf "[%a]" printers.pr_expr)

  let loan_ref_symbols (r : CrashPoints.loan_ref) =
    Set.union_list
      (module QualIdent)
      (List.map
         (r.instance :: (Option.to_list r.key @ Option.to_list (Option.map r.over ~f:snd)))
         ~f:Expr.symbols)

  let rewrite_loan_ref ~f (r : CrashPoints.loan_ref) =
    let open Rewriter.Syntax in
    let+ instance = f r.instance
    and+ key = Rewriter.Option.map r.key ~f
    and+ over =
      Rewriter.Option.map r.over ~f:(fun (k, cond) ->
          let+ cond = f cond in
          (k, cond))
    in
    { CrashPoints.instance; key; over }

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
         algebra, or of type Library.DisjSet[K]" ~valid:(fun _ field_type ->
        let open Rewriter.Syntax in
        let value_type = Type.field_val field_type in
        let* is_ra = ProgUtils.is_ra_type value_type in
        let+ keyed =
          CrashPoints.keyed_token (Expr.set_type (Expr.mk_bool true) value_type)
        in
        (not is_ra) || Option.is_some keyed)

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
     map. Over keys, [forall k :: c ==> I(args)[k]], its condition and instance are checked
     under the binder of [k]. *)
  let check_loan ~loc ?(one = false) (r : CrashPoints.loan_ref)
      (disam_tbl : ProgUtils.DisambiguationTbl.t)
      (type_check_stmt_functs : type_check_stmt_functs) : CrashPoints.loan_ref Rewriter.t
      =
    let open Rewriter.Syntax in
    let check e typ =
      type_check_stmt_functs.disambiguate_and_check_expr e (Type.set_ghost true typ)
        disam_tbl
    in
    let under (k : Type.var_decl) e typ =
      let+ checked = check (Expr.mk_binder ~loc ~typ Forall [ k ] e) typ in
      match checked with
      | Binder (Forall, [ k ], _, body, _) -> (k, body)
      | _ -> Error.internal_error loc "A checked binder is no binder"
    in
    let* over_instance =
      match r.over with
      | None -> Rewriter.return None
      | Some _ when one -> Error.type_error loc "A lend or repay statement takes one key"
      | Some (k, cond) ->
          begin match r.key with
          | Some (App (Var qi, [], _))
            when QualIdent.is_local qi && Ident.equal (QualIdent.unqualify qi) k.var_name
            ->
              ()
          | _ ->
              Error.type_error loc
                "The key of loans over keys must be the quantified variable: forall k :: \
                 c ==> I(args)[k]"
          end;
          let* k1, cond = under k cond Type.bool in
          let+ k2, instance = under k r.instance Type.perm in
          let instance =
            Expr.alpha_renaming instance
              (Map.singleton
                 (module QualIdent)
                 (QualIdent.from_ident k2.var_name)
                 (Expr.from_var_decl k1))
          in
          Some ((k1, cond), instance)
    in
    let* instance =
      match over_instance with
      | Some (_, instance) -> Rewriter.return instance
      | None -> check r.instance Type.perm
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
      | Some (App (Map, [ key_type; _ ], _)), Some key -> (
          match over_instance with
          | Some ((k, _), _) ->
              if not (Type.equal (Type.set_ghost false k.var_type) key_type) then
                Error.type_error loc "The quantified key must have the flag's key type";
              Rewriter.return (Some (Expr.from_var_decl k))
          | None ->
              let+ key = check key key_type in
              Some key)
      | Some (App (Map, _, _)), None ->
          Error.type_error loc
            "A loan of a crash part lent by key needs the key: I(args)[k]"
      | Some _, Some _ ->
          Error.type_error loc "A loan of a crash part lent as a whole takes no key"
      | Some _, None -> Rewriter.return None
    in
    { CrashPoints.instance; key; over = Option.map over_instance ~f:fst }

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
        let+ e = check_loan ~loc ~one:true e disam_tbl type_check_stmt_functs in
        (Stmt.StmtExt (Lend e), disam_tbl)
    | Repay e ->
        let+ e = check_loan ~loc ~one:true e disam_tbl type_check_stmt_functs in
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

  let pr_contract_ext (printers : Stmt.ext_printers) ppf
      (contract_ext : Stmt.contract_ext) =
    let open Stdlib.Format in
    let pr = printers.pr_expr in
    match contract_ext with
    | Crashes spec -> fprintf ppf "@[<2>crashes %a@]" pr spec.Stmt.spec_form
    | CrashPart { part; token; lent; proof } ->
        fprintf ppf "@[<2>crashes %a@ with %a%a%a@]" pr part.Stmt.spec_form pr token
          (fun ppf -> Option.iter ~f:(fprintf ppf "@ lent %a" pr))
          lent
          (fun ppf -> Option.iter ~f:(fprintf ppf "@ with %a" printers.pr_stmt))
          proof
    | Lends r -> fprintf ppf "@[<2>lends %a@]" (pr_loan_ref printers) r
    | Repays r -> fprintf ppf "@[<2>repays %a@]" (pr_loan_ref printers) r
    | CrashProof proof -> fprintf ppf "@[<2>crashes with %a@]" printers.pr_stmt proof
    | _ -> Cont.pr_contract_ext printers ppf contract_ext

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
        let* keyed = CrashPoints.keyed_token token in
        begin match (keyed, spec_form) with
        | None, _ -> ()
        | Some (_, key_type), Binder (Forall, [ key ], _, _, _)
          when Type.equal
                 (Type.set_ghost false key.var_type)
                 (Type.set_ghost false key_type) ->
            ()
        | Some _, _ ->
            Error.type_error (Expr.to_loc spec_form)
              "A crash part with a keyed token must be a quantifier over one key of the \
               token's key type"
        end;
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
        begin match (call_decl.call_decl_kind, clause) with
        | Proc, _ -> ()
        | Lemma, Lends _ when call_decl.call_decl_is_loop -> ()
        | _ -> Error.type_error loc "Only a procedure can lend or repay"
        end;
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
