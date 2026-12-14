(** Crash and recovery reasoning, after Perennial: a procedure's [crashes] clause is the
    condition its resources satisfy wherever a crash can be observed. A procedure without
    one has the crash condition [true]. *)

open Base
open Ast
open Util
open ExtApi

module CrashExt (Cont : Ext) = struct
  include Cont

  type Stmt.contract_ext += Crashes = CrashPoints.Crashes
  type Callable.call_modifier += Recovery = CrashPoints.Recovery

  let call_modifier_to_string = function
    | Recovery -> "recovery"
    | modifier -> Cont.call_modifier_to_string modifier

  let call_modifier_is_recognized = function
    | Recovery -> true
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
    | _ -> Cont.type_check_call_modifier call_decl modifier

  type Module.field_ext += Durable = CrashPoints.Durable
  type Stmt.stmt_ext += CrashWith = CrashPoints.CrashWith

  let pr_stmt_ext (printers : Stmt.ext_printers) ppf stmt_ext =
    match stmt_ext with
    | CrashWith proof ->
        Stdlib.Format.fprintf ppf "@[<2>crash with %a@]" printers.pr_stmt proof
    | _ -> Cont.pr_stmt_ext printers ppf stmt_ext

  (* The proof runs in a discarded branch: it changes nothing. *)
  let stmt_ext_symbols = function
    | CrashWith _ -> Set.empty (module QualIdent)
    | stmt_ext -> Cont.stmt_ext_symbols stmt_ext

  let stmt_ext_local_vars_modified = function
    | CrashWith _ -> []
    | stmt_ext -> Cont.stmt_ext_local_vars_modified stmt_ext

  let stmt_ext_fields_accessed = function
    | CrashWith _ -> []
    | stmt_ext -> Cont.stmt_ext_fields_accessed stmt_ext

  let stmt_ext_is_recognized = function
    | CrashWith _ -> true
    | stmt_ext -> Cont.stmt_ext_is_recognized stmt_ext

  let stmt_ext_contents = function
    | CrashWith proof -> ([], [ proof ])
    | stmt_ext -> Cont.stmt_ext_contents stmt_ext

  let stmt_ext_atomicity = function
    | CrashWith _ -> Stmt.NoStep
    | stmt_ext -> Cont.stmt_ext_atomicity stmt_ext

  let stmt_ext_rewrite ~(f : expr -> expr Rewriter.t) ~(c : Stmt.t -> Stmt.t Rewriter.t)
      (stmt_ext : Stmt.stmt_ext) : Stmt.stmt_ext Rewriter.t =
    let open Rewriter.Syntax in
    match stmt_ext with
    | CrashWith proof ->
        let+ proof = c proof in
        CrashWith proof
    | _ -> Cont.stmt_ext_rewrite ~f ~c stmt_ext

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
    | _ ->
        Cont.type_check_stmt_ext call_decl stmt_ext loc disam_tbl type_check_stmt_functs

  (* The crash-point pass consumes every proof. *)
  let rewrite_stmt_ext (stmt_ext : Stmt.stmt_ext) (loc : location) : Stmt.t Rewriter.t =
    match stmt_ext with
    | CrashWith _ ->
        Error.internal_error loc "crash with reached the rewrite phase unconsumed"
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
    | _ -> Cont.contract_ext_to_string contract_ext

  let contract_ext_is_recognized = function
    | Crashes _ -> true
    | contract_ext -> Cont.contract_ext_is_recognized contract_ext

  let contract_ext_rewrite_exprs ~(f : expr -> expr Rewriter.t)
      (contract_ext : Stmt.contract_ext) : Stmt.contract_ext Rewriter.t =
    let open Rewriter.Syntax in
    match contract_ext with
    | Crashes spec ->
        let+ spec_form = f spec.Stmt.spec_form in
        Crashes { spec with spec_form }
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
    Rewriter.Module.rewrite_callables m ~f:Recovery.check_callable
end
