open Base
open Ast
open ExtApi
open Util

(* This is the blank extension used to close the "chain" of extensions. If the code reaches this extension then that means that previous extensions did not do their job. This function mostly just raises errors for everything. *)

module DefaultExt = struct
  let lib_source = None
  let library_roots = []

  (* AstDef *)
  let type_ext_to_name type_ext =
    Error.internal_error Loc.dummy
      "unhandled type extension (no active extension recognizes this type)"

  let pr_type_ext ~names ~pr ppf type_ext args =
    Error.internal_error Loc.dummy
      "unhandled type extension (no active extension recognizes this type)"

  let expr_ext_to_string expr_ext =
    Error.internal_error Loc.dummy
      "unhandled expression extension (no active extension recognizes this expression)"

  let pr_expr_ext ~names ~pr ppf expr_ext args =
    Error.internal_error Loc.dummy
      "unhandled expression extension (no active extension recognizes this expression)"

  let pr_basic_stmt_ext _ ppf =
    Error.internal_error Loc.dummy
      "unhandled statement extension (no active extension recognizes this statement)"

  let pr_contract_ext _ ppf (contract_ext : Stmt.contract_ext) =
    Error.internal_error Loc.dummy
      "unhandled contract extension (no active extension recognizes this contract clause)"

  let basic_stmt_ext_symbols _ = Set.empty (module QualIdent)
  let basic_stmt_ext_local_vars_modified stmt_ext exprs = []
  let basic_stmt_ext_fields_accessed stmt_ext exprs = []

  let pr_stmt_ext _ ppf =
    Error.internal_error Loc.dummy
      "unhandled statement extension (no active extension recognizes this statement)"

  let stmt_ext_symbols _ = Set.empty (module QualIdent)
  let stmt_ext_local_vars_modified stmt_ext = []
  let stmt_ext_fields_accessed stmt_ext = []
  let stmt_ext_contents (_ : Stmt.stmt_ext) : Stmt.spec list * Stmt.t list = ([], [])

  (* Conservative rather than an error: reaching here just means no extension in the
     chain classified the statement, and barring it from atomic blocks is always
     sound. *)
  let stmt_ext_atomicity (_ : Stmt.stmt_ext) : Stmt.stmt_atomicity = NonAtomicStep

  (* Base of the chain: this extension declares no constructors of its own. *)
  let type_ext_is_recognized (_ : Type.type_ext) = false
  let expr_ext_is_recognized (_ : Expr.expr_ext) = false
  let expr_ext_is_literal (_ : Expr.expr_ext) = false
  let expr_ext_literal_accepts_type _ _ = Rewriter.return true
  let stmt_ext_is_recognized (_ : Stmt.stmt_ext) = false
  let contract_ext_is_recognized (_ : Stmt.contract_ext) = false
  let field_ext_is_recognized (_ : Module.field_ext) = false
  let call_modifier_is_recognized (_ : Callable.call_modifier) = false

  let call_modifier_to_string : Callable.call_modifier -> string = function
    | Callable.Opaque -> "opaque"
    | Callable.Atomic -> "atomic"
    | _ ->
        Error.internal_error Loc.dummy
          "unhandled callable modifier (no active extension recognizes this modifier)"

  let field_ext_to_string (_ : Module.field_ext) : string =
    Error.internal_error Loc.dummy
      "unhandled field modifier (no active extension recognizes this modifier)"

  (* Rewriter *)
  let expr_ext_rewrite_types ~(f : type_expr -> type_expr Rewriter.t) expr_ext =
    Rewriter.return expr_ext

  let basic_stmt_ext_rewrite_types ~(f : type_expr -> type_expr Rewriter.t) stmt_ext =
    Rewriter.return stmt_ext

  let stmt_ext_rewrite ~(f : expr -> expr Rewriter.t) ~(c : Stmt.t -> Stmt.t Rewriter.t)
      stmt_ext =
    Error.internal_error Loc.dummy
      "unhandled statement extension reached the rewrite phase"

  let contract_ext_rewrite_exprs ~(f : expr -> expr Rewriter.t)
      (contract_ext : Stmt.contract_ext) : Stmt.contract_ext Rewriter.t =
    Error.internal_error Loc.dummy
      "unhandled contract extension reached the rewrite phase"

  (* Typing *)

  (* If some other `--extension` chain (not the active one) would have recognized this
     construct, name it instead of just saying nothing did -- see
     [suggest_extension_for_type_ext] & co. in Ast.Rewriter.ext_hooks. *)
  let extension_mismatch_error loc ext_name construct =
    Error.error loc
      (Printf.sprintf "this %s belongs to the %s extension; re-run with --extension %s"
         construct ext_name ext_name)

  (* Unlike everything else at the base of the chain, this is a real implementation
     rather than an error: an extension construct that binds no variables of its own
     needs exactly this structural walk, so reaching here is the norm, not a sign that
     an earlier extension failed to do its job. Only binding constructs override it. *)
  let disambiguate_expr_ext (expr_ext : Expr.expr_ext) (expr_list : expr list)
      (_expr_attr : Expr.expr_attr) (disam_tbl : ProgUtils.DisambiguationTbl.t)
      (functs : disambiguate_expr_functs) : (Expr.expr_ext * expr list) Rewriter.t =
    let open Rewriter.Syntax in
    let+ expr_list =
      Rewriter.List.map expr_list ~f:(fun e -> functs.disambiguate_expr e disam_tbl)
    in
    (expr_ext, expr_list)

  (* Base of the chain: claims no core node. *)
  let claim_expr (_ : Expr.constr) (_ : expr list) (_ : Expr.expr_attr) =
    Rewriter.return None

  let claim_location (_ : expr) = Rewriter.return None

  let claim_basic_stmt (_ : Stmt.basic_stmt_desc) (_ : location)
      (_ : ProgUtils.DisambiguationTbl.t) (_ : type_check_stmt_functs) =
    Rewriter.return None

  let type_check_type_expr (type_ext : Type.type_ext) (type_args : type_expr list)
      (type_attr : Type.type_attr)
      (type_check_type_expr_functs : type_check_type_expr_functs) =
    let open Rewriter.Syntax in
    let* ext_hooks = Rewriter.current_ext_hooks in
    match ext_hooks.suggest_extension_for_type_ext type_ext with
    | Some ext_name -> extension_mismatch_error type_attr.type_loc ext_name "type"
    | None ->
        Error.internal_error type_attr.type_loc
          "unhandled type extension reached type-checking (no active extension \
           recognizes this type)"

  let type_check_expr (a : Expr.expr_ext) (exprs : expr list) (expr_attr : Expr.expr_attr)
      (expected_typ : type_expr) (type_check_expr_functs : type_check_expr_functs) :
      expr Rewriter.t =
    let open Rewriter.Syntax in
    let* ext_hooks = Rewriter.current_ext_hooks in
    match ext_hooks.suggest_extension_for_expr_ext a with
    | Some ext_name -> extension_mismatch_error expr_attr.expr_loc ext_name "expression"
    | None ->
        Error.internal_error expr_attr.expr_loc
          "unhandled expression extension reached type-checking (no active extension \
           recognizes this expression)"

  let type_check_basic_stmt (call_decl : Callable.call_decl) (stmt_ext : Stmt.stmt_ext)
      (expr_list : expr list) (loc : location) (disamTbl : ProgUtils.DisambiguationTbl.t)
      (type_check_stmt_functs : type_check_stmt_functs) =
    let open Rewriter.Syntax in
    let* ext_hooks = Rewriter.current_ext_hooks in
    match ext_hooks.suggest_extension_for_stmt_ext stmt_ext with
    | Some ext_name -> extension_mismatch_error loc ext_name "statement"
    | None ->
        Error.internal_error loc
          "unhandled statement extension reached type-checking (no active extension \
           recognizes this statement)"

  let type_check_stmt_ext (call_decl : Callable.call_decl) (stmt_ext : Stmt.stmt_ext)
      (loc : location) (disamTbl : ProgUtils.DisambiguationTbl.t)
      (type_check_stmt_functs : type_check_stmt_functs) =
    let open Rewriter.Syntax in
    let* ext_hooks = Rewriter.current_ext_hooks in
    match ext_hooks.suggest_extension_for_stmt_ext stmt_ext with
    | Some ext_name -> extension_mismatch_error loc ext_name "statement"
    | None ->
        Error.internal_error loc
          "unhandled statement extension reached type-checking (no active extension \
           recognizes this statement)"

  let type_check_contract_ext (call_decl : Callable.call_decl)
      (contract_ext : Stmt.contract_ext) (loc : location)
      (disamTbl : ProgUtils.DisambiguationTbl.t)
      (type_check_stmt_functs : type_check_stmt_functs) =
    let open Rewriter.Syntax in
    let* ext_hooks = Rewriter.current_ext_hooks in
    match ext_hooks.suggest_extension_for_contract_ext contract_ext with
    | Some ext_name -> extension_mismatch_error loc ext_name "contract clause"
    | None ->
        Error.internal_error loc
          "unhandled contract extension reached type-checking (no active extension \
           recognizes this contract clause)"

  let type_check_field_ext (field : Module.field_def) (field_ext : Module.field_ext) =
    let open Rewriter.Syntax in
    let* ext_hooks = Rewriter.current_ext_hooks in
    match ext_hooks.suggest_extension_for_field_ext field_ext with
    | Some ext_name -> extension_mismatch_error field.field_loc ext_name "field modifier"
    | None ->
        Error.internal_error field.field_loc
          "unhandled field modifier reached type-checking (no active extension \
           recognizes it)"

  let type_check_call_modifier (decl : Callable.call_decl)
      (modifier : Callable.call_modifier) =
    let open Rewriter.Syntax in
    match modifier with
    | Callable.Opaque | Callable.Atomic -> Rewriter.return modifier
    | _ -> (
        let* ext_hooks = Rewriter.current_ext_hooks in
        match ext_hooks.suggest_extension_for_call_modifier modifier with
        | Some ext_name -> extension_mismatch_error decl.call_decl_loc ext_name "modifier"
        | None ->
            Error.internal_error decl.call_decl_loc
              "unhandled callable modifier reached type-checking (no active extension \
               recognizes it)")

  let rewrite_module ~same_scc:_ (m : Module.t) : Module.t Rewriter.t = Rewriter.return m

  (* Base of the chain: no more extensions to check group compatibility for. *)
  let check_contract_ext_group_compatible (_call_decls : Callable.call_decl list) :
      unit Rewriter.t =
    Rewriter.return ()

  (* Rewrites *)
  let rewrite_type_ext _ _ loc =
    Error.internal_error loc "unhandled type extension reached the rewrite phase"

  let normalize_contract_expr_ext _ _ _ = Rewriter.return None

  let rewrite_expr_ext _ _ (expr_attr : Expr.expr_attr) =
    Error.internal_error expr_attr.expr_loc
      "unhandled expression extension reached the rewrite phase"

  let rewrite_basic_stmt_ext _ _ loc =
    Error.internal_error loc "unhandled statement extension reached the rewrite phase"

  let rewrite_stmt_ext _ loc =
    Error.internal_error loc "unhandled statement extension reached the rewrite phase"

  (* Base of the chain: no more extensions to contribute recursive-call checks. *)
  let rewrite_contract_ext_call (_caller_call_decl : Callable.call_decl)
      (_callee_call_decl : Callable.call_decl) (_in_same_scc : bool)
      (_call_args : expr list) (_loc : location) : Stmt.t list Rewriter.t =
    Rewriter.return []

  let rewrite_callable_entry (_call_decl : Callable.call_decl) : Stmt.t list Rewriter.t =
    Rewriter.return []

  let rewrite_contract_ext_loop_transfer ~(subst : expr -> expr) (tag : Stmt.contract_ext)
      : Stmt.contract_ext =
    tag

  let rewrite_structured_module (m : Module.t) : Module.t Rewriter.t = Rewriter.return m

  (* --------------------- *)
  (* --- DO NOT MODIFY --- *)
  let lib_sources = []
end
