open Base
open Ast
open Util
open ExtApi

(** Implements [assert e with { proof }], Raven's natural-deduction-style construct for
    proving a quantified (or plain) fact [e] with a ghost proof block.

    A pure [e] is proved on a branch that is then discarded, and assumed on the other, so
    the proof's scratch work never reaches the surrounding state. When [e] is headed by
    [forall], the bound variables are forced [const] in the proof's scope, so the proof
    can't pin them to a specific witness and then illegitimately generalize, and the
    guards of a pure body [g ==> e] are assumed in the proof; for an [exists], the proof
    assigns the witnesses. Assuming a resource assertion would create its resources, so a
    resource [e] is proved in place instead: the proof runs as ghost code whose effects
    stay, and [e] is asserted with the witnesses it assigned. A universally quantified
    resource assertion would need the proof's effects for every instance at once, and is
    not supported. *)
module AssertWithExt (Cont : Ext) = struct
  (* Every hook defaults to Cont's; only the ones actually overridden below need a
     definition. *)
  include Cont

  let lib_source = None

  type Stmt.stmt_ext += AssertWith of { spec : Stmt.spec; proof : Stmt.t }

  (* AstDef *)
  (* type_ext_to_name/expr_ext_to_string/pr_basic_stmt_ext/contract_ext_to_string/
     basic_stmt_ext_*: no type_ext/expr_ext/BasicStmtExt/contract_ext constructors
     here (this extension only adds a top-level StmtExt), so Cont's default is used. *)

  let pr_stmt_ext (printers : Stmt.ext_printers) ppf stmt_ext =
    let open Stdlib.Format in
    match stmt_ext with
    | AssertWith { spec; proof } ->
        let pr_name ppf =
          Option.iter ~f:(fun name ->
              fprintf ppf "%a: "
                (SourceNames.pr_ident printers.names)
                (Ident.make Loc.dummy name 0))
        in
        (* On one line up to the proof: a line break before `with` ends the statement. *)
        fprintf ppf "@[<2>assert %a%a with %a@]" pr_name spec.spec_name printers.pr_expr
          spec.spec_form printers.pr_stmt proof
    | _ -> Cont.pr_stmt_ext printers ppf stmt_ext

  (* `AssertWith` is always lowered (by [rewrite_stmt_ext] below) long before any pass
     that consults these three -- same "empty by default" precedent already accepted
     for the [basic_stmt_ext_*] family (see astDef.ml's [default_basic_stmt_ext_symbols]
     and friends), and safer here besides: [proof] still carries raw [VarDef] nodes at
     this point, which [Stmt.stmt_local_vars_modified] et al. reject once lowering has
     normally already turned them into [Havoc]s. *)
  let stmt_ext_symbols stmt_ext =
    match stmt_ext with
    | AssertWith _ -> Set.empty (module QualIdent)
    | _ -> Cont.stmt_ext_symbols stmt_ext

  let stmt_ext_local_vars_modified stmt_ext =
    match stmt_ext with
    | AssertWith _ -> []
    | _ -> Cont.stmt_ext_local_vars_modified stmt_ext

  let stmt_ext_fields_accessed stmt_ext =
    match stmt_ext with AssertWith _ -> [] | _ -> Cont.stmt_ext_fields_accessed stmt_ext

  let stmt_ext_is_recognized stmt_ext =
    match stmt_ext with AssertWith _ -> true | _ -> Cont.stmt_ext_is_recognized stmt_ext

  let stmt_ext_contents stmt_ext =
    match stmt_ext with
    | AssertWith { spec; proof } -> ([ spec ], [ proof ])
    | _ -> Cont.stmt_ext_contents stmt_ext

  (* An assertion and its proof block are ghost through and through. *)
  let stmt_ext_atomicity stmt_ext =
    match stmt_ext with
    | AssertWith _ -> Stmt.NoStep
    | _ -> Cont.stmt_ext_atomicity stmt_ext

  (* Rewriter *)
  (* expr_ext_rewrite_types/basic_stmt_ext_rewrite_types: no expr_ext/BasicStmtExt
     constructors here, so Cont's default is used. *)

  let stmt_ext_rewrite ~(f : expr -> expr Rewriter.t) ~(c : Stmt.t -> Stmt.t Rewriter.t)
      (stmt_ext : Stmt.stmt_ext) : Stmt.stmt_ext Rewriter.t =
    let open Rewriter.Syntax in
    match stmt_ext with
    | AssertWith { spec; proof } ->
        let* spec_form = f spec.spec_form in
        let+ proof = c proof in
        AssertWith { spec = { spec with spec_form }; proof }
    | _ -> Cont.stmt_ext_rewrite ~f ~c stmt_ext

  (* Typing *)
  (* type_check_type_expr/type_check_expr/type_check_basic_stmt/
     type_check_contract_ext/check_contract_ext_group_compatible: no type_ext/expr_ext/
     BasicStmtExt/contract_ext constructors here, so Cont's default is used. *)

  (** [assert e with { proof }] for a pure [e]: the proof, run with the bound variables
      [vardefs] on a branch that ends in [assume false], and [e] assumed on the other. *)
  let discarded_proof ~loc (spec : Stmt.spec) ~vardefs ~guards ~proof ~assert_stmt =
    let assume_false = Stmt.mk_assume_expr ~loc (Expr.mk_bool ~loc false) in
    let checks_block =
      Stmt.mk_block_stmt ~loc ~kind:Stmt.Ghost
        (vardefs @ guards @ [ proof; assert_stmt; assume_false ])
    in
    let nondet_var =
      Type.
        {
          var_name = Ident.fresh loc "$nondet";
          var_loc = loc;
          var_type = Type.bool |> Type.set_ghost true;
          var_const = true;
          var_ghost = true;
          var_implicit = false;
        }
    in
    let nondet_var_def =
      Stmt.
        {
          stmt_desc =
            Basic
              (VarDef { var_decl = nondet_var; var_init = None; var_is_free = NotFree });
          stmt_loc = loc;
        }
    in
    (* The whole block is type-checked in one pass, so that the synthesized locals are
       registered as symbols like any other. *)
    let cond_stmt =
      Stmt.
        {
          stmt_desc =
            Cond
              {
                cond_test = Some (Expr.from_var_decl nondet_var);
                cond_then = Stmt.mk_assume_spec ~loc spec;
                cond_else = checks_block;
                cond_if_assumes_false = false;
              };
          stmt_loc = loc;
        }
    in
    Stmt.mk_block_stmt ~loc ~kind:Stmt.Ghost [ nondet_var_def; cond_stmt ]

  let type_check_stmt_ext (call_decl : Callable.call_decl) (stmt_ext : Stmt.stmt_ext)
      (loc : location) (disam_tbl : ProgUtils.DisambiguationTbl.t)
      (type_check_stmt_functs : type_check_stmt_functs) :
      (Stmt.stmt_desc * ProgUtils.DisambiguationTbl.t) Rewriter.t =
    let open Rewriter.Syntax in
    match stmt_ext with
    | AssertWith { spec; proof } ->
        (* Peel the syntactic (not yet type-checked) shape of the goal: a `forall`
           licenses generalizing from an arbitrary instance, so its bound variables
           must stay `const` throughout the proof; an `exists` is instead witnessed by
           the proof (typically via assignment), so its variables stay mutable; a bare,
           unquantified fact needs neither. *)
        let vs, var_const =
          match spec.spec_form with
          | Expr.Binder (Expr.Forall, vs, _, _, _) -> (vs, true)
          | Expr.Binder (Expr.Exists, vs, _, _, _) -> (vs, false)
          | _ -> ([], true)
        in
        let e1 =
          match spec.spec_form with
          | Expr.Binder ((Expr.Forall | Expr.Exists), _, _, e1, _) -> e1
          | e -> e
        in
        let vardefs =
          List.map vs ~f:(fun (decl : var_decl) ->
              let decl = { decl with Type.var_const } in
              Stmt.
                {
                  stmt_desc =
                    Basic
                      (VarDef { var_decl = decl; var_init = None; var_is_free = NotFree });
                  stmt_loc = decl.var_loc;
                })
        in
        let assert_stmt e =
          Stmt.mk_assert_expr ~loc:(Expr.to_loc e) ?name:spec.spec_name
            ~spec_error:spec.spec_error e
        in
        (* The guards of a pure goal `g1 ==> ... ==> e` are assumed in its proof. *)
        let rec split_guards guards = function
          | Expr.App (Impl, [ guard; e ], _) -> split_guards (guard :: guards) e
          | e -> (List.rev guards, e)
        in
        (* A pure goal is proved on a discarded branch and then assumed; a resource goal
           is proved in place, since assuming it would create the resource. *)
        let* typed =
          type_check_stmt_functs.disambiguate_and_check_expr spec.spec_form Type.perm
            disam_tbl
        in
        let pure = Type.equal (Expr.to_type typed |> Type.set_ghost false) Type.bool in
        let* whole_block =
          if pure then
            let guards, goal = split_guards [] e1 in
            let guards =
              List.map guards ~f:(fun guard ->
                  Stmt.mk_assume_expr ~loc:(Expr.to_loc guard) guard)
            in
            Rewriter.return
              (discarded_proof ~loc spec ~vardefs ~guards ~proof
                 ~assert_stmt:(assert_stmt goal))
          else
            match spec.spec_form with
            | Expr.Binder (Expr.Forall, _, _, _, _) ->
                Error.unsupported_error loc
                  "A 'with' proof of a universally quantified resource assertion is not \
                   supported yet"
            | _ ->
                Rewriter.return
                  (Stmt.mk_block_stmt ~loc ~kind:Stmt.Ghost
                     (vardefs @ [ proof; assert_stmt e1 ]))
        in
        let+ whole_block, disam_tbl =
          type_check_stmt_functs.check_stmt call_decl whole_block disam_tbl
        in
        (whole_block.stmt_desc, disam_tbl)
    | _ ->
        Cont.type_check_stmt_ext call_decl stmt_ext loc disam_tbl type_check_stmt_functs

  (* Rewrites *)
  (* rewrite_type_ext/rewrite_expr_ext/rewrite_basic_stmt_ext: no type_ext/expr_ext/
     BasicStmtExt constructors here, so Cont's default is used. *)

  (* [type_check_stmt_ext] above fully lowers [AssertWith] into ordinary statements
     (a [Cond] guarded by a fresh nondet local) itself, rather than leaving that to
     this hook -- see its comment on why the whole synthesized block has to be
     type-checked as one unit. An [AssertWith] therefore never reaches the rewrite
     phase; if it does, some caller built one directly instead of going through
     [type_check_stmt_ext], which is a bug. *)
  let rewrite_stmt_ext (stmt_ext : Stmt.stmt_ext) (loc : location) : Stmt.t Rewriter.t =
    match stmt_ext with
    | AssertWith _ ->
        Error.internal_error loc
          "AssertWith reached the rewrite phase unresolved (should have been fully \
           lowered by type_check_stmt_ext)"
    | _ -> Cont.rewrite_stmt_ext stmt_ext loc

  (* rewrite_contract_ext_call/rewrite_callable_entry/rewrite_contract_ext_loop_transfer:
     no contract_ext constructors here, so Cont's default is used. *)

  (* --------------------- *)
  (* --- DO NOT MODIFY --- *)
  let lib_sources = Option.to_list lib_source @ Cont.lib_sources
end
