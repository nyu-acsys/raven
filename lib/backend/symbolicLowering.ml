(** Lowering for symbolic execution, the constructs it rejects, and the SMT symbols its
    resource operations need. *)

open Base
open Ast
open Expr
open Stmt
open Util
open SymbolicHeap

let unsupported loc feature =
  Error.unsupported_error loc ("The symbolic backend does not support " ^ feature)

let unlowered loc construct =
  Error.internal_error loc ("Unlowered " ^ construct ^ " reached symbolic execution")

let unlowered_stmt (stmt : Stmt.t) =
  let construct =
    match stmt.stmt_desc with
    | Loop _ -> "loop"
    | Basic (VarDef _) -> "local declaration"
    | Basic (New _) -> "allocation"
    | Basic (Bind _) -> "bind"
    | Basic (Call _) -> "call"
    | Basic (Return _) -> "return"
    | Basic (FieldRead _) -> "field read"
    | Basic (Use _) -> "fold or unfold"
    | Basic (AUAction _) -> "atomic-update action"
    | Basic (Fpu _) -> "frame-preserving update"
    | Basic (BasicStmtExt _) | StmtExt _ -> "extension statement"
    | Basic (Spec _ | Assign _ | FieldWrite _ | Havoc _ | Reveal _ | Snapshot _)
    | Block _ | Cond _ ->
        "statement"
  in
  unlowered stmt.stmt_loc construct

let require_lowered_expr = function
  | App (Read, _, attr) -> unlowered attr.expr_loc "field-read expression"
  | App (ExprExt _, _, attr) -> unlowered attr.expr_loc "extension expression"
  | App (Own, [ _; _; _; _ ], attr) ->
      unlowered attr.expr_loc "fractional ownership syntax"
  | App _ | Binder _ -> ()

let lower_module ~tbl ~ext_hooks ~diagnostics m =
  let open Rewriter.Syntax in
  let lower =
    let* program = ResourceProgram.prepare m in
    let expand = function
      | Type.App (Fld, _, _) as typ -> Rewriter.return typ
      | typ -> !Rewriter.expand_type_expr_ref typ
    in
    let+ m =
      Rewriter.Module.rewrite_types ~f:expand (ResourceProgram.module_def program)
    in
    (m, ResourceProgram.lemma_calls program)
  in
  let tbl, (m, calls) = Rewriter.eval ~ext_hooks ~diagnostics lower tbl in
  (tbl, m, calls)

(* The checker normally discovers all SMT references in the AST. Point operations create
   RA terms during execution, so register their dependencies before scheduling checks. *)
let dependencies tbl name = function
  | Module.CallDef { call_def = ProcDef { proc_body = Some body }; call_decl }
    when not (is_free call_decl.call_decl_status) ->
      let open Rewriter.Syntax in
      let include_resource deps (resource : ResourceDescriptor.t) =
        List.fold
          [ resource.id; resource.comp; resource.frame; resource.valid ]
          ~init:(Type.symbols ~acc:deps resource.element_type)
          ~f:Set.add
      in
      let rec visit_expr deps expr =
        require_lowered_expr expr;
        let* deps =
          match expr with
          | App (ResourceView family, _, _) ->
              let+ resource = resource_view family in
              include_resource deps resource
          | _ ->
              let+ atom = decode_atom expr in
              Option.value_map atom ~default:deps ~f:(fun atom ->
                  let chunk = ResourceDescriptor.chunk ~loc:(Expr.to_loc expr) atom in
                  Set.union
                    (include_resource deps atom.resource)
                    (Set.filter (Expr.symbols chunk) ~f:QualIdent.is_qualified))
        in
        match expr with
        | App (_, args, _) -> Rewriter.List.fold_left args ~init:deps ~f:visit_expr
        | Binder (_, _, triggers, body, _) ->
            Rewriter.List.fold_left
              (body :: List.concat triggers)
              ~init:deps ~f:visit_expr
      in
      let rec visit_stmt deps stmt =
        match stmt.stmt_desc with
        | Block b -> Rewriter.List.fold_left b.block_body ~init:deps ~f:visit_stmt
        | Cond c ->
            let* deps =
              Option.value_map c.cond_test ~default:(Rewriter.return deps)
                ~f:(visit_expr deps)
            in
            let* deps = visit_stmt deps c.cond_then in
            visit_stmt deps c.cond_else
        | Basic (Spec (_, spec)) -> visit_expr deps spec.spec_form
        | Basic (Assign assign) -> visit_expr deps assign.assign_rhs
        | Basic (FieldWrite field_write) ->
            let* write = prepare_field_write ~loc:stmt.stmt_loc field_write in
            let expressions =
              write.chunk :: List.map write.checks ~f:(fun s -> s.spec_form)
            in
            Rewriter.List.fold_left expressions ~init:deps ~f:(fun deps expr ->
                let symbols = Set.filter (Expr.symbols expr) ~f:QualIdent.is_qualified in
                visit_expr (Set.union deps symbols) expr)
        | Basic (Havoc _ | Reveal _ | Snapshot _) -> Rewriter.return deps
        | Basic _ | Loop _ | StmtExt _ -> unlowered_stmt stmt
      in
      snd
        (Rewriter.eval ~update:false
           (visit_stmt (Set.empty (module QualIdent)) body)
           (SymbolTbl.goto name tbl))
  | _ -> Set.empty (module QualIdent)
