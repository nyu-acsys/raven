(** Which symbols involve bit vectors, as the solver decides these best with options of
    their own (see [SmtPreamble.options]). *)

open Base
open Ast

let rec in_type (tp : Type.t) =
  match tp with
  | App (BitVec _, _, _) -> true
  | App (Data (_, variants), ts, _) ->
      List.exists ts ~f:in_type
      || List.exists variants ~f:(fun variant -> in_decls variant.Type.variant_args)
  | App (_, ts, _) -> List.exists ts ~f:in_type

and in_decls decls = List.exists decls ~f:(fun (v : Type.var_decl) -> in_type v.var_type)

(** Whether [e] itself makes bit vectors, or quantifies over them. Those of its symbols
    count with the symbols. *)
let rec in_expr (e : Expr.t) =
  match e with
  | App ((BitVecLit _ | BitVecOp _), _, _) -> true
  | App (_, es, _) -> List.exists es ~f:in_expr
  | Binder (_, vars, _, body, _) -> in_decls vars || in_expr body

let in_specs = List.exists ~f:(fun (spec : Stmt.spec) -> in_expr spec.spec_form)

(* The statements left out store what they compute in locals, whose types count. *)
let rec in_stmt (s : Stmt.t) =
  match s.stmt_desc with
  | Block block -> List.exists block.block_body ~f:in_stmt
  | Cond c ->
      Option.exists c.cond_test ~f:in_expr || in_stmt c.cond_then || in_stmt c.cond_else
  | Loop l -> in_expr l.loop_test || in_stmt l.loop_prebody || in_stmt l.loop_postbody
  | Basic (Spec (_, spec)) -> in_expr spec.spec_form
  | Basic (Assign assign) -> in_expr assign.assign_rhs
  | Basic (Bind bind) -> in_expr bind.bind_rhs.spec_form
  | Basic _ | StmtExt _ -> false

(** Whether [symbol] involves bit vectors: what others see of it, and of a procedure or
    lemma also its body if [with_body]. *)
let in_symbol ~with_body (symbol : Module.symbol) =
  match symbol with
  | ModDef _ | ModInst _ | MaskDef _ -> false
  | TypeDef td -> Option.exists td.type_def_expr ~f:in_type
  | ConstrDef cd -> in_decls cd.constr_args || in_type cd.constr_return_type
  | DestrDef dd -> in_type dd.destr_arg || in_type dd.destr_return_type
  | FieldDef fd -> in_type fd.field_type
  | VarDef vd -> in_type vd.var_decl.var_type || Option.exists vd.var_init ~f:in_expr
  | CallDef { call_decl; call_def } ->
      in_decls call_decl.call_decl_formals
      || in_decls call_decl.call_decl_returns
      || in_specs call_decl.call_decl_precond
      || in_specs call_decl.call_decl_postcond
      || begin match call_def with
      | FuncDef { func_body; _ } -> Option.exists func_body ~f:in_expr
      | ProcDef { proc_body } ->
          with_body
          && (in_decls call_decl.call_decl_locals || Option.exists proc_body ~f:in_stmt)
      end

(** The obligations of [coverage] whose checks involve bit vectors. *)
let obligations ~(reify : QualIdent.t -> Module.symbol) coverage =
  let used = Hashtbl.create (module QualIdent) in
  let in_used q =
    Hashtbl.find_or_add used q ~default:(fun () -> in_symbol ~with_body:false (reify q))
  in
  List.filter_map coverage ~f:(fun (obligation, covered) ->
      Option.some_if
        (in_symbol ~with_body:true (reify obligation) || Set.exists covered ~f:in_used)
        obligation)
  |> Set.of_list (module QualIdent)
