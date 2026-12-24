(** A forward walk over structured code that tracks what holds along its paths, shared by
    the lowering passes that track held resources: the lowering of unfolds and witness
    computation. Each brings its own state: what a basic statement does to it, and how two
    branches join. The walk decides the rest alike for all of them:
    - after [assume false] or [inhale false] no execution continues, so a join takes the
      other branch alone, and the code after it is walked from the empty state;
    - a branch that [cond_if_assumes_false] marks does not continue either;
    - loops and extension statements are walked inside from the empty state, and leave the
      empty state after them. *)

open Base
open Ast

type 's analysis = {
  empty : 's;  (** The state where nothing is known. *)
  basic : 's -> Stmt.t -> (Stmt.t * 's) Rewriter.t;
      (** A reachable basic statement, rewritten, and the state after it. *)
  join : Stmt.cond_desc -> 's -> 's -> 's;
      (** The state after a conditional whose branches both continue. *)
  narrow : Expr.t -> 's -> 's;
      (** The state at the start of a branch taken if the test holds. *)
  boundary : 's -> 's;  (** The state at the start of a branch and after a conditional. *)
}

let is_false (expr : Expr.t) =
  match expr with App (Bool false, [], _) -> true | _ -> false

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

(** [stmt] rewritten by [analysis] from [state], and the state after it: [None] where no
    execution continues. *)
let rec walk (analysis : 's analysis) (state : 's) (stmt : Stmt.t) :
    (Stmt.t * 's option) Rewriter.t =
  let open Rewriter.Syntax in
  match stmt.stmt_desc with
  | Block block ->
      let+ after, body =
        Rewriter.List.fold_left block.block_body ~init:(Some state, [])
          ~f:(fun (before, body) s ->
            let+ s, after =
              walk analysis (Option.value before ~default:analysis.empty) s
            in
            (Option.bind before ~f:(fun _ -> after), s :: body))
      in
      ({ stmt with stmt_desc = Block { block with block_body = List.rev body } }, after)
  | Cond cond ->
      let start test =
        Option.fold test ~init:(analysis.boundary state) ~f:(fun state test ->
            analysis.narrow test state)
      in
      let* cond_then, after_then = walk analysis (start cond.cond_test) cond.cond_then in
      let+ cond_else, after_else =
        walk analysis (start (Option.map cond.cond_test ~f:Expr.mk_not)) cond.cond_else
      in
      let after =
        match (after_then, after_else) with
        | _ when cond.cond_if_assumes_false -> after_else
        | None, after | after, None -> after
        | Some after_then, Some after_else ->
            Some (analysis.join cond after_then after_else)
      in
      ( { stmt with stmt_desc = Cond { cond with cond_then; cond_else } },
        Option.map after ~f:analysis.boundary )
  | Basic (Spec ((Assume | Inhale), spec)) when is_false spec.spec_form ->
      let+ stmt, _ = analysis.basic state stmt in
      (stmt, None)
  | Basic _ ->
      let+ stmt, after = analysis.basic state stmt in
      (stmt, Some after)
  | Loop _ | StmtExt _ ->
      let+ stmt =
        Rewriter.Stmt.descend stmt ~f:(fun s ->
            let+ s, _ = walk analysis analysis.empty s in
            s)
      in
      (stmt, Some analysis.empty)
