(** Traversal of guarded and quantified resource assertions. *)

open Base
open Ast
open Expr
open QuantifiedIndex

let rec fold ?(keep_triggered_conjunctions = false) ?cmnt ?spec_error ?spec_source ~loc
    ~combine
    ?(universal_quants : universal_quants =
      { univ_vars = []; triggers = []; context = []; ambient = [] }) (conds : expr list)
    (expr : expr) ~parse_a0 =
  let open Rewriter.Syntax in
  let parse_a =
    fold ~keep_triggered_conjunctions ?cmnt ~loc ?spec_error ?spec_source ~parse_a0
      ~combine
  in
  match expr with
  | App (Ite, [ c; e1; e2 ], expr_attr) ->
      let* stmt1 = parse_a ~universal_quants (c :: conds) e1 in

      let not_c = Expr.mk_not ~loc:(Expr.to_loc c) c in
      let* stmt2 = parse_a ~universal_quants (not_c :: conds) e2 in

      Rewriter.return (combine [ stmt1; stmt2 ])
  | App (Impl, [ c; e2 ], expr_attr) -> parse_a ~universal_quants (c :: conds) e2
  | App (And, e_list, _) ->
      (* Splitting can lose the only term matching a trigger. A trigger in the
         shared guards survives every split, so keep per-conjunct diagnostics. *)
      let in_guards term = List.mem conds term ~equal:Expr.alpha_equal in
      let needs_body trigger = not (List.for_all trigger ~f:in_guards) in
      let* keep =
        if
          keep_triggered_conjunctions
          && List.exists universal_quants.triggers ~f:needs_body
        then ProgUtils.is_expr_pure expr
        else Rewriter.return false
      in
      if keep then
        parse_a0 ?cmnt ?spec_error ?spec_source ~loc universal_quants conds expr
      else
        (* The pure conjuncts that do not mention the quantified variables are context of
         the others. *)
        (* Conjunctions nest, so the facts are those of the whole conjunction. *)
        let rec conjuncts = function
          | Expr.App (And, es, _) -> List.concat_map es ~f:conjuncts
          | e -> [ e ]
        in
        let* facts =
          Rewriter.List.map (List.concat_map e_list ~f:conjuncts) ~f:(fun e ->
              let free = Expr.local_vars e in
              if List.exists universal_quants.univ_vars ~f:(fun (x, _) -> Set.mem free x)
              then Rewriter.return None
              else
                let+ pure = ProgUtils.is_expr_pure e in
                Option.some_if pure e)
        in
        let facts = List.filter_opt facts in
        let universal_quants =
          { universal_quants with context = universal_quants.context @ facts }
        in
        let* stmts_list =
          Rewriter.List.map e_list ~f:(fun e -> parse_a ~universal_quants conds e)
        in

        Rewriter.return (combine stmts_list)
  | Binder (Forall, var_decls, trgs, e, expr_attr) ->
      let universal_quants =
        let new_quants =
          List.map var_decls ~f:(fun var_decl -> (var_decl.var_name, var_decl))
        in
        {
          universal_quants with
          univ_vars = universal_quants.univ_vars @ new_quants;
          triggers =
            (match universal_quants.triggers with
            | [] -> trgs
            | _ ->
                List.concat_map universal_quants.triggers ~f:(fun trigs ->
                    List.map trgs ~f:(fun trg -> trigs @ trg)));
        }
      in

      let* stmt = parse_a ~universal_quants conds e in

      Rewriter.return stmt
  | _ -> parse_a0 ?cmnt ?spec_error ?spec_source ~loc universal_quants conds expr

let parse_a ?keep_triggered_conjunctions ?cmnt ?spec_error ?spec_source ~loc
    ?universal_quants conds expr ~parse_a0 =
  fold ?keep_triggered_conjunctions ?cmnt ?spec_error ?spec_source ~loc ?universal_quants
    ~combine:(Stmt.mk_block_stmt ~loc) conds expr ~parse_a0
