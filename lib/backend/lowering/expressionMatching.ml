(** Structural expression matching under binders. *)

open Base
open Ast
open Util

type expr_match = { var_decl : var_decl; expr : expr option }

let match_up_expr ~(printers : Rewriter.printers) (expr1 : expr) (expr2 : expr)
    (vars : var_decl list) : (var_decl * expr) ident_map option =
  (* expr1 is the expr with vars; expr2 is the one to be matched against. An existential
     of expr1 binding vars is matched by its body; any other only by an existential of
     expr2. *)

  (* Return value of None represents that the expressions did not match up *)

  (* Running example:
          expr1: forall a :: f(a) ==> exists b :: e(a, b)
          expr2: forall a1 :: f(a1) ==> e(a1, v)

          vars: [b]
  *)
  Logs.debug (fun m ->
      m "ExpressionMatching.match_up_expr: expr1: %a; expr2: %a" printers.pr_expr expr1
        printers.pr_expr expr2);

  let rec match_up_expr (expr1 : expr) (expr2 : expr) (var_map : expr_match ident_map) :
      expr_match ident_map option =
    (* if Type.((Expr.to_type expr1) <> (Expr.to_type expr2)) then
         (Logs.debug (fun m -> m "ExpressionMatching.match_up_expr: Type mismatch: %a; %a" Type.pr (Expr.to_type expr1) Type.pr (Expr.to_type expr2));
         None)
       else *)
    match (expr1, expr2) with
    | Binder (Exists, v_d1, _, e1, _), _
      when List.for_all v_d1 ~f:(fun vd -> Map.mem var_map vd.var_name) ->
        match_up_expr e1 expr2 var_map
    | Binder (Exists, v_d1, _, e1, _), Binder (Exists, v_d2, _, e2, _)
    | Binder (Compr, v_d1, _, e1, _), Binder (Compr, v_d2, _, e2, _)
    | Binder (Forall, v_d1, _, e1, _), Binder (Forall, v_d2, _, e2, _) ->
        match_binders v_d1 e1 v_d2 e2 var_map
    | App (constr1, exprs1, _), App (constr2, exprs2, _) -> (
        match constr1 with
        | Var qual_ident
          when List.exists (Map.keys var_map) ~f:(fun iden ->
                   QualIdent.equal (QualIdent.from_ident iden) qual_ident) -> (
            let var_iden = QualIdent.to_ident qual_ident in

            let expr_match = Map.find_exn var_map var_iden in
            match expr_match.expr with
            | None ->
                let var_map =
                  Map.set var_map ~key:var_iden
                    ~data:{ expr_match with expr = Some expr2 }
                in

                Some var_map
            | Some e -> if Expr.alpha_equal e expr2 then Some var_map else None)
        | _ ->
            if Expr.equal_constr constr1 constr2 then
              if
                (* Logs.debug (fun m -> m "ExpressionMatching.match_up_expr: expr1: %a; expr2: %a" Expr.pr expr1 Expr.pr expr2); *)
                List.length exprs1 <> List.length exprs2
              then None
              else
                let var_map_optn =
                  List.fold2_exn exprs1 exprs2 ~init:(Some var_map)
                    ~f:(fun var_map_optn e1 e2 ->
                      Option.flat_map var_map_optn ~f:(fun var_map ->
                          match_up_expr e1 e2 var_map))
                in

                var_map_optn
            else
              (* Logs.debug (fun m -> m "ExpressionMatching.match_up_expr: Constructor mismatch: %a; %a" Expr.pr expr1 Expr.pr expr2); *)
              None)
    | _ -> None
  and match_binders v_d1 e1 v_d2 e2 var_map =
    if not (Int.equal (List.length v_d1) (List.length v_d2)) then None
    else
      let typ_check =
        List.for_all2_exn v_d1 v_d2 ~f:(fun vd1 vd2 ->
            Type.equal vd1.var_type vd2.var_type)
      in

      if not typ_check then None
      else
        let renaming_map =
          List.fold2_exn v_d1 v_d2
            ~init:(Map.empty (module QualIdent))
            ~f:(fun renam_map vd1 vd2 ->
              Map.add_exn renam_map
                ~key:(QualIdent.from_ident vd2.var_name)
                ~data:(Expr.from_var_decl vd1))
        in

        (* renaming expr2 to use the same universal quants as expr1 *)
        let e2 = Expr.alpha_renaming e2 renaming_map in

        match_up_expr e1 e2 var_map
  in

  let var_map_optn =
    match_up_expr expr1 expr2
      (Map.of_alist_exn
         (module Ident)
         (List.map vars ~f:(fun var_decl ->
              (var_decl.var_name, { var_decl; expr = None }))))
  in

  match var_map_optn with
  | Some var_map ->
      Some
        (Map.map var_map ~f:(fun { var_decl; expr } ->
             match expr with
             | Some e -> (var_decl, e)
             | None ->
                 Error.internal_error (Expr.to_loc expr1)
                   "expected all variables to be matched up"))
  | None -> None
