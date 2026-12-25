(** Lifts each comprehension that the SMT encoding cannot express with array map
    combinators into a function defined entry by entry. Runs after witness computation,
    which reads the comprehensions themselves. *)

open Base
open Ast
open Util

(* Helpers are pure functions. Abstract entry views as formals while building a helper,
   and restore the views in its arguments at the statement that calls it. *)
let abstract_resource_views views expr =
  Expr.fold_map
    ~enter:(fun () views _ vars -> ((), views, vars))
    ~app:(fun () views constr args attr ->
      match (constr, args) with
      | ResourceView family, [] ->
          let name = HeapNames.resource_heap_name family in
          let actual = Expr.App (constr, [], attr) in
          let decl =
            Type.mk_var_decl ~loc:(Expr.to_loc actual) name (Expr.to_type actual)
          in
          (Map.set views ~key:name ~data:(decl, actual), Expr.from_var_decl decl)
      | _ -> (views, App (constr, args, attr)))
    ~binder:(fun () views kind vars triggers body attr ->
      (views, Binder (kind, vars, triggers, body, attr)))
    () views expr

let restore_resource_views views expr =
  let substitutions =
    Map.fold views
      ~init:(Map.empty (module QualIdent))
      ~f:(fun ~key ~data:(_, actual) map ->
        Map.set map ~key:(QualIdent.from_ident key) ~data:actual)
  in
  Expr.alpha_renaming expr substitutions

(* Exposes inline wrappers only when their bodies retain the pointwise encoding. *)
let rec pointwise_inline_body seen variable expr =
  let open Rewriter.Syntax in
  if ProgUtils.is_pointwise_body variable expr then Rewriter.return (Some expr)
  else
    match expr with
    | Expr.App (((And | Or | Not | Impl) as constr), args, attr) ->
        let+ args = Rewriter.List.map args ~f:(pointwise_inline_body seen variable) in
        Option.map (Option.all args) ~f:(fun args -> Expr.App (constr, args, attr))
    | Expr.App (Var name, (_ :: _ as args), _) when not (Set.mem seen name) ->
        let* body = Rewriter.inline_func_body name args in
        begin match body with
        | Some body -> pointwise_inline_body (Set.add seen name) variable body
        | None -> Rewriter.return None
        end
    | _ -> Rewriter.return None

let rec lift (expr : expr) : expr Rewriter.t =
  let open Rewriter.Syntax in
  let* expr =
    match expr with
    | Expr.Binder (Compr, [ variable ], triggers, body, attr) ->
        let+ expanded =
          pointwise_inline_body (Set.empty (module QualIdent)) variable.var_name body
        in
        Option.value_map expanded ~default:expr ~f:(fun body ->
            Expr.Binder (Compr, [ variable ], triggers, body, attr))
    | _ -> Rewriter.return expr
  in
  match expr with
  | Binder (Compr, [ v ], trgs, inner_expr, expr_attr)
    when ProgUtils.is_pointwise_body v.var_name inner_expr
         || ProgUtils.is_map_application v.var_name inner_expr ->
      (* Encoded with array map combinators instead, see [SmtLibAst.pr_term]. *)
      let+ inner_expr = lift inner_expr in
      Expr.Binder (Compr, [ v ], trgs, inner_expr, expr_attr)
  | Binder (Compr, v_l, trgs, inner_expr, _expr_attr) ->
      let* _ = Rewriter.add_locals v_l and* inner_expr = lift inner_expr in
      let views, inner_expr =
        abstract_resource_views (Map.empty (module Ident)) inner_expr
      in

      let compr_fn_ident = Ident.fresh_member (Expr.to_loc expr) "compr" in

      let free_vars = Expr.signature inner_expr in
      let free_vars =
        Map.filter_keys free_vars ~f:(fun qual_ident ->
            not
              (List.exists v_l ~f:(fun v_l ->
                   QualIdent.(QualIdent.from_ident v_l.var_name = qual_ident))))
      in

      let formal_var_decls, actual_arg_exprs =
        Map.fold free_vars ~init:([], []) ~f:(fun ~key ~data (formals, actuals) ->
            if QualIdent.is_qualified key then (formals, actuals)
            else
              ( {
                  Type.var_name = QualIdent.unqualify key;
                  var_loc = Expr.to_loc inner_expr;
                  var_type = data;
                  var_const = true;
                  var_ghost = false;
                  var_implicit = false;
                }
                :: formals,
                Expr.set_loc (Expr.mk_var ~typ:data key) (Expr.to_loc inner_expr)
                :: actuals ))
      in

      let ret_var_decl =
        {
          Type.var_name = Ident.fresh (Expr.to_loc expr) "ret";
          var_loc = Expr.to_loc expr;
          var_type = Expr.to_type expr;
          var_const = false;
          var_ghost = false;
          var_implicit = false;
        }
      in

      let ret_typ = Expr.to_type expr in

      let postcond =
        let spec_form =
          (* Type.is_map ret_typ *)
          let var_decl = List.hd_exn v_l in
          let lookup_expr =
            Expr.mk_app ~typ:(Type.map_codom ret_typ) MapLookUp
              [ Expr.from_var_decl ret_var_decl; Expr.from_var_decl var_decl ]
          in
          Expr.mk_binder ~typ:Type.bool ~trigs:[ [ lookup_expr ] ] Forall [ var_decl ]
            (Expr.mk_app ~typ:Type.bool Eq [ inner_expr; lookup_expr ])
        in

        Stmt.mk_spec spec_form
      in

      let call_decl =
        Callable.mk_call_decl ~kind:Func ~name:compr_fn_ident ~loc:(Expr.to_loc expr)
          ~formals:formal_var_decls ~returns:[ ret_var_decl ] ~postcond:[ postcond ]
          ~status:MachineFree ()
      in

      let* current_module_name = Rewriter.current_module_name in
      let compr_fn_qual_ident = QualIdent.append current_module_name compr_fn_ident in
      let compr_fn_def =
        Module.CallDef Callable.{ call_decl; call_def = FuncDef { func_body = None } }
      in

      let* () =
        Rewriter.Logs.debug (fun printers m ->
            m "ComprehensionLifting.lift: compr_fn: %a" printers.pr_symbol compr_fn_def)
      in

      let new_expr =
        Expr.mk_app ~typ:ret_typ ~loc:(Expr.to_loc expr) (Expr.Var compr_fn_qual_ident)
          actual_arg_exprs
      in

      (* TODO: Change Rewriter.introduce_symbol to Rewriter.introduce_typecheck_symbol *)
      let+ _ = Rewriter.introduce_symbol compr_fn_def in
      restore_resource_views views new_expr
  | _ -> Rewriter.Expr.descend expr ~f:lift
