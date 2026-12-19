(** The equality [==] a module defines for its type [T]. Its fixed contract makes it the
    solver's equality on [T] (see [CallableTyping.equality_contract]), so outside the
    module, [==] on [T] and the values of type [T] in resources, of [own] or as results of
    predicates, may stand for it: the axioms the module gives it, such as extensionality,
    are then triggered only where it is applied. *)

open Base
open Ast

let operator = Ident.make Loc.dummy "==" 0

(** The [==] of the module whose type [T] is [typ], outside that module. *)
let equality_of_type (typ : Type.t) : QualIdent.t option Rewriter.t =
  let open Rewriter.Syntax in
  match typ with
  | App (Var name, [], _) when Ident.equal name.qual_base Predefs.lib_type_rep_type_ident
    -> begin
      let* found =
        Rewriter.resolve_and_find_opt (QualIdent.append (QualIdent.pop name) operator)
      in
      match found with
      | None -> Rewriter.return None
      | Some (equality, _) ->
          (* Within the module, [==] is the solver's equality its contract refers to. *)
          let+ scope = Rewriter.current_scope_id in
          let modul = QualIdent.path equality in
          let within =
            List.is_prefix (QualIdent.to_list scope) ~prefix:modul ~equal:Ident.equal
          in
          Option.some_if (not within) equality
    end
  | _ -> Rewriter.return None

let apply ~loc equality left right =
  Expr.mk_app ~loc ~typ:Type.bool (Var equality) [ left; right ]

(** [resource] with the [args] at the positions [compared] replaced by fresh variables
    equal to them by their type's [==], which are bound existentially. Local variables
    stay, as they already are the values the encoding compares. *)
let compare_args ~loc ~compared ~(resource : Expr.t list -> Expr.t) (args : Expr.t list) =
  let open Rewriter.Syntax in
  let+ replaced =
    Rewriter.List.map
      (List.mapi args ~f:(fun i arg -> (i, arg)))
      ~f:(fun (i, arg) ->
        match arg with
        | _ when not (compared i) -> Rewriter.return (arg, None)
        | Expr.App (Var name, [], _) when QualIdent.is_local name ->
            Rewriter.return (arg, None)
        | _ ->
            let typ = Expr.to_type arg in
            let+ equality = equality_of_type typ in
            begin match equality with
            | None -> (arg, None)
            | Some equality ->
                let held = Type.mk_var_decl ~ghost:true (Ident.fresh loc "value") typ in
                let held_value = Expr.from_var_decl held in
                (held_value, Some (held, apply ~loc equality held_value arg))
            end)
  in
  let args, comparisons = List.unzip replaced in
  match List.filter_opt comparisons with
  | [] -> resource args
  | comparisons ->
      let held, equalities = List.unzip comparisons in
      Expr.mk_binder ~loc Exists held (Expr.mk_and ~loc (resource args :: equalities))

(** If [name] is a predicate, the positions of its results among its arguments: like the
    value of an [own], they are the value of its heap entry, whose arguments are the key.
*)
let predicate_results name : (int -> bool) option Rewriter.t =
  let open Rewriter.Syntax in
  let+ symbol = Rewriter.find name in
  match Rewriter.Symbol.orig_symbol symbol with
  | CallDef { call_decl = { call_decl_kind = Pred | Invariant; call_decl_formals; _ }; _ }
    ->
      let key = List.length call_decl_formals in
      Some (fun i -> i >= key)
  | _ -> None

(* Triggers stay as they are. The values of resources under a quantifier stay too, as
   their witnesses would be functions of the quantified variables. *)
let rec rewrite_expr ~quantified (expr : Expr.t) : Expr.t Rewriter.t =
  let open Rewriter.Syntax in
  match expr with
  | App (Eq, [ left; right ], attr) -> begin
      let* left = rewrite_expr ~quantified left in
      let* right = rewrite_expr ~quantified right in
      let+ equality = equality_of_type (Expr.to_type left) in
      match equality with
      | Some equality -> apply ~loc:attr.expr_loc equality left right
      | None -> App (Eq, [ left; right ], attr)
    end
  | App (Own, args, attr) ->
      let* args = Rewriter.List.map args ~f:(rewrite_expr ~quantified) in
      if quantified then Rewriter.return (Expr.App (Own, args, attr))
      else
        compare_args ~loc:attr.expr_loc
          ~compared:(fun i -> i = 2)
          ~resource:(fun args -> Expr.App (Own, args, attr))
          args
  | App ((Var name as constr), (_ :: _ as args), attr) when not quantified -> begin
      let* args = Rewriter.List.map args ~f:(rewrite_expr ~quantified) in
      let* results = predicate_results name in
      match results with
      | None -> Rewriter.return (Expr.App (constr, args, attr))
      | Some compared ->
          compare_args ~loc:attr.expr_loc ~compared
            ~resource:(fun args -> Expr.App (constr, args, attr))
            args
    end
  | App (constr, args, attr) ->
      let+ args = Rewriter.List.map args ~f:(rewrite_expr ~quantified) in
      Expr.App (constr, args, attr)
  | Binder (kind, variables, triggers, body, attr) ->
      let quantified = quantified || Poly.equal kind Forall in
      let+ body = rewrite_expr ~quantified body in
      Expr.Binder (kind, variables, triggers, body, attr)

let rewrite_module (m : Module.t) : Module.t Rewriter.t =
  Rewriter.Module.rewrite_expressions ~f:(rewrite_expr ~quantified:false) m
