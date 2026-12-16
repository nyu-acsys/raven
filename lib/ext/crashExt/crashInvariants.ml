(** Crash invariants: an invariant's crash part must be durable and follow from its body.
*)

open Base
open Ast
open Util

(** With the lent flag [lent], what the body must entail: some of the flag, and the part
    unless it is set; for a flag lent by key, the part at each key that is not set. Any
    share fixes the flag's value, and only [lend] and [repay] change it, with all of it.
*)
let unless_lent ~loc (lent : expr) (part : expr) : expr =
  let typ = Expr.to_type lent |> Type.set_ghost true in
  let value = Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc "$lent") typ in
  let set = Expr.from_var_decl value in
  let unless guard part = Expr.mk_ite ~loc guard (Expr.mk_bool ~loc true) part in
  let owed =
    match (CrashPoints.keyed_flag lent, part) with
    | true, Binder (Forall, [ key ], trgs, body, attr) ->
        Expr.Binder
          ( Forall,
            [ key ],
            trgs,
            unless (Expr.mk_maplookup ~loc set (Expr.from_var_decl key)) body,
            attr )
    | true, _ ->
        Error.internal_error loc "A crash part lent by key is no quantifier over the key"
    | false, _ -> unless set part
  in
  let share =
    Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc "$share")
      (Type.set_ghost true Type.real)
  in
  let share_expr = Expr.from_var_decl share in
  Expr.mk_binder ~loc ~typ:Type.perm Exists [ value; share ]
    (Expr.mk_and ~loc
       [
         Expr.mk_app ~loc ~typ:Type.perm Own [ lent; set; share_expr ];
         Expr.mk_app ~loc ~typ:Type.bool Lt [ Expr.mk_real ~loc 0.0; share_expr ];
         owed;
       ])

(** For a [token] keyed by [constr] and [key_type], what the body must entail: a fragment
    [set(H)] of the token, and the part at each key not in [H]. No thread claims the part
    at a key whose fragment the invariant holds. *)
let unless_held ~loc (token : expr) (constr, key_type) (part : expr) : expr =
  let set_type = Type.mk_set loc key_type |> Type.set_ghost true in
  let held = Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc "$held") set_type in
  let held_expr = Expr.from_var_decl held in
  (* The quantifier, also under the lent flag's binder of [unless_lent]. *)
  let rec unheld = function
    | Expr.Binder (Forall, [ key ], trgs, body, attr) ->
        let is_held =
          Expr.mk_app ~loc ~typ:Type.bool MapLookUp [ held_expr; Expr.from_var_decl key ]
        in
        Expr.Binder
          ( Forall,
            [ key ],
            trgs,
            Expr.mk_ite ~loc is_held (Expr.mk_bool ~loc true) body,
            attr )
    | Binder (Exists, vars, trgs, App (And, conjuncts, and_attr), attr) ->
        begin match List.rev conjuncts with
        | last :: rest ->
            Binder
              ( Exists,
                vars,
                trgs,
                App (And, List.rev (unheld last :: rest), and_attr),
                attr )
        | [] ->
            Error.internal_error loc "A keyed crash part is no quantifier over the key"
        end
    | _ -> Error.internal_error loc "A keyed crash part is no quantifier over the key"
  in
  let unheld = unheld part in
  let fragment =
    Expr.mk_app ~loc ~typ:Type.perm Own
      [
        token;
        Expr.mk_app ~loc ~typ:(Expr.to_type token) (DataConstr constr) [ held_expr ];
      ]
  in
  Expr.mk_binder ~loc ~typ:Type.perm Exists [ held ]
    (Expr.mk_and ~loc [ fragment; unheld ])

(** The empty fragment [set({})] of a [token] keyed by [constr] and [key_type], which the
    body always has. *)
let empty_fragment ~loc (token : expr) (constr, key_type) : expr =
  let k = Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc "$key") key_type in
  let empty =
    Expr.mk_binder ~loc
      ~typ:(Type.mk_set loc key_type |> Type.set_ghost true)
      Compr [ k ] (Expr.mk_bool ~loc false)
  in
  Expr.mk_app ~loc ~typ:Type.perm Own
    [ token; Expr.mk_app ~loc ~typ:(Expr.to_type token) (DataConstr constr) [ empty ] ]

(** A lemma whose proof obligation is that the body of the invariant [decl] entails its
    crash part. *)
let part_lemma (decl : Callable.call_decl) (part : Stmt.spec) ~(proof : Stmt.t option)
    (body : expr) : unit Rewriter.t =
  let open Rewriter.Syntax in
  let loc = Expr.to_loc part.spec_form in
  let expand = Elaboration.rewrite_inline_preds_expr (Set.empty (module QualIdent)) in
  let* body = expand body in
  let* spec_form = expand part.spec_form in
  let spec_form =
    Option.value_map (CrashPoints.lent_flag decl) ~default:spec_form ~f:(fun lent ->
        unless_lent ~loc lent spec_form)
  in
  let* keyed =
    match CrashPoints.crash_part decl with
    | Some (_, token) ->
        let+ keyed = CrashPoints.keyed_token token in
        Option.map keyed ~f:(fun keyed -> (token, keyed))
    | None -> Rewriter.return None
  in
  let body, spec_form =
    Option.value_map keyed ~default:(body, spec_form) ~f:(fun (token, keyed) ->
        ( Expr.mk_and ~loc [ body; empty_fragment ~loc token keyed ],
          unless_held ~loc token keyed spec_form ))
  in
  (* With a proof, which is not type-checked yet, the formals get their source names. *)
  let formals =
    List.map decl.call_decl_formals ~f:(fun (formal : Type.var_decl) ->
        let var_name =
          if Option.is_some proof then
            Ident.make formal.var_name.ident_loc formal.var_name.ident_name 0
          else formal.var_name
        in
        { formal with var_name; var_implicit = false })
  in
  let renaming =
    List.fold2_exn decl.call_decl_formals formals
      ~init:(Map.empty (module QualIdent))
      ~f:(fun map formal renamed ->
        Map.set map
          ~key:(QualIdent.from_ident formal.var_name)
          ~data:(Expr.from_var_decl renamed))
  in
  let body = Expr.alpha_renaming body renaming in
  let spec_form = Expr.alpha_renaming spec_form renaming in
  let error =
    [
      Stmt.mk_const_spec_error
        (CrashPoints.error_kind, loc, "The invariant may not entail its crash part");
    ]
  in
  let name = Ident.fresh loc (decl.call_decl_name.ident_name ^ "$crash_part") in
  let lemma =
    Callable.mk_call_decl ~kind:Lemma ~name ~loc ~formals
      ~precond:[ Stmt.mk_spec body ]
      ~postcond:[ { part with spec_form; spec_atomic = false; spec_error = error } ]
      ()
  in
  (* Made after elaboration gives assertions their messages: the checked proof gets them. *)
  let check symbol =
    let* symbol = !Rewriter.check_symbol_ref symbol in
    match symbol with
    | Module.CallDef ({ call_def = ProcDef { proc_body = Some body }; _ } as callable) ->
        let+ body = Elaboration.rewrite_stmt_error_msg name body in
        Module.CallDef { callable with call_def = ProcDef { proc_body = Some body } }
    | symbol -> Rewriter.return symbol
  in
  let proof_body = Option.value proof ~default:(Stmt.mk_block_stmt ~loc []) in
  let+ (_ : qual_ident) =
    Rewriter.introduce_typecheck_symbol ~loc ~f:check
      (Module.CallDef
         { call_decl = lemma; call_def = ProcDef { proc_body = Some proof_body } })
  in
  ()

let check_callable (callable : Callable.t) : Callable.t Rewriter.t =
  let open Rewriter.Syntax in
  let decl = callable.call_decl in
  match (CrashPoints.crash_part decl, callable.call_def) with
  | None, _ -> Rewriter.return callable
  | Some (part, _), FuncDef { func_body = Some body } ->
      let* () = Durability.check_condition part in
      let proof =
        List.find_map decl.call_decl_contract_ext ~f:(function
          | CrashPoints.CrashPart { proof; _ } -> proof
          | _ -> None)
      in
      let+ () = part_lemma decl part ~proof body in
      callable
  | Some (part, _), _ ->
      Error.unsupported_error (Expr.to_loc part.spec_form)
        "A crash part of an invariant without a body is not supported yet"
