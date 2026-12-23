(** Type checking of expressions. *)

open Base
open Ast
open Util
open TypingMonad
open TypingErrors

(** Whether the core's map lookup and update apply to an operand of type [typ]. *)
let is_core_indexable (typ : type_expr) : bool =
  match typ with Type.App ((Map | FinSet | Bot | Any), _, _) -> true | _ -> false

(** Whether [expr], an operand the core indexes, may have a type other than a map; only
    such operands are typed before a construct is offered to the extensions. *)
let may_have_non_map_type (expr : expr) : bool =
  match expr with
  | App ((Var _ | Read | DataDestr _ | TupleLookUp | MapLookUp | Ite | ExprExt _), _, _)
    ->
      true
  | _ -> false

(** The operand that the updates [expr] are applied to, as in `m` of `m[i := a][j := b]`.
*)
let is_update_constr = function
  | Expr.MapUpdate -> true
  | Expr.Var name ->
      QualIdent.is_local name
      && String.equal (Ident.name (QualIdent.unqualify name)) "_[_:=_]"
  | _ -> false

let is_lookup_constr = function
  | Expr.MapLookUp -> true
  | Expr.Var name ->
      QualIdent.is_local name
      && String.equal (Ident.name (QualIdent.unqualify name)) "_[_]"
  | _ -> false

let rec update_root (expr : expr) : expr =
  match expr with
  | App (constr, base :: _, _) when is_update_constr constr -> update_root base
  | _ -> expr

(** A map literal's variable, default and entries, the last first: the parser makes it the
    updates of a comprehension whose variable has no type. *)
let rec map_literal_parts (expr : expr) =
  match expr with
  | App (MapUpdate, [ map; key; value ], _) ->
      Option.map (map_literal_parts map) ~f:(fun (var_decl, default, entries) ->
          (var_decl, default, (key, value) :: entries))
  | Binder (Compr, [ var_decl ], [], default, _) when Type.is_any var_decl.var_type ->
      Some (var_decl, default, [])
  | _ -> None

(** The map literal [expr] with [root] in place of its comprehension. *)
let rec with_map_literal_root (expr : expr) (root : expr) : expr =
  match expr with
  | App (MapUpdate, [ map; key; value ], attr) ->
      App (MapUpdate, [ with_map_literal_root map root; key; value ], attr)
  | _ -> root

let coerce_checked expr target =
  let open Rewriter.Syntax in
  let* speculative = is_speculative in
  if speculative then Rewriter.return expr else ValueCoercions.coerce_expanded expr target

let set_checked_type ?(coerce = true) (expr : expr) (given_typ_lb : type_expr)
    (given_typ_ub : type_expr) (expected_typ : type_expr) : expr t =
  let open Rewriter.Syntax in
  let expected_ghost = Type.is_ghost expected_typ in
  let* given_typ_lb =
    Rewriter.map_errors (TypeExpr.expand_type_expr given_typ_lb)
      ~f:(fun (lbl, _loc, msg) -> (lbl, Expr.to_loc expr, msg))
  and+ given_typ_ub = TypeExpr.expand_type_expr given_typ_ub
  and+ expected_typ = TypeExpr.expand_type_expr expected_typ
  and+ printers = Rewriter.current_printers in
  let _ =
    if
      (not @@ expected_ghost) && (Type.is_ghost given_typ_ub || Type.is_ghost given_typ_lb)
    then ghost_read_error (Expr.to_loc expr)
  in
  let typ = Type.meet given_typ_ub expected_typ |> Type.set_ghost expected_ghost in
  if Type.subtype_of given_typ_lb typ then
    let expr = Expr.set_type expr typ in
    if coerce then coerce_checked expr expected_typ else Rewriter.return expr
  else begin
    Logs.debug (fun m ->
        m
          "ExprTyping.set_checked_type: expr: %a;\n\
          \    given_typ_lb: %a\n\
          \    given_typ_ub: %a\n\
          \    expected_typ: %a"
          printers.pr_expr expr printers.pr_type given_typ_lb printers.pr_type
          given_typ_ub printers.pr_type expected_typ);
    type_mismatch_error_with printers.type_to_string_user (Expr.to_loc expr) expected_typ
      given_typ_ub
  end

(** Reports a trigger in [trgs] that does not mention one of [var_decls], which the
    message calls [kind]s. *)
let check_triggers_mention ~(kind : string) ?(context = "") (var_decls : var_decl list)
    (trgs : expr list list) : unit =
  List.iter trgs ~f:(fun trg ->
      let mentioned =
        List.fold trg
          ~init:(Set.empty (module QualIdent))
          ~f:(fun acc e -> Expr.symbols ~acc e)
      in
      List.iter var_decls ~f:(fun var_decl ->
          if not (Set.mem mentioned (QualIdent.from_ident var_decl.var_name)) then
            trigger_missing_variable_error
              (Expr.to_loc (List.hd_exn trg))
              kind
              (Ident.name var_decl.var_name)
              context))

(** [expr], checked, with its applications of non-recursive inline functions replaced by
    their bodies, as the solver expands them, and whether it had any. *)
let rec expand_inline_functions seen (expr : expr) : (expr * bool) t =
  let open Rewriter.Syntax in
  let inline_body = function
    | Expr.App (Var name, args, _)
      when (not (QualIdent.is_local name)) && not (Set.mem seen name) -> begin
        let* symbol = Rewriter.find name in
        match Rewriter.Symbol.orig_symbol symbol with
        | CallDef
            {
              call_decl =
                {
                  call_decl_kind = Func;
                  call_decl_is_inline = true;
                  call_decl_returns = [ _ ];
                  _;
                };
              call_def = FuncDef { func_body = Some _ };
            } ->
            let+ symbol = Rewriter.Symbol.reify symbol in
            begin match symbol with
            | CallDef
                {
                  call_decl = { call_decl_formals; _ };
                  call_def = FuncDef { func_body = Some body };
                }
              when List.length call_decl_formals = List.length args ->
                let substitution =
                  List.fold2_exn call_decl_formals args
                    ~init:(Map.empty (module QualIdent))
                    ~f:(fun map (formal : var_decl) arg ->
                      Map.set map ~key:(QualIdent.from_ident formal.var_name) ~data:arg)
                in
                Some (name, Expr.alpha_renaming body substitution)
            | _ -> None
            end
        | _ -> Rewriter.return None
      end
    | _ -> Rewriter.return None
  in
  let* body = inline_body expr in
  match body with
  | Some (name, body) ->
      let+ body, _ = expand_inline_functions (Set.add seen name) body in
      (body, true)
  | None ->
      begin match expr with
      | App (constr, args, attr) ->
          let+ expanded = Rewriter.List.map args ~f:(expand_inline_functions seen) in
          (Expr.App (constr, List.map expanded ~f:fst, attr), List.exists expanded ~f:snd)
      | Binder _ -> Rewriter.return (expr, false)
      end

(** What makes [term] unusable as a pattern for the solver: a Boolean connective, a
    conditional or a binder. *)
let rec invalid_pattern = function
  | Expr.App (And, _, _) -> Some "the connective &&"
  | App (Or, _, _) -> Some "the connective ||"
  | App (Not, _, _) -> Some "the connective !"
  | App (Impl, _, _) -> Some "the connective ==>"
  | App (Ite, _, _) -> Some "a conditional"
  | Binder _ -> Some "a quantifier"
  | App (_, args, _) -> List.find_map args ~f:invalid_pattern

(** Reports a trigger in [trgs] that the solver cannot use as a pattern as written. *)
let check_trigger_patterns (trgs : expr list list) : unit =
  List.iter trgs ~f:(fun trg ->
      List.iter trg ~f:(fun term ->
          Option.iter (invalid_pattern term) ~f:(fun what ->
              trigger_pattern_error (Expr.to_loc term) what "")))

(** Reports a trigger in [trgs] that the solver cannot use as a pattern once the inline
    functions it applies are expanded, or that then drops a variable of [var_decls].
    Inline functions may be defined after their uses, so this runs once their bodies are
    checked. *)
let check_expanded_triggers (var_decls : var_decl list) (trgs : expr list list) : unit t =
  let open Rewriter.Syntax in
  let context = " once inline functions are expanded" in
  Rewriter.List.iter trgs ~f:(fun trg ->
      let+ expanded =
        Rewriter.List.map trg ~f:(expand_inline_functions (Set.empty (module QualIdent)))
      in
      if List.exists expanded ~f:snd then begin
        List.iter2_exn trg expanded ~f:(fun term (expanded, _) ->
            Option.iter (invalid_pattern expanded) ~f:(fun what ->
                trigger_pattern_error (Expr.to_loc term) what context));
        check_triggers_mention ~kind:"variable" ~context var_decls
          [
            List.map2_exn trg expanded ~f:(fun term (expanded, _) ->
                Expr.set_loc expanded (Expr.to_loc term));
          ]
      end)

(** Runs [check_expanded_triggers] on the binders of [expr]. *)
let rec check_expanded_triggers_in (expr : expr) : unit t =
  let open Rewriter.Syntax in
  match expr with
  | Expr.Binder (_, var_decls, trgs, body, _) ->
      let* () = check_expanded_triggers var_decls trgs in
      check_expanded_triggers_in body
  | App (_, args, _) -> Rewriter.List.iter args ~f:check_expanded_triggers_in

(** Checks the value assigned to [target], retaining the destination's declared type. *)
let check_assignment_target (target : expr) (source_type : type_expr) : expr t =
  let open Rewriter.Syntax in
  let+ _ =
    set_checked_type ~coerce:false target source_type source_type (Expr.to_type target)
  in
  target

(** The width of [typ] if it is a bit vector type. *)
let bitvec_width (typ : type_expr) : int option t =
  let open Rewriter.Syntax in
  let+ typ = TypeExpr.expand_type_expr typ in
  match typ with App (BitVec width, [], _) -> Some width | _ -> None

(** The integer literal [value] as a bit vector of [width]: a negative value modulo
    [2^width]. *)
let bitvec_value loc (value : Z.t) (width : int) : Z.t =
  if Z.sign value < 0 then Z.erem value (Z.shift_left Z.one width)
  else if Z.numbits value > width then bitvec_literal_range_error loc value width
  else value

(** Whether [expr] is an integer literal, as [1] or [-1]. *)
let is_integer_literal : expr -> bool = function
  | App (Int _, [], _) | App (Uminus, [ App (Int _, [], _) ], _) -> true
  | _ -> false

(** Infers and checks the type of [expr] against [expected_typ]. [allow_proc_call] permits
    a call of a procedure or lemma, which may occur only as the right-hand side of an
    assignment. *)
let rec check ?(allow_proc_call = false) ?(contextual = false) (expr : expr)
    (expected_typ : type_expr) : expr t =
  let open Rewriter.Syntax in
  let* () =
    Rewriter.Logs.debug (fun printers m ->
        m "ExprTyping.check: %a; expected: %a is ghost: %b" printers.pr_expr expr
          printers.pr_type expected_typ (Type.is_ghost expected_typ))
  in
  match Expr.to_type_annot expr with
  | Some annot_typ ->
      (* `(e: T)`: checks `e` against the annotation `T`, then the result against
         [expected_typ]. *)
      let* annot_typ = TypeExpr.check annot_typ in
      let annot_typ = annot_typ |> Type.set_ghost_to expected_typ in
      let* e =
        check ~allow_proc_call ~contextual (Expr.set_type_annot expr None) annot_typ
      in
      let actual_typ = Expr.to_type e in
      set_checked_type e actual_typ actual_typ expected_typ
  | None when Option.is_some (map_literal_parts expr) ->
      check_map_literal expr expected_typ
  | None -> (
      match expr with
      | App (constr, expr_list, expr_attr) -> (
          (* An extension may claim a core construct first. *)
          let* claimed = claim_core_app constr expr_list expr_attr expected_typ in
          match claimed with
          | Some expr -> Rewriter.return expr
          | None -> (
              match (constr, expr_list) with
              (* Constants *)
              | (Null | Real _ | Int _ | Bool _ | Empty), [] -> (
                  let* width =
                    match constr with
                    | Int _ -> bitvec_width expected_typ
                    | _ -> Rewriter.return None
                  in
                  match (constr, width) with
                  (* An integer literal where a bit vector is expected *)
                  | Int value, Some width ->
                      let typ = Type.bitvec width in
                      set_checked_type
                        (App
                           ( BitVecLit (bitvec_value (Expr.to_loc expr) value width, width),
                             [],
                             expr_attr ))
                        typ typ expected_typ
                  | _ ->
                      let given_type_lb, given_type_ub =
                        match constr with
                        | Null -> (Type.ref, Type.ref)
                        | Real _ -> (Type.real, Type.real)
                        | Int _ -> (Type.int, Type.int)
                        | Bool _ -> (Type.bool, Type.bool)
                        | Empty ->
                            ( Type.(mk_finset (Expr.to_loc expr) any),
                              Type.(mk_finset (Expr.to_loc expr) bot) )
                        | _ -> assert false
                      in
                      set_checked_type expr given_type_lb given_type_ub expected_typ)
              | (Null | Real _ | Int _ | Bool _ | Empty), _expr_list ->
                  constr_arity_error (Expr.to_loc expr) constr "no arguments"
              | BitVecLit (_, width), [] ->
                  let typ = Type.bitvec width in
                  set_checked_type expr typ typ expected_typ
              | BitVecLit _, _expr_list ->
                  constr_arity_error (Expr.to_loc expr) constr "no arguments"
              | BitVecOp op, args when List.length args = Expr.bv_op_arity op ->
                  check_bitvec_op op args expr_attr expected_typ
              | BitVecOp op, _expr_list ->
                  constr_arity_error (Expr.to_loc expr) constr
                    (if Expr.bv_op_arity op = 1 then "exactly one argument"
                     else "exactly two arguments")
              (* Variables, fields, and call expressions *)
              | Var qual_ident, args_list ->
                  check_var qual_ident args_list expr_attr expr expected_typ
                    ~allow_proc_call ~contextual
              (* Enumeration literals, as calls of their library functions *)
              | Enumeration opener, entries ->
                  let loc = Expr.to_loc expr in
                  let call name args =
                    Expr.mk_app ~loc ~typ:Type.any
                      (Var (QualIdent.from_ident (Ident.make loc name 0)))
                      args
                  in
                  let singleton e =
                    call (Expr.enumeration_name opener ~singleton:true) [ e ]
                  in
                  let expanded =
                    match entries with
                    | [] -> call (Expr.enumeration_name opener ~singleton:false) []
                    | [ e ] -> singleton e
                    | e :: rest ->
                        let literal entries =
                          Expr.mk_app ~loc ~typ:Type.any (Enumeration opener) entries
                        in
                        call "++" [ literal [ e ]; literal rest ]
                  in
                  let* typed = check ~contextual:true expanded expected_typ in
                  let* speculative = is_speculative in
                  if speculative then
                    Rewriter.return (Expr.set_type expr (Expr.to_type typed))
                  else Rewriter.return typed
              (* Unary expressions *)
              | Uminus, [ expr_arg ] ->
                  let* width = bitvec_width expected_typ in
                  let* expr_arg = check_arithmetic_operand expr_arg width expected_typ in
                  let typ = Expr.to_type expr_arg in
                  set_checked_type
                    (App (Uminus, [ expr_arg ], expr_attr))
                    typ typ expected_typ
              | Not, [ expr_arg ] ->
                  let given_type_ub = Type.bool |> Type.set_ghost_to expected_typ in
                  let* expr_arg = check expr_arg given_type_ub in
                  let given_type_lb = Expr.to_type expr_arg in
                  set_checked_type
                    (App (constr, [ expr_arg ], expr_attr))
                    given_type_lb given_type_lb expected_typ
              | (Not | Uminus), _expr_list ->
                  constr_arity_error (Expr.to_loc expr) constr "exactly one argument"
              | ToReal, [ expr_arg ] ->
                  let* expr_arg =
                    check expr_arg (Type.set_ghost_to expected_typ Type.int)
                  in
                  set_checked_type
                    (App (ToReal, [ expr_arg ], expr_attr))
                    Type.real Type.real expected_typ
              | ToReal, _ -> to_real_arity_error (Expr.to_loc expr)
              (* Binary expressions *)
              | ( ( TupleLookUp | MapLookUp | Plus | Minus | Mult | Div | Mod | Gt | Lt
                  | Geq | Leq | And | Or | Impl | Eq ),
                  [ expr1; expr2 ] ) ->
                  check_binary expr1 expr2 constr expr_attr expected_typ
              | ( ( TupleLookUp | MapLookUp | Plus | Minus | Mult | Div | Mod | And | Or
                  | Impl | Eq | Gt | Lt | Geq | Leq ),
                  _expr_list ) ->
                  constr_arity_error (Expr.to_loc expr) constr "exactly two arguments"
              (* Ternary expressions *)
              | (Ite | MapUpdate), [ expr1; expr2; expr3 ] ->
                  check_ternary expr1 expr2 expr3 constr expr_attr expr expected_typ
              | (Ite | MapUpdate), _expr_list ->
                  constr_arity_error (Expr.to_loc expr) constr "exactly three arguments"
              (* Ownership predicates *)
              | Own, arg_list -> check_own arg_list constr expr_attr expr expected_typ
              | AUPred call_name, [ token; args_tuple ] ->
                  check_au_pred call_name token args_tuple expr_attr expr expected_typ
              | AUPred _, _ -> au_pred_arity_error (Expr.to_loc expr)
              | AUPredCommit call_name, [ token; args_tuple; rets_tuple ] ->
                  check_au_pred_commit call_name token args_tuple rets_tuple expr_attr
                    expr expected_typ
              | AUPredCommit _, _ -> au_pred_commit_arity_error (Expr.to_loc expr)
              (* Data constructor expressions *)
              | DataConstr constr_ident, args_list ->
                  check_data_constr constr_ident args_list constr expr_attr expr
                    expected_typ
              (* Constructor tests *)
              | DataTest constr_ident, [ arg ] ->
                  let loc = QualIdent.to_loc constr_ident in
                  let* constr_ident, symbol = Rewriter.resolve_and_find constr_ident in
                  let* symbol = Rewriter.Symbol.reify symbol in
                  let constructor =
                    match symbol with
                    | ConstrDef constructor -> constructor
                    | _ -> expected_data_constructor_error loc
                  in
                  let* arg =
                    check arg
                      (constructor.constr_return_type |> Type.set_ghost_to expected_typ)
                  in
                  set_checked_type
                    (App (DataTest constr_ident, [ arg ], expr_attr))
                    Type.bool Type.bool expected_typ
              | DataTest _, _ ->
                  constr_arity_error (Expr.to_loc expr) constr "exactly one argument"
              (* Data destructor expressions *)
              | DataDestr destr_qual_ident, [ expr1 ] ->
                  let loc = QualIdent.to_loc destr_qual_ident in
                  let* destr_qual_ident, destr =
                    let* destr_qual_ident, symbol =
                      Rewriter.resolve_and_find destr_qual_ident
                    in
                    let+ symbol = Rewriter.Symbol.reify symbol in
                    match symbol with
                    | DestrDef destr -> (destr_qual_ident, destr)
                    | _tp_env -> expected_data_destructor_error loc
                  in
                  let* expr1 =
                    check expr1 (destr.destr_arg |> Type.set_ghost_to expected_typ)
                  in
                  let given_typ = destr.destr_return_type in
                  let expr =
                    Expr.App (DataDestr destr_qual_ident, [ expr1 ], expr_attr)
                  in
                  set_checked_type expr given_typ given_typ expected_typ
              | DataDestr _, _ ->
                  constr_arity_error (Expr.to_loc expr) constr "exactly one argument"
              (* Read expressions *)
              | Read, [ expr1; App (Var field_ident, [], expr_attr') ] ->
                  check_read expr1 field_ident expr_attr expr expected_typ
              | Read, _expr_list ->
                  constr_arity_error (Expr.to_loc expr) constr "exactly two arguments"
              | ResourceView _, _ ->
                  Error.internal_error (Expr.to_loc expr)
                    "Resource views are introduced after typechecking"
              (* Tuple expressions *)
              | Tuple, elem_expr_list ->
                  let typed_elem_expr_list =
                    match expected_typ with
                    | App (Prod, ts, _) -> (
                        List.zip elem_expr_list ts |> function
                        | Ok res -> res
                        | _ ->
                            tuple_arg_mismatch_error (Expr.to_loc expr) (List.length ts))
                    | _ ->
                        List.map
                          ~f:(fun e -> (e, Type.any |> Type.set_ghost_to expected_typ))
                          elem_expr_list
                  in
                  let* elem_expr_list, elem_types =
                    Rewriter.List.fold_right typed_elem_expr_list
                      ~f:(fun (mexpr, mtyp) (elem_expr_list, elem_types) ->
                        let+ mexpr = check mexpr mtyp in
                        (mexpr :: elem_expr_list, Expr.to_type mexpr :: elem_types))
                      ~init:([], [])
                  in
                  let given_typ = Type.mk_prod (Expr.to_loc expr) elem_types in
                  let expr = Expr.App (Tuple, elem_expr_list, expr_attr) in
                  set_checked_type expr given_typ given_typ expected_typ
              (* Extension expressions *)
              | ExprExt expr_ext, expr_list ->
                  let* ext_hooks = Rewriter.current_ext_hooks in
                  (* The extension's own operands are typed as speculatively as the construct. *)
                  let* depth = speculative_depth in
                  lift
                    (ext_hooks.type_check_expr expr_ext expr_list expr_attr expected_typ
                       {
                         set_checked_type =
                           (fun e lb ub exp ->
                             run_typing_at depth (set_checked_type e lb ub exp));
                         check_expr = (fun e exp -> run_typing_at depth (check e exp));
                         type_mismatch_error;
                         expand_type_expr =
                           (fun tp -> run_typing (TypeExpr.expand_type_expr tp));
                       })))
      (* Quantifiers and comprehensions *)
      | Binder (binder, var_decl_list, trgs, inner_expr, expr_attr) ->
          check_binder binder var_decl_list trgs inner_expr expr_attr expr expected_typ)

(** The application of [op] to [args], all of them bit vectors of one width. *)
and check_bitvec_op (op : Expr.bv_op) (args : expr list) (expr_attr : Expr.expr_attr)
    (expected_typ : type_expr) : expr t =
  let open Rewriter.Syntax in
  let* args, width =
    Rewriter.List.fold_left args ~init:([], None) ~f:(fun (checked, width) arg ->
        let operand_typ =
          Option.value_map width ~default:Type.any ~f:Type.bitvec
          |> Type.set_ghost_to expected_typ
        in
        let* arg = check arg operand_typ in
        let+ typ = TypeExpr.expand_type_expr (Expr.to_type arg) in
        match typ with
        | App (BitVec width, [], _) -> (arg :: checked, Some width)
        | _ -> bitvec_operand_error (Expr.to_loc arg) (Expr.bv_op_to_string op) typ)
  in
  let width = Option.value_exn width in
  let given_typ = if Expr.bv_op_is_predicate op then Type.bool else Type.bitvec width in
  set_checked_type
    (App (BitVecOp op, List.rev args, expr_attr))
    given_typ given_typ expected_typ

(** A variable, field, or a call of the callable [qual_ident] with [args_list]. *)
and check_var (qual_ident : qual_ident) (args_list : expr list)
    (expr_attr : Expr.expr_attr) (expr : expr) (expected_typ : type_expr)
    ~(allow_proc_call : bool) ~(contextual : bool) : expr t =
  let open Rewriter.Syntax in
  let name = qual_ident in
  let* resolved =
    CallResolution.resolve_opt ~check_expr:check ~claimed_location ~loc:(Expr.to_loc expr)
      ~name:qual_ident ~args:args_list ~expected:expected_typ ~contextual ()
  in
  match resolved with
  | None ->
      (* Unresolved. While speculating, this gives `Bot`, as an
                         underdetermined literal does, so that the enclosing call decides;
                         otherwise it is an unknown identifier. *)
      let* speculative = is_speculative in
      if speculative then set_checked_type expr Type.bot Type.bot expected_typ
      else
        let* _ = Rewriter.resolve_and_find qual_ident in
        Error.internal_error (Expr.to_loc expr)
          "Rewriter.resolve_and_find unexpectedly succeeded after \
           ImplicitInstantiation.resolve_or_implicit_opt failed"
  | Some (Primitive (primitive, signature)) ->
      let args_list, context =
        match signature with
        | None -> (args_list, expected_typ)
        | Some (parameters, result) ->
            let args_list =
              List.map2_exn args_list parameters ~f:(fun arg typ ->
                  Expr.set_type_annot arg (Some (Type.set_ghost_to expected_typ typ)))
            in
            (args_list, Type.set_ghost_to expected_typ result)
      in
      let* expr =
        match primitive with
        | Core constr -> check (Expr.App (constr, args_list, expr_attr)) context
        | Finset -> check_finset args_list expr_attr context
      in
      let typ = Expr.to_type expr in
      set_checked_type expr typ typ expected_typ
  | Some (Symbol (qual_ident, symbol, selected_return)) -> (
      let* symbol = Rewriter.Symbol.reify symbol in
      let* () = record_reference ~name ~target:qual_ident symbol in
      match symbol with
      | ConstrDef _constr ->
          check (App (DataConstr qual_ident, args_list, Expr.attr_of expr)) expected_typ
      | CallDef callable ->
          let callable_decl = Callable.to_decl callable in
          let* _ =
            match callable_decl.call_decl_kind with
            | (Proc | Lemma) when not allow_proc_call ->
                proc_call_in_expression_error (Expr.to_loc expr)
                  (match callable_decl.call_decl_kind with
                  | Proc -> "Procedure"
                  | _ -> "Lemma")
                  callable_decl.call_decl_name
            | _ -> Rewriter.return ()
          in
          let* is_ghost_scope = Rewriter.is_ghost_scope in
          let is_ghost_scope =
            is_ghost_scope
            ||
            match callable_decl.call_decl_kind with
            | Lemma | Pred | Invariant -> true
            | Func -> expected_typ |> Type.is_ghost
            | _ -> false
          in
          let* speculative = is_speculative in
          (* A selected overload already checked argument evidence. Elaborating it again
             while gathering evidence duplicates every nested call's traversal. *)
          let* args_list =
            if speculative && Option.is_some selected_return then
              Rewriter.return args_list
            else check_args (Expr.to_loc expr) is_ghost_scope callable_decl args_list
          in
          (* The reified signature has concrete reps; candidate returns may be virtual. *)
          let given_typ = Callable.return_type callable_decl in
          let expr = Expr.App (Var qual_ident, args_list, expr_attr) in
          let coerce =
            match callable_decl.call_decl_kind with Proc | Lemma -> false | _ -> true
          in
          set_checked_type ~coerce expr given_typ given_typ expected_typ
      | VarDef _ | FieldDef _ ->
          let given_typ =
            match (symbol, args_list) with
            | VarDef var_def, [] -> var_def.var_decl.var_type
            | FieldDef field_def, [] -> field_def.field_type
            | _ -> not_callable_error (Expr.to_loc expr) qual_ident
          in
          let expr = Expr.App (Var qual_ident, [], expr_attr) in
          set_checked_type expr given_typ given_typ expected_typ
      | _ -> expected_identifier_error (Expr.to_loc expr) qual_ident)

(** Native empty and singleton finite-set construction. *)
and check_finset args (expr_attr : Expr.expr_attr) expected_typ =
  let open Rewriter.Syntax in
  match args with
  | [] -> check (Expr.App (Empty, [], expr_attr)) expected_typ
  | [ element ] ->
      let expected_element =
        match expected_typ with
        | Type.App (FinSet, [ element ], _)
        | Type.App (Map, [ element; Type.App (Bool, [], _) ], _) ->
            element
        | _ -> Type.any
      in
      let* element = check element (Type.set_ghost_to expected_typ expected_element) in
      let element_type =
        if Type.equal expected_element Type.any then Expr.to_type element
        else expected_element
      in
      let typ = Type.finset_typed element_type in
      let loc = expr_attr.expr_loc in
      let empty = Expr.mk_app ~loc ~typ Empty [] in
      let expr =
        Expr.App (MapUpdate, [ empty; element; Expr.mk_bool ~loc true ], expr_attr)
      in
      set_checked_type expr typ typ expected_typ
  | _ -> finset_arity_error expr_attr.expr_loc

(** [expr], an operand of [+], [-], [*] or unary [-], checked as a bit vector of [width]
    if given, else as a number or a bit vector. *)
and check_arithmetic_operand (expr : expr) (width : int option) (expected_typ : type_expr)
    : expr t =
  let open Rewriter.Syntax in
  match width with
  | Some width -> check expr (Type.bitvec width |> Type.set_ghost_to expected_typ)
  | None -> (
      let* checked = check expr (Type.any |> Type.set_ghost_to expected_typ) in
      let* typ = TypeExpr.expand_type_expr (Expr.to_type checked) in
      match typ with
      | App ((Int | Real | Num | Bot | BitVec _), [], _) -> Rewriter.return checked
      | _ -> check expr (Type.num |> Type.set_ghost_to expected_typ))

(** A binary operation. *)
and check_binary (expr1 : expr) (expr2 : expr) (constr : Expr.constr)
    (expr_attr : Expr.expr_attr) (expected_typ : type_expr) : expr t =
  let open Rewriter.Syntax in
  (* infer and propagated expected type of expr1 *)
  let expected_typ1 =
    let ty =
      match constr with
      | TupleLookUp -> Type.(any)
      | MapLookUp -> Type.(map bot expected_typ)
      | Plus | Minus | Mult | Div | Mod | Gt | Lt | Geq | Leq -> Type.num
      | And | Or -> Type.perm
      | Impl -> Type.bool (* antecedent must be pure *)
      | Eq -> Type.any
      | _ -> assert false
    in
    ty |> Type.set_ghost_to expected_typ
  in
  let is_arithmetic = match constr with Plus | Minus | Mult -> true | _ -> false in
  let* expr1 =
    if is_arithmetic then
      let* width = bitvec_width expected_typ in
      check_arithmetic_operand expr1 width expected_typ
    else check expr1 expected_typ1
  in
  let typ1 = Expr.to_type expr1 in
  (* infer and propagated expected type of expr2 *)
  let expected_typ2 =
    let ty =
      match constr with
      | TupleLookUp -> Type.int
      | MapLookUp -> Type.map_dom typ1
      | Plus | Minus | Mult | Div | Mod | Gt | Lt | Geq | Leq -> Type.num
      | Eq -> (
          (* Widened, so that either side may be the finite set: the two sides
                     are then typed at their join below. *)
          match typ1 with
          | App (FinSet, [ elem ], _) -> Type.set_typed elem
          | App ((Int | Real), [], _) -> Type.num
          | _ -> typ1)
      | And | Or | Impl -> Type.perm
      | _ -> assert false
    in
    ty |> Type.set_ghost_to expected_typ
  in
  let* expr1, expr2 =
    (* Bit vectors take only bit vectors of their width, but for integer literals. *)
    let literal1 = is_integer_literal expr1 in
    if is_arithmetic || (Poly.equal constr Eq && literal1) then
      let* width1 = bitvec_width typ1 in
      if (is_arithmetic && Option.is_some width1) || literal1 then
        let* expr2 = check_arithmetic_operand expr2 width1 expected_typ in
        let* width2 = bitvec_width (Expr.to_type expr2) in
        match (width1, width2) with
        | None, Some width2 ->
            let+ expr1 =
              check expr1 (Type.bitvec width2 |> Type.set_ghost_to expected_typ)
            in
            (expr1, expr2)
        | _ -> Rewriter.return (expr1, expr2)
      else
        let+ expr2 = check expr2 expected_typ2 in
        (expr1, expr2)
    else
      let+ expr2 = check expr2 expected_typ2 in
      (expr1, expr2)
  in
  let typ1 = Expr.to_type expr1 in
  let typ2 = Expr.to_type expr2 in

  (* backpropagate typ2 to expr1 if needed *)
  let expected_typ1 =
    let ty =
      match constr with
      | TupleLookUp ->
          let idx = Expr.to_int expr2 in
          begin match typ1 with
          | App (Prod, ts, _) when idx < List.length ts && idx >= 0 -> typ1
          | App (Prod, ts, _) ->
              tuple_index_error (Expr.to_loc expr2) idx typ1 (List.length ts)
          | App _ -> expected_product_type_error (Expr.to_loc expr1) typ1
          end
      | MapLookUp -> Type.(map typ2 (Type.map_codom typ1))
      | Plus | Minus | Mult | Div | Mod | Eq | Gt | Lt | Geq | Leq -> Type.join typ1 typ2
      | And | Or | Impl -> Type.perm
      | _ -> assert false
    in
    ty |> Type.set_ghost_to expected_typ
  in
  let* expr1 =
    match constr with
    (* The left operand already meets this fixed bound; its inferred [Bool]
       type need not become [Perm]. *)
    | And | Or | Impl -> Rewriter.return expr1
    | _ ->
        if Type.equal expected_typ1 typ1 then Rewriter.return expr1
        else check expr1 expected_typ1
  in
  let* expr2 =
    match constr with
    | Plus | Minus | Mult | Div | Mod | Eq | Gt | Lt | Geq | Leq ->
        coerce_checked expr2 expected_typ1
    | _ -> Rewriter.return expr2
  in

  let expected_typ =
    let ty =
      if not @@ Type.is_any expected_typ then expected_typ
      else
        match constr with
        | TupleLookUp -> Type.tuple_lookup typ1 (Expr.to_int expr2)
        | MapLookUp -> Type.map_codom typ1
        | Plus | Minus | Mult | Div | Mod -> Type.join typ1 typ2
        | And | Or | Impl -> expected_typ
        | Eq | Gt | Lt | Geq | Leq -> Type.bool
        | _ -> assert false
    in
    ty |> Type.set_ghost_to expected_typ
  in

  (* recompute expr and check against its expected type *)
  let given_typ_lb, given_typ_ub =
    match constr with
    | TupleLookUp ->
        let typ = Type.tuple_lookup typ1 (Expr.to_int expr2) in
        (typ, typ)
    | MapLookUp ->
        let typ = expr1 |> Expr.to_type |> Type.map_codom in
        (typ, typ)
    | Plus | Minus | Mult | Div | Mod ->
        let typ = Type.join (Expr.to_type expr1) (Expr.to_type expr2) in
        (typ, typ)
    | And | Or | Impl ->
        let typ = expr1 |> Expr.to_type in
        (Type.join typ typ2, Type.join typ typ2)
    | Eq | Gt | Lt | Geq | Leq -> (Type.bool, Type.bool)
    | _ -> assert false
  in
  set_checked_type
    (App (constr, [ expr1; expr2 ], expr_attr))
    given_typ_lb given_typ_ub expected_typ

(** A conditional or a map update. *)
and check_ternary (expr1 : expr) (expr2 : expr) (expr3 : expr) (constr : Expr.constr)
    (expr_attr : Expr.expr_attr) (expr : expr) (expected_typ : type_expr) : expr t =
  let open Rewriter.Syntax in
  (* infer and propagate expected type of expr1 *)
  let expected_typ1 =
    let ty =
      match constr with
      | Ite -> Type.bool
      | MapUpdate -> Type.(map bot any)
      | _ -> assert false
    in
    ty |> Type.set_ghost_to expected_typ
  in
  let* expr1 = check expr1 expected_typ1 in
  let typ1 = Expr.to_type expr1 in
  (* infer and propagate expected type of expr2 *)
  let expected_typ2 =
    let ty =
      match constr with
      | Ite -> expected_typ
      | MapUpdate -> Type.map_dom typ1
      | _ -> assert false
    in
    ty |> Type.set_ghost_to expected_typ
  in
  let* expr2 = check expr2 expected_typ2 in
  let typ2 = Expr.to_type expr2 in
  (* infer and propagate expected type of expr3 *)
  let expected_typ3 =
    let ty =
      match constr with
      | Ite -> expected_typ
      | MapUpdate -> Type.map_codom typ1
      | _ -> assert false
    in
    ty |> Type.set_ghost_to expected_typ
  in
  let* expr3 = check expr3 expected_typ3 in
  let typ3 = Expr.to_type expr3 in
  (* backpropagate typ3 to expr2 if needed *)
  let expected_typ2 =
    let ty =
      match constr with
      | Ite -> Type.join typ2 typ3
      | MapUpdate -> typ2
      | _ -> assert false
    in
    ty |> Type.set_ghost_to expected_typ
  in
  let* expr2 =
    if Type.equal expected_typ2 typ2 then Rewriter.return expr2
    else check expr2 expected_typ2
  in
  let typ2 = Expr.to_type expr2 in
  let* expr3 =
    match constr with
    | Ite -> coerce_checked expr3 expected_typ2
    | _ -> Rewriter.return expr3
  in
  let typ3 = Expr.to_type expr3 in
  (* backpropagate typ3 and typ2 to expr1 if needed *)
  let expected_typ1 =
    let ty =
      match constr with
      | Ite -> Type.bool
      | MapUpdate ->
          let codomain = Type.map_codom typ1 in
          let codomain =
            if Type.contains_bot codomain then typ3 else Type.join codomain typ3
          in
          Type.map typ2 codomain
      | _ -> assert false
    in
    ty |> Type.set_ghost_to expected_typ
  in
  let* expr1 =
    if Type.equal expected_typ1 typ1 then Rewriter.return expr1
    else check expr1 expected_typ1
  in
  let typ1 = Expr.to_type expr1 in
  (* recompute expr and check against its expected type *)
  let given_typ_lb, given_typ_ub =
    match constr with
    | Ite ->
        let typ = Type.join typ2 typ3 in
        (typ, typ)
    | MapUpdate -> (typ1, typ1)
    | _ -> assert false
  in
  let expr = Expr.App (constr, [ expr1; expr2; expr3 ], expr_attr) in
  set_checked_type expr given_typ_lb given_typ_ub expected_typ

(** An ownership predicate. *)
and check_own (arg_list : expr list) (constr : Expr.constr) (expr_attr : Expr.expr_attr)
    (expr : expr) (expected_typ : type_expr) : expr t =
  let open Rewriter.Syntax in
  let* arg_list =
    match arg_list with
    | location :: rest ->
        let+ location = claimed_location location in
        location :: rest
    | [] -> Rewriter.return []
  in
  let* expr1, expr2, expr3, expr4_opt =
    match arg_list with
    | (App (Read, [ expr1; (App (Var qual_ident, [], expr_attr') as expr2) ], _) as expr12)
      :: expr3 :: expr4_opt -> begin
        let* qual_ident, symbol = Rewriter.resolve_and_find qual_ident in
        let+ symbol = Rewriter.Symbol.reify symbol in
        match symbol with
        | FieldDef _ -> (expr1, expr2, expr3, expr4_opt)
        | _ -> (
            match expr4_opt with
            | expr41 :: expr4_opt -> (expr12, expr3, expr41, expr4_opt)
            | _ -> expected_field_location_error (Expr.to_loc expr12))
      end
    | expr1 :: (App (Var qual_ident, [], expr_attr') as expr2) :: expr3 :: expr4_opt ->
        Rewriter.return (expr1, expr2, expr3, expr4_opt)
    | _ ->
        constr_arity_error (Expr.to_loc expr) constr
          "either three or four arguments, and second argument is a field name"
  in
  let* expr1 = check expr1 (Type.ref |> Type.set_ghost_to expected_typ)
  and* expr2 = check expr2 (Type.any |> Type.set_ghost_to expected_typ) in

  let* field_type =
    match expr2 with
    | App (Var qual_ident, [], _) ->
        let* field_def = Rewriter.find_and_reify_field qual_ident in
        let+ field_type =
          Rewriter.in_scope_of qual_ident (TypeExpr.check field_def.field_type)
        in
        field_type |> Type.field_val |> Type.set_ghost_to expected_typ
    | _ -> expected_field_identifier_error (Expr.to_loc expr2)
  in
  let* is_ra_type = lift (ProgUtils.is_ra_type field_type) in
  let* expr3 = check expr3 field_type
  (* Implicitely case-split on heap RA vs. other RA *)
  and* expr4_opt =
    match expr4_opt with
    | [] ->
        if not is_ra_type then
          Rewriter.return [ Expr.mk_real ~loc:(Expr.to_loc expr) 1.0 ]
        else Rewriter.return []
    | [ e ] ->
        if is_ra_type then own_ra_fraction_error (Expr.to_loc e)
        else
          let+ e = check e (Type.real |> Type.set_ghost_to expected_typ) in
          [ e ]
    | _ -> own_arity_error (Expr.to_loc expr)
  in
  (* Reconstruct and check expr *)
  let expr = Expr.App (Own, expr1 :: expr2 :: expr3 :: expr4_opt, expr_attr) in
  set_checked_type expr Type.perm Type.perm expected_typ

(** An atomic-update predicate of [call_name]. *)
and check_au_pred (call_name : qual_ident) (token : expr) (args_tuple : expr)
    (expr_attr : Expr.expr_attr) (expr : expr) (expected_typ : type_expr) : expr t =
  let open Rewriter.Syntax in
  let loc = Expr.to_loc expr in
  let* call_name, symbol = Rewriter.resolve_and_find call_name in

  let* callable_decl =
    let+ symbol = Rewriter.Symbol.reify symbol in
    match symbol with
    | CallDef callable when Poly.(callable.call_decl.call_decl_kind = Proc) ->
        callable.call_decl
    | _ -> expected_callable_error loc
  in

  let arity = List.length (fst (Callable.au_formals callable_decl)) in
  let args_list = Expr.unfold_tuple_for_arity arity args_tuple in
  if not (Callable.is_atomic callable_decl) then expected_atomic_procedure_error loc
  else
    let* token = check token (Type.atomic_token call_name) in
    let inputs, _ = Callable.au_formals callable_decl in
    let input_decl =
      {
        callable_decl with
        call_decl_formals =
          List.map inputs ~f:(fun formal -> { formal with var_implicit = false });
      }
    in
    let* args_list = check_args ~is_called:false loc true input_decl args_list in
    let expr =
      Expr.App (AUPred call_name, [ token; Expr.mk_tuple args_list ], expr_attr)
    in
    set_checked_type expr Type.perm Type.perm expected_typ

(** An atomic-update commit predicate of [call_name]. *)
and check_au_pred_commit (call_name : qual_ident) (token : expr) (args_tuple : expr)
    (rets_tuple : expr) (expr_attr : Expr.expr_attr) (expr : expr)
    (expected_typ : type_expr) : expr t =
  let open Rewriter.Syntax in
  let loc = Expr.to_loc expr in
  let* call_name, symbol = Rewriter.resolve_and_find call_name in

  let* callable_decl =
    let+ symbol = Rewriter.Symbol.reify symbol in
    match symbol with
    | CallDef callable when Poly.(callable.call_decl.call_decl_kind = Proc) ->
        callable.call_decl
    | _ -> expected_procedure_error loc
  in

  let arity = List.length (fst (Callable.au_formals callable_decl)) in
  let args_list = Expr.unfold_tuple_for_arity arity args_tuple in
  if not (Callable.is_atomic callable_decl) then expected_atomic_procedure_error loc
  else
    let* token = check token (Type.atomic_token call_name) in
    let inputs, _ = Callable.au_formals callable_decl in
    let input_decl =
      {
        callable_decl with
        call_decl_formals =
          List.map inputs ~f:(fun formal -> { formal with var_implicit = false });
      }
    in
    let* args_list = check_args ~is_called:false loc true input_decl args_list in
    let* rets_tuple =
      check rets_tuple
        (Type.mk_prod loc
           (List.map callable_decl.call_decl_returns ~f:(fun v -> v.var_type))
        |> Type.set_ghost true)
    in
    let expr =
      Expr.App
        (AUPredCommit call_name, [ token; Expr.mk_tuple args_list; rets_tuple ], expr_attr)
    in
    set_checked_type expr Type.perm Type.perm expected_typ

(** An application of the data constructor [constr_ident]. *)
and check_data_constr (constr_ident : qual_ident) (args_list : expr list)
    (constr : Expr.constr) (expr_attr : Expr.expr_attr) (expr : expr)
    (expected_typ : type_expr) : expr t =
  let open Rewriter.Syntax in
  let loc = QualIdent.to_loc constr_ident in
  let* constr_decl =
    let* symbol = Rewriter.find constr_ident in
    let+ symbol = Rewriter.Symbol.reify symbol in
    match symbol with
    | ConstrDef constr -> constr
    | _ -> expected_data_constructor_error loc
  in
  let constr_arg_types_list =
    List.map constr_decl.constr_args ~f:(fun var_decl ->
        var_decl.var_type |> Type.set_ghost_to expected_typ)
  in
  let* maybe_args_list =
    Rewriter.List.map2 args_list constr_arg_types_list ~f:(fun expr tp_expr ->
        check expr tp_expr)
  in
  let args_list =
    match maybe_args_list with
    | Ok list -> list
    | Unequal_lengths -> constructor_arity_error (Expr.to_loc expr) constr_ident
  in
  let given_typ = constr_decl.constr_return_type in
  let expr = Expr.App (constr, args_list, expr_attr) in
  set_checked_type expr given_typ given_typ expected_typ

(** A read [expr1.field_ident] of a field or destructor. *)
and check_read (expr1 : expr) (field_ident : qual_ident) (expr_attr : Expr.expr_attr)
    (expr : expr) (expected_typ : type_expr) : expr t =
  let open Rewriter.Syntax in
  let* own_destr =
    if QualIdent.is_qualified field_ident then Rewriter.return None
    else
      let* expr1 = check expr1 (Type.any |> Type.set_ghost_to expected_typ) in
      destr_of_data_type (Expr.to_type expr1) (QualIdent.unqualify field_ident)
  in
  let* qual_ident, symbol =
    match own_destr with
    | Some destr -> Rewriter.return destr
    | None -> resolve_read_ident expr1 field_ident expected_typ
  in
  let* symbol = Rewriter.Symbol.reify symbol in
  match symbol with
  | DestrDef _ -> check (App (DataDestr qual_ident, [ expr1 ], expr_attr)) expected_typ
  | FieldDef _ -> field_read_context_error (Expr.to_loc expr) field_ident
  | _ -> expected_destructor_error (Expr.to_loc expr) (Symbol.kind symbol) qual_ident

(** The destructor [destr_ident] of the data type that [tp] stands for, if it has one. *)
and destr_of_data_type (tp : type_expr) (destr_ident : ident) =
  let open Rewriter.Syntax in
  let rec find visited (tp : type_expr) =
    match tp with
    | App (Var qi, [], _) when not (Set.mem visited qi) -> begin
        let* resolved = Rewriter.resolve_and_find_opt qi in
        match resolved with
        | None -> Rewriter.return None
        | Some (qi, symbol) -> begin
            let* type_def = Rewriter.Symbol.reify_type_def (QualIdent.to_loc qi) symbol in
            match type_def with
            | Some (App (Data (_, variants), [], _)) ->
                let is_destr (v : Type.variant_decl) =
                  List.exists v.variant_args ~f:(fun arg ->
                      Ident.equal arg.var_name destr_ident)
                in
                if not (List.exists variants ~f:is_destr) then Rewriter.return None
                else
                  let destr_qi = QualIdent.append (QualIdent.pop qi) destr_ident in
                  Rewriter.resolve_and_find_opt destr_qi
            | Some tp -> find (Set.add visited qi) tp
            | None -> Rewriter.return None
          end
      end
    | _ -> Rewriter.return None
  in
  find (Set.empty (module QualIdent)) tp

(** [field_ident] in a read of [expr1], resolved in the current scope. *)
and resolve_read_ident (expr1 : expr) (field_ident : qual_ident)
    (expected_typ : type_expr) =
  let open Rewriter.Syntax in
  (* `e.M.value` for an uninstantiated functor `M`: inferred from the type of `e` (see
     [ImplicitInstantiation.try_resolve_implicit_instantiation_destr]). An unqualified
     destructor imported from one is recovered from the import first, as in the [Var]
     case. *)
  ImplicitInstantiation.resolve_or_implicit field_ident ~on_miss:(fun () ->
      let* imported = Rewriter.find_import_target field_ident in
      let candidate = Base.Option.value imported ~default:field_ident in
      let* peeked_expr1 = check expr1 (Type.any |> Type.set_ghost_to expected_typ) in
      ImplicitInstantiation.try_resolve_implicit_instantiation_destr
        ~field_ident:candidate ~arg_typ:(Expr.to_type peeked_expr1))

(** A map literal, typed as its updates once its key type is known: the expected one, or
    that of its keys. Unless expected, its value type is the default's, or the values' for
    a default that has no type of its own, such as another map literal. *)
and check_map_literal (expr : expr) (expected_typ : type_expr) : expr t =
  let open Rewriter.Syntax in
  let var_decl, default, entries = Option.value_exn (map_literal_parts expr) in
  let default_needs_context =
    Option.is_some (map_literal_parts default)
    || match default with App (Enumeration _, [], _) -> true | _ -> false
  in
  let expected_key, expected_value =
    match expected_typ with
    | App (Map, [ key; value ], _) -> (key, value)
    | _ -> (Type.any, Type.any)
  in
  let known typ = not (Type.is_any typ || Type.contains_bot typ) in
  let joined_type exprs expected =
    if known expected then Rewriter.return expected
    else
      let+ typed =
        Rewriter.List.map exprs ~f:(fun e ->
            speculatively (check e (Type.any |> Type.set_ghost_to expected_typ)))
      in
      List.fold typed ~init:Type.bot ~f:(fun typ e -> Type.join typ (Expr.to_type e))
  in
  let* key_typ = joined_type (List.map entries ~f:fst) expected_key in
  if not (known key_typ) then map_literal_key_type_error (Expr.to_loc expr);
  let* value_typ =
    if known expected_value || default_needs_context then
      joined_type (List.map entries ~f:snd) expected_value
    else Rewriter.return Type.any
  in
  let value_typ = if known value_typ then value_typ else Type.any in
  let map_typ = Type.map key_typ value_typ |> Type.set_ghost_to expected_typ in
  (* The comprehension first, as updates type their map without the expected type. *)
  let* root =
    check
      (Expr.mk_binder ~loc:(Expr.to_loc expr) ~typ:Type.any Compr
         [ { var_decl with var_type = key_typ } ]
         default)
      map_typ
  in
  let* expr = check (with_map_literal_root expr root) map_typ in
  let typ = Expr.to_type expr in
  set_checked_type expr typ typ expected_typ

(** A quantifier or a comprehension. *)
and check_binder (binder : Expr.binder) (var_decl_list : var_decl list)
    (trgs : expr list list) (inner_expr : expr) (expr_attr : Expr.expr_attr) (expr : expr)
    (expected_typ : type_expr) : expr t =
  let open Rewriter.Syntax in
  let* var_decl_list =
    Rewriter.List.map var_decl_list ~f:(fun var_decl -> TypeExpr.check_var_decl var_decl)
  in
  let* _ = Rewriter.add_locals var_decl_list in

  match binder with
  | Forall | Exists ->
      let* inner_expr = check inner_expr expected_typ in
      let* trgs =
        Rewriter.List.map trgs ~f:(fun trg ->
            Rewriter.List.map trg ~f:(fun expr ->
                check expr (Type.any |> Type.set_ghost true)))
      in

      check_triggers_mention ~kind:"variable" var_decl_list trgs;
      check_trigger_patterns trgs;
      let inner_typ = Expr.to_type inner_expr in
      let expr = Expr.Binder (binder, var_decl_list, trgs, inner_expr, expr_attr) in
      set_checked_type expr Type.bool
        (Type.perm |> Type.set_ghost_to expected_typ)
        inner_typ
  | Compr ->
      let var_decl =
        match var_decl_list with
        | [ v ] -> v
        | _ -> comprehension_variables_error (Expr.to_loc expr)
      in

      let inner_expr_expected_typ =
        let ty =
          match expected_typ with App (Map, [ _; tp ], _) -> tp | _ -> Type.any
        in
        ty |> Type.set_ghost_to expected_typ
      in

      let* inner_expr = check inner_expr inner_expr_expected_typ in
      let inner_expr_type = Expr.to_type inner_expr in

      let expr_typ =
        if Type.equal inner_expr_type Type.bool then
          Type.mk_set var_decl.var_loc var_decl.var_type
        else Type.mk_map var_decl.var_loc var_decl.var_type inner_expr_type
      in

      let expr = Expr.Binder (binder, var_decl_list, trgs, inner_expr, expr_attr) in
      set_checked_type expr expr_typ expr_typ expected_typ

(* [expr1], an operand the core indexes, typed against [expected_typ] if its type is
     one the core's lookup and update do not apply to. *)
and non_core_indexable (expr1 : expr) (expected_typ : type_expr) : expr option t =
  let open Rewriter.Syntax in
  let typed_if_not_core expr =
    if not (may_have_non_map_type expr) then Rewriter.return None
    else
      let* expr = speculatively (check expr expected_typ) in
      let+ typ = TypeExpr.expand_type_expr (Expr.to_type expr) in
      if is_core_indexable typ then None else Some expr
  in
  match expr1 with
  | App (constr, _, _) when is_update_constr constr -> (
      (* The chain is typed only if the operand it updates is not a map, which keeps
           chains such as `m[i := a][j := b]` from being typed at every link. *)
      let* root = typed_if_not_core (update_root expr1) in
      match root with
      | None -> Rewriter.return None
      | Some _ -> typed_if_not_core_update expr1 expected_typ)
  | _ -> typed_if_not_core expr1

(* [expr1], an update chain on an operand that is not a map, typed. *)
and typed_if_not_core_update (expr1 : expr) (expected_typ : type_expr) : expr option t =
  let open Rewriter.Syntax in
  let* expr1 = speculatively (check expr1 expected_typ) in
  let+ typ1 = TypeExpr.expand_type_expr (Expr.to_type expr1) in
  if is_core_indexable typ1 then None else Some expr1

(* [expr], found where a field location `x.f` is expected, as the location an
     extension claims it denotes; otherwise [expr] itself. *)
and claimed_location (expr : expr) : expr t =
  let open Rewriter.Syntax in
  match expr with
  | App (constr, [ base; index ], expr_attr) when is_lookup_constr constr -> (
      let* base = non_core_indexable base (Type.any |> Type.set_ghost true) in
      match base with
      | None -> Rewriter.return expr
      | Some base -> (
          let* ext_hooks = Rewriter.current_ext_hooks in
          let+ claim =
            lift (ext_hooks.claim_location (App (MapLookUp, [ base; index ], expr_attr)))
          in
          match claim with
          | None -> expr
          | Some (ref_expr, field) ->
              let field_expr =
                Expr.mk_app ~loc:(Expr.to_loc expr) ~typ:Type.any (Var field) []
              in
              Expr.App (Read, [ ref_expr; field_expr ], expr_attr)))
  | _ -> Rewriter.return expr

(* Offers to extensions indexing whose operand is not a core map/set. *)
and claim_core_app (constr : Expr.constr) (expr_list : expr list)
    (expr_attr : Expr.expr_attr) (expected_typ : type_expr) : expr option t =
  let open Rewriter.Syntax in
  let non_core_indexable expr1 =
    non_core_indexable expr1 (Type.any |> Type.set_ghost_to expected_typ)
  in
  let offer (args : expr list) : expr option t =
    let* ext_hooks = Rewriter.current_ext_hooks in
    let* claim = lift (ext_hooks.claim_expr constr args expr_attr) in
    match claim with
    | None -> Rewriter.return None
    | Some (expr_ext, args) ->
        let+ expr = check (App (ExprExt expr_ext, args, expr_attr)) expected_typ in
        Some expr
  in
  match (constr, expr_list) with
  | constr, expr1 :: rest when is_lookup_constr constr || is_update_constr constr -> (
      let* expr1 = non_core_indexable expr1 in
      match expr1 with None -> Rewriter.return None | Some expr1 -> offer (expr1 :: rest))
  | _ -> Rewriter.return None

and check_args ?(is_called = true) loc is_ghost_scope callable_decl args_list =
  let open Rewriter.Syntax in
  let callable_formals =
    match callable_decl.call_decl_kind with
    | Proc when is_ghost_scope && is_called -> ghost_procedure_call_error loc
    | Pred | Invariant ->
        callable_decl.call_decl_formals @ callable_decl.call_decl_returns
    | _ -> callable_decl.call_decl_formals
  in
  let is_ghost_call =
    match callable_decl.call_decl_kind with
    | Pred | Invariant | Lemma -> true
    | _ -> false
  in

  let* () =
    Rewriter.Logs.debug (fun printers m ->
        m "ExprTyping.check_args: args_list=%a"
          (Util.Print.pr_list_comma printers.pr_expr)
          args_list)
  in

  (* Check if too few arguments given. *)
  let _ =
    List.drop callable_formals (List.length args_list)
    |> List.find ~f:(fun var_decl -> not @@ var_decl.Type.var_implicit)
    |> Option.iter ~f:(fun decl ->
        missing_explicit_argument_error loc decl.Type.var_name
          callable_decl.call_decl_name)
  in

  (* A location parameter may be given as `x.f`, with the field the callee declares; `x`
     is passed. *)
  let* args_list =
    let locs = callable_decl.call_decl_loc_params in
    if List.is_empty locs then Rewriter.return args_list
    else
      Rewriter.List.map
        (List.mapi args_list ~f:(fun i a -> (i, a)))
        ~f:(fun (i, arg) ->
          match List.nth locs i with
          | None -> Rewriter.return arg
          | Some declared_field -> (
              let* arg = claimed_location arg in
              match arg with
              | Expr.App (Read, [ ref_expr; App (Var field, [], _) ], _) ->
                  let* resolved = Rewriter.resolve_and_find_opt field in
                  begin match resolved with
                  | Some (field, (_, Module.FieldDef _, _)) ->
                      let* declared_field = Rewriter.resolve declared_field in
                      if QualIdent.equal field declared_field then
                        Rewriter.return ref_expr
                      else
                        location_field_mismatch_error (Expr.to_loc arg)
                          callable_decl.call_decl_name declared_field field
                  | _ -> Rewriter.return arg
                  end
              | _ -> Rewriter.return arg))
  in
  let provided_formals = List.take callable_formals (List.length args_list) in
  let explicit_formal_types =
    List.map provided_formals ~f:(fun var_decl -> var_decl.Type.var_type)
  in
  let* _ = Rewriter.enter_ghost (is_ghost_call || is_ghost_scope) in
  match%bind
    Rewriter.List.map2 args_list explicit_formal_types ~f:(fun expr tp_expr ->
        check expr
          (tp_expr
          |> Type.set_ghost (Type.is_ghost tp_expr || is_ghost_call || is_ghost_scope)))
  with
  | Ok args_list ->
      let+ _ = Rewriter.exit_ghost in
      args_list
  | Unequal_lengths ->
      (* Catches if too many args given. *)
      too_many_arguments_error loc callable_decl.call_decl_name

and check_returns loc ~is_ghost_scope ~is_call callable_decl returns_list =
  let open Rewriter.Syntax in
  let callable_returns = callable_decl.Callable.call_decl_returns in
  let is_ghost_call =
    match callable_decl.call_decl_kind with
    | Pred | Invariant | Lemma -> true
    | _ -> false
  in

  let* () =
    Rewriter.Logs.debug (fun printers m ->
        m "ExprTyping.check_returns: callable=%a; returns_list=[%a]" Ident.pr
          callable_decl.call_decl_name printers.pr_expr_list returns_list)
  in

  (* Check if too few returns given: only trailing implicit ones may be left out, for the
     call to bind from its postcondition. *)
  let _ =
    let num_found = List.length returns_list in
    let num_expected = List.length callable_returns in
    let omitted = List.drop callable_returns num_found in
    if
      num_found > num_expected
      || not (List.for_all omitted ~f:(fun var_decl -> var_decl.Type.var_implicit))
    then
      return_count_error loc callable_decl.call_decl_name ~expected:num_expected
        ~found:num_found
  in

  let provided_returns = List.take callable_returns (List.length returns_list) in
  match%bind
    Rewriter.List.map2 returns_list provided_returns ~f:(fun expr var_decl ->
        let is_ghost =
          Type.is_ghost var_decl.Type.var_type || is_ghost_call || is_ghost_scope
        in
        let tp_expr = var_decl.Type.var_type |> Type.set_ghost is_ghost in
        if is_call then check_assignment_target expr tp_expr else check expr tp_expr)
  with
  | Ok returns_list -> Rewriter.return returns_list
  | Unequal_lengths ->
      (* Catches if too many return values given. *)
      too_many_returns_error loc callable_decl.call_decl_name
