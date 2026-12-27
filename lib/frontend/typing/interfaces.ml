(** Checks that a module conforms to the interfaces it implements. *)

open Base
open Ast
open Util
open TypingMonad
open TypingErrors

let same_parameter_shape (left : Module.module_parameters)
    (right : Module.module_parameters) =
  match (left, right) with
  | Module.Structure, Structure | UnitParameter, UnitParameter -> true
  | NamedParameters left, NamedParameters right -> List.length left = List.length right
  | _ -> false

let implemented_interfaces symbol =
  Rewriter.Symbol.extract symbol ~f:(fun _ _ -> function
    | Module.ModDef module_ ->
        Set.map
          (module QualIdent)
          module_.mod_decl.mod_decl_interfaces
          ~f:(fun interface ->
            List.fold (Rewriter.Symbol.subst symbol) ~init:interface
              ~f:(fun interface (source, target) ->
                if QualIdent.equal interface source then interface
                else QualIdent.requalify [ (source, target) ] interface))
    | _ -> Set.empty (module QualIdent))

let declared_parameters symbol =
  Rewriter.Symbol.extract symbol ~f:(fun _ _ -> function
    | Module.ModDef module_ -> Module.formals module_.mod_decl
    | _ -> [])

let arguments symbol formals =
  let owner = Rewriter.Symbol.orig_qid symbol in
  let subst = Rewriter.Symbol.subst symbol in
  List.map formals ~f:(fun formal ->
      QualIdent.requalify subst (QualIdent.append owner formal.Module.mod_inst_name))

(** Bind at the effective parameter path, after preceding ancestor substitutions. *)
let bind_parameter symbol formal actual =
  let path =
    QualIdent.append (Rewriter.Symbol.orig_qid symbol) formal.Module.mod_inst_name
    |> QualIdent.requalify (Rewriter.Symbol.subst symbol)
  in
  Rewriter.Symbol.extend_subst (path, QualIdent.to_list actual) symbol

(** Project a typed parent header onto this implementation's namespace. *)
let realize_parent ~owner (parent, actuals) =
  let open Rewriter.Syntax in
  let* _, symbol = Rewriter.resolve_and_find parent in
  let formals =
    if Rewriter.Symbol.is_module_instance symbol then [] else declared_parameters symbol
  in
  let actuals =
    match actuals with
    | [] ->
        List.map formals ~f:(fun formal ->
            QualIdent.append owner formal.Module.mod_inst_name)
    | actuals ->
        List.map actuals ~f:(function
          | Module.ModArg actual -> actual
          | TypeArg _ ->
              Error.internal_error (QualIdent.to_loc parent)
                "Expected a typed parent argument")
  in
  let symbol =
    match
      List.fold2 formals actuals ~init:symbol ~f:(fun symbol formal actual ->
          bind_parameter symbol formal actual)
    with
    | Ok symbol -> symbol
    | Unequal_lengths ->
        Error.internal_error (QualIdent.to_loc parent)
          "Inconsistent typed parent parameters"
  in
  let source =
    QualIdent.requalify (Rewriter.Symbol.subst symbol) (Rewriter.Symbol.orig_qid symbol)
  in
  Rewriter.return (Rewriter.Symbol.extend_subst (source, QualIdent.to_list owner) symbol)

let functor_interface_arguments ~loc ~interface target =
  let open Rewriter.Syntax in
  let rec project seen symbol =
    let owner = Rewriter.Symbol.orig_qid symbol in
    if Set.mem seen owner then
      Error.type_error loc "Cannot project a recursive functor interface";
    if QualIdent.equal owner interface then
      Rewriter.return (arguments symbol (declared_parameters symbol))
    else
      let* definition = Rewriter.Symbol.reify symbol in
      let parents =
        match definition with
        | Module.ModDef definition -> definition.mod_decl.mod_decl_returns
        | _ -> []
      in
      let rec parent = function
        | [] ->
            Error.type_error loc "The functor has no declared result for this interface"
        | (name, actuals) :: rest ->
            let* name, candidate = Rewriter.resolve_and_find name in
            if
              not
                (QualIdent.equal name interface
                || Set.mem (implemented_interfaces candidate) interface)
            then parent rest
            else
              let formals =
                if Rewriter.Symbol.is_module_instance candidate then []
                else declared_parameters candidate
              in
              let actuals =
                if List.is_empty actuals then arguments symbol formals
                else
                  List.map actuals ~f:(function
                    | Module.ModArg name -> name
                    | TypeArg _ ->
                        Error.type_error loc "Expected a resolved interface argument")
              in
              begin match List.zip formals actuals with
              | Unequal_lengths ->
                  Error.type_error loc
                    "The functor result has incompatible interface arguments"
              | Ok pairs ->
                  let projected =
                    List.fold pairs ~init:candidate ~f:(fun candidate (formal, actual) ->
                        Rewriter.Symbol.extend_subst
                          ( QualIdent.append name formal.mod_inst_name,
                            QualIdent.to_list actual )
                          candidate)
                  in
                  project (Set.add seen owner) projected
              end
      in
      parent parents
  in
  project (Set.empty (module QualIdent)) target

let rec check_functor_signature ~loc actual expected =
  let open Rewriter.Syntax in
  let actual_formals = declared_parameters actual in
  let expected_formals = declared_parameters expected in
  let actual_arguments = arguments actual actual_formals in
  let expected_arguments = arguments expected expected_formals in
  let alignment =
    List.map2_exn actual_arguments expected_arguments ~f:(fun actual expected ->
        (actual, QualIdent.to_list expected))
  in
  let align qi = QualIdent.requalify alignment qi in
  let actual_subst = Rewriter.Symbol.subst actual in
  let expected_subst = Rewriter.Symbol.subst expected in
  let* () =
    Rewriter.List.iter (List.zip_exn actual_formals expected_formals)
      ~f:(fun (actual, expected) ->
        let actual_type =
          QualIdent.requalify actual_subst actual.Module.mod_inst_type |> align
        in
        let expected_type =
          QualIdent.requalify expected_subst expected.Module.mod_inst_type
        in
        if QualIdent.equal actual_type expected_type then Rewriter.return ()
        else
          let* actual = Rewriter.resolve_and_find_opt actual_type in
          let* expected = Rewriter.resolve_and_find_opt expected_type in
          match (actual, expected) with
          | Some (actual, _), Some (expected, symbol)
            when QualIdent.equal actual expected
                 || Set.mem (implemented_interfaces symbol) actual ->
              check_module_type expected actual
          | _ -> Error.type_error loc "The functor has incompatible parameter constraints")
  in
  let* result_arguments =
    functor_interface_arguments ~loc ~interface:(Rewriter.Symbol.orig_qid expected) actual
  in
  if
    not
      (List.equal QualIdent.equal (List.map result_arguments ~f:align) expected_arguments)
  then
    Error.type_error loc
      "The functor does not preserve its interface's parameter-to-result mapping";
  Rewriter.return ()

(** Check that module `mod_ident` (M) implements interface `int_ident` (I) *)
and check_module_type ?(as_result = false) mod_ident int_ident =
  let open Rewriter.Syntax in
  (* Get qualified idents and symbols of M and I *)
  let* qual_mod_ident, mod_symbol = Rewriter.resolve_and_find mod_ident
  and* qual_int_ident, int_symbol = Rewriter.resolve_and_find int_ident in
  (* Extract all interfaces implemented by M and check whether it is fully instantiated *)
  let interfaces, mod_is_instance =
    Rewriter.Symbol.extract mod_symbol ~f:(fun _ _ -> function
      | Ast.Module.ModDef mod_def ->
          ( implemented_interfaces mod_symbol,
            Module.is_structure mod_def.mod_decl
            || Rewriter.Symbol.is_module_instance mod_symbol )
      | _ -> (Set.empty (module QualIdent), true))
  in
  (* Check whether I is fully instantiated *)
  let int_is_instance =
    as_result
    || Rewriter.Symbol.extract int_symbol ~f:(fun _ _subst -> function
      | Ast.Module.ModDef mod_def ->
          Module.is_structure mod_def.mod_decl
          || Rewriter.Symbol.is_module_instance int_symbol
      | _ -> true)
  in
  let parameters symbol =
    if Rewriter.Symbol.is_module_instance symbol then Module.Structure
    else
      match Rewriter.Symbol.orig_symbol symbol with
      | Module.ModDef module_ -> module_.mod_decl.mod_decl_parameters
      | _ -> Module.Structure
  in
  (* An instance I = J[A] of a generic interface J is implemented by a module that
     implements J with the arguments A. *)
  let* implements_instance =
    let generic = Rewriter.Symbol.orig_qid int_symbol in
    if Rewriter.Symbol.is_module_instance int_symbol && Set.mem interfaces generic then
      let+ projected =
        functor_interface_arguments ~loc:(QualIdent.to_loc mod_ident) ~interface:generic
          mod_symbol
      in
      List.equal QualIdent.equal projected
        (arguments int_symbol (declared_parameters int_symbol))
    else Rewriter.return false
  in
  (* Check if I is one of M's interfaces *)
  if
    not
      (QualIdent.(qual_mod_ident = qual_int_ident)
      || Set.mem interfaces qual_int_ident
      || implements_instance)
  then
    does_not_implement_error (QualIdent.to_loc mod_ident)
      (Symbol.kind (Rewriter.Symbol.orig_symbol mod_symbol))
      mod_ident int_ident
  else if
    (not int_is_instance)
    && not (same_parameter_shape (parameters mod_symbol) (parameters int_symbol))
  then
    Error.type_error (QualIdent.to_loc mod_ident)
      "The module does not have its interface's parameter shape"
  else if
    (* Make sure that I is the type of M itself rather than the expected type
         of the module obtained by instantiating *)
    int_is_instance && not mod_is_instance
  then
    needs_instantiation_error (QualIdent.to_loc mod_ident)
      (Symbol.kind (Rewriter.Symbol.orig_symbol mod_symbol))
      mod_ident int_ident
  else if
    (not (QualIdent.equal qual_mod_ident qual_int_ident))
    && (not mod_is_instance) && not int_is_instance
  then check_functor_signature ~loc:(QualIdent.to_loc mod_ident) mod_symbol int_symbol
  else Rewriter.return ()

(** The module standing for the type [tp] passed for [formal], whose interface is
    [formal_iface] (see [ProgUtils.get_or_intros_rep_module]). *)
let rep_module_of_type_arg (formal : Module.module_inst) (formal_iface : qual_ident)
    (tp : Type.t) : qual_ident t =
  let open Rewriter.Syntax in
  let* rep = lift (ProgUtils.resolve_rep_ident formal_iface) in
  match rep with
  | None ->
      type_argument_without_rep_error (Type.to_loc tp) formal.mod_inst_name formal_iface
  | Some (interface_qual_ident, rep_ident) ->
      let* tp = TypeExpr.expand_type_expr tp in
      let* insert_scope, reference_scope =
        lift (ProgUtils.find_insertion_scope_for_types [ tp ])
      in
      lift
        (ProgUtils.get_or_intros_rep_module ~loc:(Type.to_loc tp)
           ~f:!Rewriter.check_symbol_ref ~insert_scope ~reference_scope
           ~interface_qual_ident ~rep_ident tp)

(** A value [var_def] implementing [orig_var_def]. *)
let check_implements_var (var_def : Stmt.var_def) (orig_var_def : Stmt.var_def)
    (interface_ident : qual_ident) (symbol : Symbol.t) (loc : location) (ident : ident) :
    unit t =
  let open Rewriter.Syntax in
  if var_def.var_decl.var_ghost && not orig_var_def.var_decl.var_ghost then
    redeclared_as_ghost_error loc (Symbol.kind symbol) ident interface_ident
  else if (not var_def.var_decl.var_ghost) && orig_var_def.var_decl.var_ghost then
    redeclared_as_non_ghost_error loc (Symbol.kind symbol) ident interface_ident
  else
    let* orig_var_def_var_type =
      TypeExpr.expand_type_expr orig_var_def.var_decl.var_type
    in

    if Type.(var_def.var_decl.var_type <> orig_var_def_var_type) then
      interface_type_mismatch_error loc (Symbol.kind symbol) ident
        orig_var_def.var_decl.var_type interface_ident
    else
      match (var_def.var_init, orig_var_def.var_init) with
      | _, Some _ -> redefined_error loc (Symbol.kind symbol) ident interface_ident
      | _ -> Rewriter.return ()

(* Transparent wrappers do not change a contract's meaning across type instantiation. *)
let rec normalize_contract_expr seen expr =
  let open Rewriter.Syntax in
  let* table = Rewriter.get_table in
  let identity name =
    if QualIdent.is_qualified name then
      SymbolTbl.identity ~preserve_abstract_owners:true name table
    else name
  in
  let expr =
    match expr with
    | Expr.App (constr, args, attr) ->
        let constr =
          match constr with
          | Expr.Var name -> Expr.Var (identity name)
          | DataConstr name -> DataConstr (identity name)
          | DataDestr name -> DataDestr (identity name)
          | DataTest name -> DataTest (identity name)
          | _ -> constr
        in
        Expr.App (constr, args, attr)
    | Expr.Binder _ -> expr
  in
  match expr with
  | Expr.App (ExprExt ext, args, attr) ->
      let* args = Rewriter.List.map args ~f:(normalize_contract_expr seen) in
      let* hooks = Rewriter.current_ext_hooks in
      let* normalized = lift (hooks.normalize_contract_expr_ext ext args attr) in
      begin match normalized with
      | Some expr -> normalize_contract_expr seen expr
      | None -> Rewriter.return (Expr.App (ExprExt ext, args, attr))
      end
  | Expr.App (Var name, args, attr) when not (Set.mem seen name) ->
      let* args = Rewriter.List.map args ~f:(normalize_contract_expr seen) in
      let expr = Expr.App (Var name, args, attr) in
      let* symbol = Rewriter.resolve_and_find_opt name in
      let* body =
        match symbol with
        | Some (_, symbol) ->
            begin match Rewriter.Symbol.orig_symbol symbol with
            | Module.CallDef _ -> Rewriter.inline_func_body name args
            | _ -> Rewriter.return None
            end
        | None -> Rewriter.return None
      in
      begin match body with
      | Some body -> normalize_contract_expr (Set.add seen name) body
      | None -> Rewriter.return expr
      end
  | _ -> Rewriter.Expr.descend expr ~f:(normalize_contract_expr seen)

let contract_exprs_equal ~sm left right =
  let open Rewriter.Syntax in
  let rec has_extension = function
    | Expr.App (ExprExt _, _, _) -> true
    | Expr.App (_, args, _) -> List.exists args ~f:has_extension
    | Expr.Binder (_, _, _, body, _) -> has_extension body
  in
  if (not (has_extension left || has_extension right)) && Expr.alpha_equal ~sm left right
  then Rewriter.return true
  else
    let seen = Set.empty (module QualIdent) in
    let+ left = normalize_contract_expr seen left
    and+ right = normalize_contract_expr seen right in
    Expr.alpha_equal ~sm left right

let contracts_equal ~sm (specs : Stmt.spec list) (originals : Stmt.spec list) =
  match List.zip specs originals with
  | Unequal_lengths -> Rewriter.return false
  | Ok pairs ->
      Rewriter.List.fold_left pairs ~init:true ~f:(fun equal (spec, original) ->
          if (not equal) || Bool.(spec.spec_atomic <> original.spec_atomic) then
            Rewriter.return false
          else contract_exprs_equal ~sm spec.spec_form original.spec_form)

(** Identity forwarding preserves a total constraint function's meaning. *)
let field_constraints_equal left right =
  let open Rewriter.Syntax in
  let rec identity seen name =
    let* name, symbol = Rewriter.resolve_and_find name in
    if Set.mem seen name then Rewriter.return name
    else
      let* symbol = Rewriter.Symbol.reify symbol in
      match symbol with
      | Module.CallDef
          {
            call_decl =
              { call_decl_kind = Func; call_decl_precond = []; call_decl_formals; _ };
            call_def = FuncDef { func_body = Some (Expr.App (Var target, args, _)) };
          }
        when List.length args = List.length call_decl_formals
             && List.for_all2_exn args call_decl_formals ~f:(fun arg formal ->
                 Expr.is_ident arg
                 && QualIdent.equal (Expr.to_qual_ident arg)
                      (QualIdent.from_ident formal.var_name)) ->
          identity (Set.add seen name) target
      | _ -> Rewriter.return name
  in
  match (left, right) with
  | None, None -> Rewriter.return true
  | Some left, Some right ->
      let+ left = identity (Set.empty (module QualIdent)) left
      and+ right = identity (Set.empty (module QualIdent)) right in
      QualIdent.equal left right
  | None, Some _ | Some _, None -> Rewriter.return false

(** Whether [left] and [right] are the same type: after expansion, or else as the
    applications that generated instances stand for, as instances wrapping equal types in
    different adapters are different modules. *)
let same_type left right =
  let open Rewriter.Syntax in
  let* left = TypeExpr.expand_type_expr left
  and* right = TypeExpr.expand_type_expr right in
  if Type.equal left right then Rewriter.return true
  else
    let* table = Rewriter.get_table in
    let identity qi = SymbolTbl.identity ~preserve_abstract_owners:true qi table in
    (* Module aliases are resolved; type definitions are not, as a named module's type
       differs from the type it is defined as. *)
    let rec resolve_aliases (Type.App (head, args, attr)) =
      let head = match head with Type.Var qi -> Type.Var (identity qi) | head -> head in
      Type.App (head, List.map args ~f:resolve_aliases, attr)
    in
    let virtual_type typ =
      let+ typ = CallResolution.virtual_applications typ in
      resolve_aliases typ
    in
    let+ left = virtual_type left and+ right = virtual_type right in
    Type.equal left right

(** A callable [call_def] implementing [orig_call_def]: the same signature and, unless
    inherited, the same contract. *)
let check_implements_callable (call_def : Callable.t) (orig_call_def : Callable.t)
    (interface_ident : qual_ident) (symbol : Symbol.t) (orig_symbol : Symbol.t)
    (loc : location) (ident : ident) ~(manifest_subst : qual_ident Map.M(QualIdent).t) :
    unit t =
  let open Rewriter.Syntax in
  let make_subst decls odecls sm =
    Rewriter.List.fold2 decls odecls ~init:sm
      ~f:(fun sm (var_decl : var_decl) (ovar_decl : var_decl) ->
        let* types_equal = same_type var_decl.var_type ovar_decl.var_type in
        Rewriter.return
        @@
        if
          Bool.(var_decl.var_const <> ovar_decl.var_const)
          || Bool.(var_decl.var_implicit <> ovar_decl.var_implicit)
          || Bool.(var_decl.var_ghost <> ovar_decl.var_ghost)
          || not types_equal
        then
          formal_parameter_mismatch_error loc var_decl.var_name (Symbol.kind symbol) ident
            ovar_decl.var_name ident interface_ident
        else
          Map.add_exn sm
            ~key:(QualIdent.from_ident ovar_decl.var_name)
            ~data:(QualIdent.from_ident var_decl.var_name))
    |> fun ret_val ->
    match%bind ret_val with
    | Ok sm -> Rewriter.return sm
    | Unequal_lengths ->
        parameter_count_mismatch_error loc (Symbol.kind symbol) ident ident
          interface_ident
  in

  if Poly.(call_def.call_decl.call_decl_kind <> orig_call_def.call_decl.call_decl_kind)
  then
    redeclared_as_other_kind_error loc (Symbol.kind orig_symbol) ident interface_ident
      (Symbol.kind symbol)
  else if
    Callable.is_physical_atomic orig_call_def.call_decl
    && not (Callable.is_physical_atomic call_def.call_decl)
  then
    Error.type_error loc
      (Printf.sprintf
         "Procedure %s implements an atomic proc declaration but is not atomic"
         (Ident.name ident))
  else
    let* ext_hooks = Rewriter.current_ext_hooks in
    let ext_modifiers (decl : Callable.call_decl) =
      List.filter_map decl.call_decl_modifiers ~f:(function
        | Callable.Atomic | Callable.Opaque -> None
        | modifier -> Some (ext_hooks.call_modifier_to_string modifier))
      |> List.sort ~compare:String.compare
    in
    if
      not
        (List.equal String.equal
           (ext_modifiers call_def.call_decl)
           (ext_modifiers orig_call_def.call_decl))
    then interface_callable_modifiers_error loc (Symbol.kind symbol) ident interface_ident
    else
      let* sm =
        make_subst call_def.call_decl.call_decl_formals
          orig_call_def.call_decl.call_decl_formals manifest_subst
      in
      let* pre_ok =
        contracts_equal ~sm call_def.call_decl.call_decl_precond
          orig_call_def.call_decl.call_decl_precond
      in
      let _ =
        if not pre_ok then
          contract_mismatch_error loc ~clause:"precondition" (Symbol.kind symbol) ident
            interface_ident
      in
      let* sm =
        make_subst call_def.call_decl.call_decl_returns
          orig_call_def.call_decl.call_decl_returns sm
      in
      let* post_ok =
        contracts_equal ~sm call_def.call_decl.call_decl_postcond
          orig_call_def.call_decl.call_decl_postcond
      in
      let _ =
        if not post_ok then
          contract_mismatch_error loc ~clause:"postcondition" (Symbol.kind symbol) ident
            interface_ident
      in
      let* opens_ok =
        let entry_expr (head, args) =
          let name = Callable.mask_head_name head in
          Expr.mk_app ~typ:Type.bool (Var name) args
        in
        match
          ( Callable.opens_clause call_def.call_decl,
            Callable.opens_clause orig_call_def.call_decl )
        with
        | None, None -> Rewriter.return true
        | Some mask, Some orig_mask -> (
            match List.zip (Callable.bound_mask mask) (Callable.bound_mask orig_mask) with
            | Ok pairs ->
                Rewriter.List.fold_left pairs ~init:true
                  ~f:(fun equal (entry, original) ->
                    if not equal then Rewriter.return false
                    else
                      let head, _ = entry in
                      let original_head, _ = original in
                      let same_kind =
                        match (head, original_head) with
                        | Callable.MaskHead.Invariant _, Callable.MaskHead.Invariant _
                        | ( Callable.MaskHead.Dependencies _,
                            Callable.MaskHead.Dependencies _ ) ->
                            true
                        | Callable.MaskHead.Invariant _, Callable.MaskHead.Dependencies _
                        | Callable.MaskHead.Dependencies _, Callable.MaskHead.Invariant _
                          ->
                            false
                      in
                      if not same_kind then Rewriter.return false
                      else
                        contract_exprs_equal ~sm (entry_expr entry) (entry_expr original))
            | Unequal_lengths -> Rewriter.return false)
        | _ -> Rewriter.return false
      in
      let _ =
        if not opens_ok then
          contract_mismatch_error loc ~clause:"opens clause" (Symbol.kind symbol) ident
            interface_ident
      in
      (* A sealed callable, whose body freeing dropped, counts as defined. *)
      let is_defined (c : Callable.t) =
        (not (Callable.is_abstract c)) || c.call_decl.call_decl_is_sealed
      in
      match (is_defined call_def, is_defined orig_call_def) with
      | true, true -> redefined_error loc (Symbol.kind symbol) ident interface_ident
      | false, true ->
          redeclared_abstract_error loc (Symbol.kind symbol) ident interface_ident
      | _ -> Rewriter.return ()

(** The parents of the module [mod_def] that implements the abstract functor member
    [orig_mod_inst] of [interface_ident], if it is one: its signature applied to the
    module's formals, and the declared parents the signature does not already give. *)
let functor_member_parents (mod_def : Module.t) (orig_mod_inst : Module.module_inst)
    (interface_ident : qual_ident) =
  let open Rewriter.Syntax in
  let signature_name = QualIdent.unqualify orig_mod_inst.mod_inst_type in
  let declared = mod_def.mod_decl.mod_decl_returns in
  if
    Option.is_some orig_mod_inst.mod_inst_def
    || mod_def.mod_decl.mod_decl_is_interface
    || (not
          (String.is_suffix signature_name.ident_name
             ~suffix:Module.functor_signature_suffix))
    || List.exists declared ~f:(fun (parent, _) ->
        Ident.equal (QualIdent.unqualify parent) signature_name)
  then Rewriter.return None
  else
    let* signature = Rewriter.find_and_reify_module orig_mod_inst.mod_inst_type in
    let expected = signature.mod_decl.mod_decl_parameters in
    if not (same_parameter_shape mod_def.mod_decl.mod_decl_parameters expected) then
      functor_member_parameters_error mod_def.mod_decl.mod_decl_loc
        mod_def.mod_decl.mod_decl_name ~expected interface_ident;
    let formals = Module.formals mod_def.mod_decl in
    (* Arguments naming a formal, of the signature or the module, by its position. *)
    let argument ~formal_index = function
      | Module.ModArg qi when Option.is_some (formal_index qi) ->
          Rewriter.return (`Formal (Option.value_exn (formal_index qi)))
      | ModArg qi ->
          let+ qi = Rewriter.resolve qi in
          `Module qi
      | TypeArg tp -> Rewriter.return (`Type tp)
    in
    let signature_formal qi =
      List.findi (Module.formals signature.mod_decl) ~f:(fun _ formal ->
          QualIdent.equal qi
            (QualIdent.append orig_mod_inst.mod_inst_type formal.mod_inst_name))
      |> Option.map ~f:fst
    in
    let module_formal qi =
      if not (QualIdent.is_local qi) then None
      else
        List.findi formals ~f:(fun _ formal ->
            Ident.equal formal.mod_inst_name (QualIdent.unqualify qi))
        |> Option.map ~f:fst
    in
    let same_arguments left right =
      List.equal
        (fun left right ->
          match (left, right) with
          | `Formal left, `Formal right -> left = right
          | `Module left, `Module right -> QualIdent.equal left right
          | `Type left, `Type right -> Type.equal left right
          | _ -> false)
        left right
    in
    let* given =
      Rewriter.List.map signature.mod_decl.mod_decl_returns ~f:(fun (parent, args) ->
          let* parent = Rewriter.resolve parent in
          let+ args =
            Rewriter.List.map args ~f:(argument ~formal_index:signature_formal)
          in
          (parent, args))
    in
    let+ kept =
      Rewriter.List.map declared ~f:(fun ((parent, args) as declared) ->
          let* resolved = Rewriter.resolve parent in
          let+ args = Rewriter.List.map args ~f:(argument ~formal_index:module_formal) in
          if
            List.exists given ~f:(fun (given, given_args) ->
                QualIdent.equal resolved given && same_arguments args given_args)
          then None
          else if Set.mem signature.mod_decl.mod_decl_interfaces resolved then
            functor_member_parent_error (QualIdent.to_loc parent)
              mod_def.mod_decl.mod_decl_name parent interface_ident
          else Some declared)
    in
    let kept = List.filter_opt kept in
    let applied =
      ( QualIdent.from_ident signature_name,
        List.map formals ~f:(fun formal ->
            Module.ModArg (QualIdent.from_ident formal.mod_inst_name)) )
    in
    Some (applied :: kept)

(** A module [mod_def] implementing the module instance [orig_mod_inst]. *)
let check_implements_mod_inst (mod_def : Module.t) (orig_mod_inst : Module.module_inst)
    (interface_ident : qual_ident) (symbol : Symbol.t) (loc : location) (ident : ident) :
    unit t =
  let open Rewriter.Syntax in
  if mod_def.mod_decl.mod_decl_is_interface && not orig_mod_inst.mod_inst_is_interface
  then redeclared_module_as_interface_error loc ident interface_ident
  else if
    (not mod_def.mod_decl.mod_decl_is_interface) && orig_mod_inst.mod_inst_is_interface
  then redeclared_interface_as_module_error loc ident interface_ident
  else
    let _ =
      (* The module meets the interface's requirement if any of its parents is the
             required interface. *)
      let orig_mod_typ = orig_mod_inst.mod_inst_type in
      let implements_required =
        List.exists mod_def.mod_decl.mod_decl_returns ~f:(fun (mod_typ, _) ->
            QualIdent.equal mod_typ orig_mod_typ)
      in
      if not implements_required then
        must_implement_error loc (Symbol.kind symbol) ident orig_mod_typ interface_ident
    in
    let* expected = Rewriter.find_and_reify_module orig_mod_inst.mod_inst_type in
    if
      not
        (same_parameter_shape mod_def.mod_decl.mod_decl_parameters
           expected.mod_decl.mod_decl_parameters)
    then module_parameters_error loc (Symbol.kind symbol) ident
    else
      match orig_mod_inst.mod_inst_def with
      | Some _ -> redefined_error loc (Symbol.kind symbol) ident interface_ident
      | _ ->
          let* actual = Rewriter.resolve (QualIdent.from_ident ident) in
          check_module_type actual orig_mod_inst.mod_inst_type

(** A module instance [mod_inst] implementing the module instance [orig_mod_inst]. *)
let check_implements_mod_inst_by_inst (mod_inst : Module.module_inst)
    (orig_mod_inst : Module.module_inst) (interface_ident : qual_ident)
    (symbol : Symbol.t) (loc : location) (ident : ident) : unit t =
  let open Rewriter.Syntax in
  if mod_inst.mod_inst_is_interface && not orig_mod_inst.mod_inst_is_interface then
    redeclared_module_as_interface_error loc ident interface_ident
  else if (not mod_inst.mod_inst_is_interface) && orig_mod_inst.mod_inst_is_interface then
    redeclared_interface_as_module_error loc ident interface_ident
  else
    let* _, actual_symbol = Rewriter.resolve_and_find mod_inst.mod_inst_type in
    let* mod_inst_def = Rewriter.find_and_reify_module mod_inst.mod_inst_type in
    let* expected = Rewriter.find_and_reify_module orig_mod_inst.mod_inst_type in
    let actual_parameters =
      match mod_inst.mod_inst_def with
      | Some (Module.Apply _ | CanonicalApply _ | ApplyUnit _) -> Module.Structure
      | None | Some (Alias _) -> mod_inst_def.mod_decl.mod_decl_parameters
    in
    if not @@ Set.mem (implemented_interfaces actual_symbol) orig_mod_inst.mod_inst_type
    then
      must_implement_error loc (Symbol.kind symbol) ident orig_mod_inst.mod_inst_type
        interface_ident
    else if
      Option.is_none orig_mod_inst.mod_inst_def
      && not
           (same_parameter_shape actual_parameters expected.mod_decl.mod_decl_parameters)
    then
      Error.type_error loc
        "The module member does not preserve its interface's parameter shape"
    else
      match (mod_inst.mod_inst_def, orig_mod_inst.mod_inst_def) with
      | Some _, Some _ -> redefined_error loc (Symbol.kind symbol) ident interface_ident
      | None, Some _ ->
          redeclared_abstract_error loc (Symbol.kind symbol) ident interface_ident
      | _ ->
          let* actual = Rewriter.resolve (QualIdent.from_ident ident) in
          check_module_type actual orig_mod_inst.mod_inst_type

(* [manifest_subst] maps a manifest field's name in the interface's specs (`Impl.f`) to
   the field it stands for (`g`), so that specs naming either compare equal. *)
let check_implements_symbol ?(manifest_subst = Map.empty (module QualIdent))
    interface_ident (symbol : Symbol.t) (orig_symbol : Symbol.t) : unit t =
  let open Rewriter.Syntax in
  let loc = Symbol.to_loc symbol in
  let ident = Symbol.to_name symbol in
  match (symbol, orig_symbol) with
  (* An inherited field may be redeclared only as a manifest field naming an existing
     field; a plain redeclaration would add a second field, which is rejected below. *)
  | FieldDef ({ field_alias = Some target; _ } as field_def), FieldDef orig_field_def ->
      let* target_type = TypeExpr.expand_type_expr field_def.field_type
      and* orig_type = TypeExpr.expand_type_expr orig_field_def.field_type in
      if not (Type.equal target_type orig_type) then
        manifest_field_type_error loc ident target target_type interface_ident orig_type
      else if Bool.(field_def.field_is_ghost <> orig_field_def.field_is_ghost) then
        interface_field_ghost_error loc ident ~ghost:field_def.field_is_ghost
          interface_ident ~orig_ghost:orig_field_def.field_is_ghost
      else
        let* ext_hooks = Rewriter.current_ext_hooks in
        let modifiers (field : Module.field_def) =
          List.map field.field_ext ~f:ext_hooks.field_ext_to_string
          |> List.sort ~compare:String.compare
        in
        if not (List.equal String.equal (modifiers field_def) (modifiers orig_field_def))
        then interface_field_modifiers_error loc ident interface_ident
        else
          let* actual = Rewriter.find_and_reify target in
          let actual =
            match actual with
            | Module.FieldDef field -> field
            | _ -> Error.type_error loc "Expected a manifest field target"
          in
          let+ equal =
            field_constraints_equal actual.field_constraint
              orig_field_def.field_constraint
          in
          if not equal then
            Error.type_error loc
              (Printf.sprintf "Field %s has a different constraint from its interface"
                 (Ident.to_string_user ident))
  | TypeDef typ_def, TypeDef orig_typ_def -> (
      if Bool.(typ_def.type_def_rep <> orig_typ_def.type_def_rep) then
        rep_type_change_error loc ident interface_ident
      else
        match (typ_def.type_def_expr, orig_typ_def.type_def_expr) with
        | None, Some _ -> type_redeclared_abstract_error loc ident interface_ident
        | Some _tp, Some _orig_tp -> type_redefined_error loc ident interface_ident
        | _ -> Rewriter.return ())
  | VarDef var_def, VarDef orig_var_def ->
      check_implements_var var_def orig_var_def interface_ident symbol loc ident
  (* A mask member keeps its interface's parameters, and its interface's definition if it
     has one; otherwise its definition, or the default, is the implementation's. *)
  | MaskDef { mask_body = Some _; _ }, MaskDef { mask_body = Some _; _ }
    when not (Symbol.is_free symbol) ->
      mask_redefined_error loc ident interface_ident
  | MaskDef { mask_body = None; _ }, MaskDef { mask_body = Some _; _ } ->
      mask_redeclared_abstract_error loc ident interface_ident
  | MaskDef mask_def, MaskDef orig_mask_def -> (
      match List.zip mask_def.mask_formals orig_mask_def.mask_formals with
      | Unequal_lengths ->
          parameter_count_mismatch_error loc (Symbol.kind symbol) ident ident
            interface_ident
      | Ok pairs ->
          Rewriter.List.iter pairs ~f:(fun (formal, orig_formal) ->
              let+ equal = same_type formal.Type.var_type orig_formal.Type.var_type in
              if not equal then
                formal_parameter_mismatch_error loc formal.var_name (Symbol.kind symbol)
                  ident orig_formal.var_name ident interface_ident))
  | CallDef call_def, CallDef orig_call_def ->
      check_implements_callable call_def orig_call_def interface_ident symbol orig_symbol
        loc ident ~manifest_subst
  | ModDef mod_def, ModInst orig_mod_inst ->
      check_implements_mod_inst mod_def orig_mod_inst interface_ident symbol loc ident
  | ModInst mod_inst, ModInst orig_mod_inst ->
      check_implements_mod_inst_by_inst mod_inst orig_mod_inst interface_ident symbol loc
        ident
  | ModDef mod_def, ModDef _orig_mod_def ->
      (* If LHS is free, then we are checking an inherited module against itself, which is OK. *)
      if is_free mod_def.mod_decl.mod_decl_status then Rewriter.return ()
      else
        (* Otherwise, RHS is being redefined, which is not OK. *)
        redefined_error loc (Symbol.kind symbol) ident interface_ident
  | _ ->
      redeclared_from_interface_as_other_kind_error loc (Symbol.kind orig_symbol) ident
        interface_ident (Symbol.kind symbol)

(** A module may implement several interfaces only if they share no ancestor: Raven
    identifies module types by path, so two routes to the same declaration give types that
    do not unify (see test/ci/front-end/fail/diamond_modules.rav). *)
let check_parents_disjoint ~loc parent_ancestors =
  let rec go = function
    | [] | [ _ ] -> ()
    | (p_mid, p_ancestors) :: rest ->
        List.iter rest ~f:(fun (q_mid, q_ancestors) ->
            let shared = Set.inter p_ancestors q_ancestors in
            match Set.min_elt shared with
            | None -> ()
            | Some common -> shared_ancestor_error loc p_mid q_mid common);
        go rest
  in
  go parent_ancestors

(** The names that [symbol] mentions. A nested module's mentions of its own members are
    left out. *)
let rec mentioned_names ?(bodies = true) (symbol : Module.symbol) : Set.M(QualIdent).t =
  let empty = Set.empty (module QualIdent) in
  let arg_names acc = function
    | Module.ModArg qi -> Set.add acc qi
    | Module.TypeArg tp -> Type.scope_symbols ~acc tp
  in
  let inst_names acc (inst : Module.module_inst) =
    let acc = Set.add acc inst.mod_inst_type in
    match inst.mod_inst_def with
    | None -> acc
    | Some application ->
        List.fold
          (Module.application_args application)
          ~init:(Set.add acc (Module.application_target application))
          ~f:arg_names
  in
  match symbol with
  | TypeDef { type_def_expr; _ } ->
      Option.fold type_def_expr ~init:empty ~f:(fun acc tp -> Type.scope_symbols ~acc tp)
  | FieldDef { field_type; field_alias; _ } ->
      let acc = Type.scope_symbols field_type in
      Option.fold field_alias ~init:acc ~f:Set.add
  | VarDef { var_decl; var_init; _ } ->
      let acc = Type.scope_symbols var_decl.var_type in
      Option.fold var_init ~init:acc ~f:(fun acc e -> Expr.symbols ~acc e)
  | CallDef { call_decl; call_def } ->
      (* A procedure's body is left out: callables may be used before their definition. *)
      let acc =
        List.fold (call_decl.call_decl_precond @ call_decl.call_decl_postcond) ~init:empty
          ~f:(fun acc spec -> Expr.symbols ~acc spec.spec_form)
      in
      let acc =
        match call_def with
        | FuncDef { func_body = Some e } when bodies -> Expr.symbols ~acc e
        | _ -> acc
      in
      let acc =
        List.fold
          (call_decl.call_decl_formals @ call_decl.call_decl_returns
         @ call_decl.call_decl_locals)
          ~init:acc
          ~f:(fun acc var_decl -> Set.remove acc (QualIdent.from_ident var_decl.var_name))
      in
      let acc =
        List.fold (call_decl.call_decl_formals @ call_decl.call_decl_returns) ~init:acc
          ~f:(fun acc var_decl -> Type.scope_symbols ~acc var_decl.var_type)
      in
      Option.fold call_decl.call_decl_alias ~init:acc ~f:Set.add
  | MaskDef { mask_formals; mask_body; _ } ->
      let acc =
        List.fold mask_formals ~init:empty ~f:(fun acc var_decl ->
            Type.scope_symbols ~acc var_decl.var_type)
      in
      List.fold (Option.value mask_body ~default:[]) ~init:acc ~f:(fun acc (head, _) ->
          Set.add acc (Callable.mask_head_name head))
  | ModInst inst -> inst_names empty inst
  | ModDef md ->
      let own =
        List.fold md.mod_def
          ~init:(Set.empty (module Ident))
          ~f:(fun acc -> function
            | Module.SymbolDef s -> Set.add acc (Symbol.to_name s) | Import _ -> acc)
      in
      let acc =
        List.fold md.mod_decl.mod_decl_returns ~init:empty ~f:(fun acc (qi, args) ->
            List.fold args ~init:(Set.add acc qi) ~f:arg_names)
      in
      let acc = List.fold (Module.formals md.mod_decl) ~init:acc ~f:inst_names in
      let acc =
        List.fold md.mod_def ~init:acc ~f:(fun acc -> function
          | Module.SymbolDef s -> Set.union acc (mentioned_names ~bodies s)
          | Import _ -> acc)
      in
      Set.filter acc ~f:(fun qi ->
          match QualIdent.to_list qi with
          | first :: _ -> not (Set.mem own first)
          | [] -> true)
  | ConstrDef _ | DestrDef _ -> empty

(** The member of the module [mod_qual_ident] that [qi] names, if [qi] is relative to the
    module or qualified by it. *)
let member_of ~(mod_qual_ident : qual_ident) (qi : qual_ident) : ident option =
  let prefix = QualIdent.to_list mod_qual_ident in
  let comps = QualIdent.to_list qi in
  let comps =
    if List.is_prefix comps ~prefix ~equal:Ident.equal then
      List.drop comps (List.length prefix)
    else comps
  in
  List.hd comps

module IntGraph = Graph.Make (Int)

(** Orders the members [fixed] and [others] of the module [mod_qual_ident]. The members in
    [fixed] keep their order, as a module must be defined before it is used (see
    [ModuleTyping.check]), and each member comes after the members it mentions. Of the
    members ready to come next, those in [others] come first, in their order. Members that
    mention each other keep the order of [fixed] followed by [others]. *)
let order_members ~(mod_qual_ident : qual_ident) ~(fixed : Module.module_instr list)
    ~(others : Module.module_instr list) : Module.module_instr list =
  let members = Array.of_list (fixed @ others) in
  let num_fixed = List.length fixed in
  let index_of_name =
    Array.foldi members
      ~init:(Map.empty (module Ident))
      ~f:(fun i acc -> function
        | Module.SymbolDef s -> (
            match Map.add acc ~key:(Symbol.to_name s) ~data:i with
            | `Ok acc -> acc
            | `Duplicate -> acc)
        | Import _ -> acc)
  in
  (* Closed source modules expose exact names; other wildcard imports are conservative. *)
  let import_may_export import qi =
    match member_of ~mod_qual_ident qi with
    | None -> false
    | Some head when not import.Module.import_all ->
        Ident.equal head (QualIdent.unqualify import.import_name)
    | Some head ->
        let imported =
          Option.bind
            (member_of ~mod_qual_ident import.import_name)
            ~f:(Map.find index_of_name)
        in
        begin match Option.map imported ~f:(Array.get members) with
        | Some (Module.SymbolDef (ModDef md))
          when List.is_empty md.mod_decl.mod_decl_returns
               && (not
                     (List.exists md.mod_def ~f:(function
                       | Module.Import _
                       | SymbolDef
                           (TypeDef { type_def_expr = Some (App (Data _, _, _)); _ }) ->
                           true
                       | SymbolDef _ -> false)))
               && (QualIdent.equal import.import_name
                     (QualIdent.from_ident md.mod_decl.mod_decl_name)
                  || QualIdent.equal import.import_name
                       (QualIdent.append mod_qual_ident md.mod_decl.mod_decl_name)) ->
            List.exists md.mod_def ~f:(function
              | Module.SymbolDef symbol -> Ident.equal head (Symbol.source_name symbol)
              | Import _ -> false)
        | Some _ | None -> true
        end
  in
  let deps i =
    (* Callables are declared up front; their users need the headers' module
       dependencies, without waiting for the callable bodies. *)
    let rec add_dependency ~imports ~before (seen, dependencies) qi =
      match Option.bind (member_of ~mod_qual_ident qi) ~f:(Map.find index_of_name) with
      | Some j when j <> i && not (Set.mem seen j) ->
          let seen = Set.add seen j in
          begin match members.(j) with
          | Module.SymbolDef (CallDef _ as symbol) ->
              Set.fold
                (mentioned_names ~bodies:false symbol)
                ~init:(seen, dependencies)
                ~f:(add_dependency ~imports:true ~before:j)
          | Module.SymbolDef _ | Import _ -> (seen, Set.add dependencies j)
          end
      | Some _ -> (seen, dependencies)
      | None when not imports -> (seen, dependencies)
      | None ->
          let dependencies =
            Array.foldi members ~init:dependencies ~f:(fun j dependencies -> function
              | Module.Import import when j < before && j < num_fixed ->
                  if import_may_export import qi then Set.add dependencies j
                  else dependencies
              | Module.SymbolDef _ | Import _ -> dependencies)
          in
          (seen, dependencies)
    in
    let mentioned =
      match members.(i) with
      | Module.SymbolDef s ->
          Set.fold (mentioned_names s)
            ~init:(Set.empty (module Int), Set.empty (module Int))
            ~f:(add_dependency ~imports:false ~before:i)
          |> snd |> Set.to_list
      | Import _ -> []
    in
    if i > 0 && i < num_fixed then (i - 1) :: mentioned else mentioned
  in
  let graph =
    List.fold
      (List.range 0 (Array.length members))
      ~init:IntGraph.empty
      ~f:(fun g i ->
        IntGraph.add_edges (IntGraph.add_vertex g i) i (Set.of_list (module Int) (deps i)))
  in
  (* Of two members ready to come next, the one in [others] comes first. *)
  let compare_priority i j =
    let in_others k = k >= num_fixed in
    match (in_others i, in_others j) with
    | true, false -> -1
    | false, true -> 1
    | _ -> Int.compare i j
  in
  let sccs = List.map (IntGraph.topsort graph) ~f:(List.sort ~compare:Int.compare) in
  let scc_of =
    List.foldi sccs
      ~init:(Map.empty (module Int))
      ~f:(fun c acc scc ->
        List.fold scc ~init:acc ~f:(fun acc i -> Map.set acc ~key:i ~data:c))
  in
  let scc_deps =
    List.map sccs ~f:(fun scc ->
        List.fold scc
          ~init:(Set.empty (module Int))
          ~f:(fun acc i ->
            List.fold (deps i) ~init:acc ~f:(fun acc j ->
                Set.add acc (Map.find_exn scc_of j))))
    |> Array.of_list
  in
  let sccs = Array.of_list sccs in
  let scc_priority c =
    List.min_elt sccs.(c) ~compare:compare_priority |> Option.value_exn
  in
  let rec emit done_sccs acc remaining =
    if Set.is_empty remaining then List.rev acc
    else
      let ready =
        Set.filter remaining ~f:(fun c ->
            Set.for_all scc_deps.(c) ~f:(fun d -> d = c || Set.mem done_sccs d))
      in
      let next =
        Set.to_list ready
        |> List.min_elt ~compare:(fun c d ->
            compare_priority (scc_priority c) (scc_priority d))
        |> Option.value_exn
      in
      let acc = List.fold sccs.(next) ~init:acc ~f:(fun acc i -> members.(i) :: acc) in
      emit (Set.add done_sccs next) acc (Set.remove remaining next)
  in
  emit
    (Set.empty (module Int))
    []
    (Set.of_list (module Int) (List.range 0 (Array.length sccs)))

(** A non-callable member without a definition, like those the check below rejects in a
    non-interface module. Callables are left out: a free callable without a body had its
    body dropped when it was freed. *)
let symbol_is_abstract = function
  | Module.TypeDef { type_def_expr = None; _ }
  | ModInst { mod_inst_def = None; _ }
  | VarDef { var_decl = { var_const = true; _ }; var_init = None; _ } ->
      true
  | _ -> false

(** Included files, the standard library among them, are marked [MachineFree] so that they
    are not verified again. An abstract member that a concrete module inherits from one of
    their interfaces must not arrive free, or the module would owe neither its definition
    nor, for an axiom, its proof. A [free] written by the user stays [UserFree]. Abstract
    callables are never freed, so this concerns types, values and module instances. *)
let un_free_inherited ~(m : Module.t) ~parent_status ~parent_is_interface symbol =
  match (parent_status, Symbol.free_status symbol) with
  | MachineFree, (NotFree | MachineFree)
    when parent_is_interface
         && (not m.mod_decl.mod_decl_is_interface)
         && symbol_is_abstract symbol ->
      Module.set_symbol_status NotFree symbol
  | _ -> symbol

let rec remove_generated_datatype_members instructions =
  List.filter_map instructions ~f:(function
    | Module.SymbolDef (ConstrDef _ | DestrDef _) -> None
    | SymbolDef (ModDef definition) ->
        Some
          (Module.SymbolDef
             (ModDef
                {
                  definition with
                  mod_def = remove_generated_datatype_members definition.mod_def;
                }))
    | instruction -> Some instruction)

(** The member [parent_symbol] of the interface [parent_ident] as inherited by [m]. *)
let inherit_member ~(m : Module.t) ~parent_status ~parent_is_interface parent_ident
    parent_symbol =
  let parent_symbol_ident = Symbol.to_name parent_symbol in
  let annotate_error_msg = function
    | Module.CallDef ({ call_decl; _ } as call) as symbol ->
        let annotate_spec spec =
          let error =
            ( Error.RelatedLoc,
              Symbol.to_loc parent_symbol,
              inherited_member_msg (Symbol.kind symbol) parent_symbol_ident
                (Symbol.kind parent_symbol) parent_ident )
          in
          {
            spec with
            Stmt.spec_error = Stmt.mk_const_spec_error error :: spec.Stmt.spec_error;
          }
        in
        let call_decl =
          {
            call_decl with
            call_decl_precond = List.map ~f:annotate_spec call_decl.call_decl_precond;
            call_decl_postcond = List.map ~f:annotate_spec call_decl.call_decl_postcond;
            call_decl_loc = m.mod_decl.mod_decl_loc;
          }
        in
        Module.CallDef { call with call_decl }
    | symbol -> symbol
  in
  Logs.debug (fun m -> m !"Inheriting symbol %{Ident}" parent_symbol_ident);
  let symbol = un_free_inherited ~m ~parent_status ~parent_is_interface parent_symbol in
  let symbol =
    match symbol with
    | CallDef
        ({
           call_decl =
             { call_decl_ancestry = Some ({ ancestry_kind = Within; _ } as clause); _ };
           _;
         } as call)
      when not m.mod_decl.mod_decl_is_interface ->
        (* A defined invariant keeps its definition, so its ancestor is its parent. The
           parent's contract retains the promise to check against the implementation. *)
        let ancestry =
          if Callable.is_abstract call then None
          else Some { clause with ancestry_kind = Parent }
        in
        Module.CallDef
          { call with call_decl = { call.call_decl with call_decl_ancestry = ancestry } }
    | _ -> symbol
  in
  match symbol with
  | CallDef call when not @@ Callable.is_abstract call ->
      Module.CallDef (Callable.set_machine_free call)
  | CallDef ({ call_decl = { call_decl_kind = Lemma; _ }; _ } as call)
    when Callable.is_abstract call && not m.mod_decl.mod_decl_is_interface ->
      let loc = m.mod_decl.mod_decl_loc in
      (* Keep 'auto' for everything but the associativity of an RA: a concrete RA
         checks it, but with three variables it would cost more instantiations than
         it saves as an auto lemma. *)
      let auto =
        call.call_decl.call_decl_is_auto
        && String.(call.call_decl.call_decl_name |> Ident.name <> "compAssoc")
      in
      let call =
        {
          Callable.call_decl = { call.call_decl with call_decl_is_auto = auto };
          call_def = ProcDef { proc_body = Some (Stmt.mk_skip ~loc) };
        }
      in
      let call =
        if is_free m.mod_decl.mod_decl_status then Callable.set_machine_free call
        else call
      in
      annotate_error_msg (CallDef call)
  | ModDef mod_def ->
      ModDef
        (Module.set_machine_free
           { mod_def with mod_def = remove_generated_datatype_members mod_def.mod_def })
  | symbol -> annotate_error_msg symbol

(** Checks that the module [mod_qual_ident] with members [mod_def] does not make two
    fields of its interfaces, named by [is_interface_member], the same, nor one of them
    and a field in an inherited module, named by [is_inherited_module]: code that knows
    only the interfaces relies on their being different. *)
let check_renamed_fields ~is_interface_member ~is_inherited_module ~mod_qual_ident mod_def
    =
  let open Rewriter.Syntax in
  let field_def = function
    | Module.SymbolDef (FieldDef field) when is_interface_member field.field_name ->
        Some field
    | _ -> None
  in
  let fields = List.filter_map mod_def ~f:field_def in
  if List.for_all fields ~f:(fun field -> Option.is_none field.field_alias) then
    Rewriter.return ()
  else
    let* fields =
      Rewriter.List.map fields ~f:(fun field ->
          let name = QualIdent.append mod_qual_ident field.field_name in
          let field_type =
            match field.field_type with App (Fld, [ typ ], _) -> typ | typ -> typ
          in
          let+ field_type = TypeExpr.expand_type_expr field_type in
          (field, (Option.value field.field_alias ~default:name, field_type)))
    in
    let+ table = Rewriter.get_table in
    List.iter fields ~f:(fun (field, (named, _)) ->
        if
          Option.is_some field.Module.field_alias
          && FieldAliasing.may_be_nested table ~scope:mod_qual_ident
               ~is_member:is_inherited_module named
        then renamed_to_nested_field_error field.field_loc field.field_name);
    let check_against earlier ((field, named) as current) =
      List.iter (List.rev earlier) ~f:(fun (other, other_named) ->
          match FieldAliasing.relate table other_named named with
          | Distinct -> ()
          | Same | Possibly_same ->
              let renamed, other =
                if Option.is_some field.Module.field_alias then (field, other)
                else (other, field)
              in
              renamed_fields_error renamed.field_loc renamed.field_name
                other.Module.field_name);
      current :: earlier
    in
    let _ = List.fold fields ~init:[] ~f:check_against in
    ()

let inherit_within expected = function
  | Module.SymbolDef
      (CallDef
         ({
            call_decl =
              {
                call_decl_kind = Invariant;
                call_decl_ancestry = None;
                call_decl_alias = None;
                _;
              } as decl;
            _;
          } as call)) as instr ->
      begin match Map.find expected decl.call_decl_name with
      | Some
          (Module.CallDef
             {
               call_decl =
                 {
                   call_decl_ancestry = Some ({ ancestry_kind = Within; _ } as clause);
                   call_decl_formals;
                   _;
                 };
               _;
             }) ->
          begin match List.zip call_decl_formals decl.call_decl_formals with
          | Ok pairs ->
              let map = Expr.formal_renaming pairs in
              let clause =
                {
                  clause with
                  ancestry_args =
                    List.map clause.ancestry_args ~f:(fun e -> Expr.alpha_renaming e map);
                }
              in
              Module.SymbolDef
                (CallDef
                   {
                     call with
                     call_decl = { decl with call_decl_ancestry = Some clause };
                   })
          | Unequal_lengths -> instr
          end
      | _ -> instr
      end
  | instr -> instr

(** Merges the members of the interface [parent_ident] into [mod_def], the members of [m]:
    a member of the interface that [m] neither defines nor has as a formal is inherited.
    Returns the merged members, ordered by [order_members], the members of the interface
    that [m] defines, to be checked against it, and the inherited members as they are
    declared in the interface. *)
let merge_defs ~(m : Module.t) ~(mod_qual_ident : qual_ident)
    ~(mod_def_formals : Module.module_instr list) ~(defined_symbols : Set.M(Ident).t)
    ~parent_status ~parent_is_interface parent_ident parent_mod_def mod_def =
  let open Rewriter.Syntax in
  let* matches, parent_mod_def, instance_subst =
    OverloadMatching.match_overloads ~m ~mod_qual_ident ~mod_def_formals ~mod_def
      ~parent_ident parent_mod_def
  in
  let formals =
    List.fold_left
      ~init:(Set.empty (module Ident))
      ~f:(fun acc -> function
        | Module.SymbolDef (ModInst mod_inst) -> Set.add acc mod_inst.mod_inst_name
        | _ -> acc)
      mod_def_formals
  in
  let is_member = function
    | Module.SymbolDef (ConstrDef _ | DestrDef _) -> false
    | SymbolDef _ -> true
    | Import _ -> false
  in
  let to_check, inherited =
    List.fold parent_mod_def
      ~init:(Map.empty (module Ident), [])
      ~f:(fun (to_check, inherited) -> function
        | Module.SymbolDef parent_symbol as instr when is_member instr ->
            let name = Symbol.to_name parent_symbol in
            let name = Map.find matches name |> Option.value ~default:name in
            if Set.mem formals name || Set.mem defined_symbols name then
              (Map.add_exn to_check ~key:name ~data:parent_symbol, inherited)
            else (to_check, parent_symbol :: inherited)
        | _ -> (to_check, inherited))
  in
  let inherited = List.rev inherited in
  let inherited_instr parent_symbol =
    Module.SymbolDef
      (inherit_member ~m ~parent_status ~parent_is_interface parent_ident parent_symbol)
  in
  let fixed =
    List.filter mod_def ~f:(function
      | Module.SymbolDef (ConstrDef _ | DestrDef _) -> false
      | _ -> true)
  in
  let fixed =
    if m.mod_decl.mod_decl_is_interface then List.map fixed ~f:(inherit_within to_check)
    else fixed
  in
  Rewriter.return
    ( order_members ~mod_qual_ident ~fixed ~others:(List.map inherited ~f:inherited_instr),
      to_check,
      List.map inherited ~f:(fun parent_symbol -> (parent_ident, parent_symbol)),
      instance_subst )

(** The parents of [m]: its return types, the interfaces it implements, its first parent
    and that parent's formals, and its members merged with theirs, with those to check
    against the interfaces and the inherited members, each with its interface. *)
let merge_parents ~(m : Module.t) ~(is_root : bool) ~(mod_qual_ident : qual_ident)
    ~(mod_def : Module.module_instr list) ~(mod_def_formals : Module.module_instr list)
    ~(defined_symbols : Set.M(Ident).t) =
  let open Rewriter.Syntax in
  (* Disjointness is checked on the parents as declared, before the substitution below
       renames each parent to this module. *)
  let* () =
    match m.mod_decl.mod_decl_returns with
    | [] | [ _ ] -> Rewriter.return ()
    | returns ->
        let+ parent_ancestors =
          Rewriter.List.map returns ~f:(fun (mid, _args) ->
              let* qual_ident, symbol =
                Rewriter.resolve_and_find_interface ~in_header:true mid
              in
              let+ symbol = Rewriter.Symbol.reify symbol in
              match symbol with
              | Module.ModDef interface ->
                  (mid, Set.add interface.mod_decl.mod_decl_interfaces qual_ident)
              | _ -> (mid, Set.singleton (module QualIdent) qual_ident))
        in
        check_parents_disjoint ~loc:m.mod_decl.mod_decl_loc parent_ancestors
  in
  (* Each parent, resolved, with its formals renamed to its arguments and its name to
     this module's. *)
  let* parents =
    Rewriter.List.map m.mod_decl.mod_decl_returns ~f:(fun (mid, args) ->
        Logs.debug (fun mm ->
            mm
              !"ModuleTyping.check: module %{Ident}: checking return type %{QualIdent}"
              (Symbol.to_name (ModDef m)) mid);
        let* qual_interface_ident, interface_symbol =
          Rewriter.resolve_and_find_interface ~in_header:true mid
        in
        (* The formals of the parent; an instance has none left. *)
        let formals =
          Rewriter.Symbol.extract interface_symbol ~f:(fun _ _ -> function
            | Module.ModDef parent ->
                if Rewriter.Symbol.is_module_instance interface_symbol then []
                else Module.formals parent.mod_decl
            | symbol ->
                parent_not_module_error (QualIdent.to_loc mid) (Symbol.kind symbol) mid)
        in
        (* A parameterized parent's formals are substituted by its arguments first, then
             its name by this module's; in the other order, a mapping for `Base.A` would
             no longer match. *)
        let* arg_subst =
          Rewriter.List.map
            (List.mapi args ~f:(fun i arg -> (List.nth formals i, arg)))
            ~f:(function
              | _, Module.ModArg qi ->
                  let base = QualIdent.unqualify qi in
                  if
                    QualIdent.is_local qi
                    && List.exists (Module.formals m.mod_decl) ~f:(fun formal ->
                        Ident.equal formal.mod_inst_name base)
                  then
                    (* An argument naming one of this module's formals: these are not in
                         the symbol table yet, so point at the formal directly. *)
                    Rewriter.return (QualIdent.append mod_qual_ident base)
                  else
                    let+ qi = Rewriter.resolve qi in
                    qi
              | Some formal, Module.TypeArg tp ->
                  let formal_iface =
                    Rewriter.Symbol.extract interface_symbol ~f:(fun _ requalify _ ->
                        requalify formal.mod_inst_type)
                  in
                  rep_module_of_type_arg formal formal_iface tp
              | None, Module.TypeArg _ ->
                  arg_mismatch_error "Interface" (QualIdent.to_loc mid) (Type.Var mid)
                    (List.length formals))
        in
        let* interface_symbol =
          match interface_symbol with
          | _ when List.is_empty arg_subst -> Rewriter.return interface_symbol
          | _ -> (
              match List.zip formals arg_subst with
              | Ok pairs ->
                  Rewriter.List.fold_left pairs ~init:interface_symbol
                    ~f:(fun sym (formal, arg_qi) ->
                      let formal_iface =
                        Rewriter.Symbol.extract sym ~f:(fun _ requalify _ ->
                            requalify formal.mod_inst_type)
                      in
                      let+ () = check_module_type arg_qi formal_iface in
                      bind_parameter sym formal arg_qi)
              | Unequal_lengths ->
                  arg_mismatch_error "Interface" (QualIdent.to_loc mid) (Type.Var mid)
                    (List.length formals))
        in
        let interface_symbol =
          Rewriter.Symbol.extend_subst
            (qual_interface_ident, QualIdent.to_list mod_qual_ident)
            interface_symbol
        in

        (* Read off the symbol as resolved: the reified declaration below does not carry
             the flag. *)
        let parent_is_interface =
          Rewriter.Symbol.extract interface_symbol ~f:(fun _ _ -> function
            | Ast.Module.ModDef md -> md.mod_decl.mod_decl_is_interface
            | _ -> false)
        in
        let* interface_symbol = Rewriter.Symbol.reify interface_symbol in
        let* () =
          Rewriter.Logs.debug (fun printers mm ->
              mm
                !"ModuleTyping.check: %{Ident}: checking return type %a: reified; \n\
                 \ qual_interface_ident: %{QualIdent} \n\
                 \ mid: %{QualIdent}"
                (Symbol.to_name (ModDef m)) printers.pr_symbol interface_symbol
                qual_interface_ident mid)
        in
        Rewriter.return
          (qual_interface_ident, mid, arg_subst, parent_is_interface, interface_symbol))
  in
  let parent_defs =
    List.filter_map parents ~f:(function
      | qual_interface_ident, mid, args, parent_is_interface, ModDef interface ->
          Some (qual_interface_ident, mid, args, parent_is_interface, interface)
      | _ -> None)
  in
  match parent_defs with
  (* Without parents, the module's own members stand. *)
  | [] ->
      let mod_ident = QualIdent.from_ident m.mod_decl.mod_decl_name in
      let interfaces =
        if is_root then m.mod_decl.mod_decl_interfaces
        else Set.add m.mod_decl.mod_decl_interfaces mod_qual_ident
      in
      Rewriter.return
        ([], interfaces, mod_ident, None, [], (m.mod_def, Map.empty (module Ident), []))
  | first_parent :: _ ->
      (* Merge each parent in turn, threading the accumulated definition, so
             a later parent sees earlier parents' members as already defined. *)
      let* returns, interfaces, formals, instance_subst, merged, to_check, inherited =
        Rewriter.List.fold_left parent_defs
          ~init:
            ( [],
              Set.empty (module QualIdent),
              None,
              [],
              m.mod_def,
              Map.empty (module Ident),
              [] )
          ~f:(fun
              (returns, interfaces, formals, instance_subst, mod_def, to_check, inherited)
              (qual_interface_ident, _mid, args, parent_is_interface, interface)
            ->
            let* merged, to_check', inherited', parent_instance_subst =
              merge_defs ~m ~mod_qual_ident ~mod_def_formals ~defined_symbols
                ~parent_status:interface.mod_decl.mod_decl_status ~parent_is_interface
                qual_interface_ident interface.mod_def mod_def
            in
            let to_check =
              Map.fold to_check' ~init:to_check ~f:(fun ~key ~data acc ->
                  match Map.add acc ~key ~data:(qual_interface_ident, data) with
                  | `Ok acc -> acc
                  | `Duplicate ->
                      inherited_twice_error m.mod_decl.mod_decl_loc key
                        (ProgUtils.source_module_name m.mod_decl.mod_decl_name))
            in
            (* Only an unapplied parameterised parent imposes its formals on
                   this module; an applied one supplied them as arguments. *)
            let formals =
              match (formals, args) with
              | Some required, [] when not (Module.is_structure interface.mod_decl) ->
                  if
                    not
                      (same_parameter_shape required
                         interface.mod_decl.mod_decl_parameters)
                  then
                    Error.type_error m.mod_decl.mod_decl_loc
                      "The interfaces impose incompatible module parameter shapes";
                  formals
              | Some _, _ | None, _ :: _ -> formals
              | None, [] ->
                  if Module.is_structure interface.mod_decl then None
                  else Some interface.mod_decl.mod_decl_parameters
            in
            Rewriter.return
              ( (qual_interface_ident, List.map args ~f:(fun qi -> Module.ModArg qi))
                :: returns,
                Set.union interfaces
                  (Set.add interface.mod_decl.mod_decl_interfaces qual_interface_ident),
                formals,
                instance_subst @ parent_instance_subst,
                merged,
                to_check,
                inherited' :: inherited ))
      in
      let qual_first, _, _, _, _ = first_parent in
      Rewriter.return
        ( List.rev returns,
          interfaces,
          qual_first,
          formals,
          instance_subst,
          (merged, to_check, List.concat (List.rev inherited)) )

(** A callable that omits its contract -- no `requires`, `ensures` or `opens` -- inherits
    the contract of the interface member it implements, with the interface's parameters
    renamed to its own. A [depends] bound is not inherited: the realization checks it. *)
let inherit_contract ~diagnostics
    (symbols_to_check : (qual_ident * Module.symbol) Map.M(Ident).t) = function
  | Module.SymbolDef (CallDef ({ call_decl; _ } as call)) as instr
    when Option.is_none call_decl.call_decl_alias
         && List.is_empty call_decl.call_decl_precond
         && List.is_empty call_decl.call_decl_postcond
         && Option.is_none call_decl.call_decl_bound -> (
      match Map.find symbols_to_check call_decl.call_decl_name with
      | Some (interface_ident, (CallDef orig as orig_symbol)) -> (
          let orig_decl = orig.call_decl in
          let renaming =
            List.zip
              (orig_decl.call_decl_formals @ orig_decl.call_decl_returns)
              (call_decl.call_decl_formals @ call_decl.call_decl_returns)
          in
          match renaming with
          | Unequal_lengths -> instr
          | Ok pairs ->
              let map = Expr.formal_renaming pairs in
              let rename e = Expr.alpha_renaming e map in
              let inherited =
                ( Error.RelatedLoc,
                  Symbol.to_loc orig_symbol,
                  Printf.sprintf
                    !"Contract inherited from %s %{QualIdent}.%{Ident}"
                    (Symbol.kind orig_symbol) interface_ident call_decl.call_decl_name )
              in
              let inherit_spec (spec : Stmt.spec) =
                {
                  spec with
                  spec_form = rename spec.spec_form;
                  spec_trigs = List.map spec.spec_trigs ~f:(List.map ~f:rename);
                  spec_error = spec.spec_error @ [ Stmt.mk_const_spec_error inherited ];
                }
              in
              let call_decl =
                {
                  call_decl with
                  call_decl_precond = List.map orig_decl.call_decl_precond ~f:inherit_spec;
                  call_decl_postcond =
                    List.map orig_decl.call_decl_postcond ~f:inherit_spec;
                  call_decl_bound =
                    Option.map (Callable.opens_clause orig_decl) ~f:(fun clause ->
                        {
                          clause with
                          bound_entries =
                            List.map clause.bound_entries ~f:(fun (head, args) ->
                                (head, List.map args ~f:rename));
                        });
                }
              in
              let () =
                EditorAnnotations.record_inherited_contract ~diagnostics
                  ~member:call_decl.call_decl_name ~source:interface_ident
                  ~source_loc:(Symbol.to_loc orig_symbol) ~renaming:pairs orig_decl
              in
              Module.SymbolDef (CallDef { call with call_decl }))
      | _ -> instr)
  | instr -> instr
