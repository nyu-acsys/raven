(** Computes witnesses and eliminates existential resource assertions. *)

open Base
open Ast
open Ast.Stmt
open Ast.Expr
open Util
open HeapNames

type conditions = Expr.t list
type universal_quants = { univ_vars : (ident * var_decl) list; triggers : expr list list }

(* Helpers are pure functions. Abstract entry views as formals while building a helper,
   and restore the views in its arguments at the statement that calls it. *)
let abstract_resource_views views expr =
  Expr.fold_map
    ~enter:(fun () views _ vars -> ((), views, vars))
    ~app:(fun () views constr args attr ->
      match (constr, args) with
      | ResourceView family, [] ->
          let name = resource_heap_name family in
          let actual = App (constr, [], attr) in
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

let captured_var views ident =
  let open Rewriter.Syntax in
  match Map.find views ident with
  | Some (decl, _) -> Rewriter.return decl
  | None ->
      let* symbol = Rewriter.find (QualIdent.from_ident ident) in
      Rewriter.Symbol.reify_var_decl symbol

(** The prefix of the variables that an unfold binds the existentials of a predicate
    instance to. A later fold of the instance uses them as its witnesses where the user
    gives none; witness computation replaces them by computed witnesses where it finds
    some. *)
let fallback_prefix = "$unfolded$"

let is_fallback (x : Ident.t) = String.is_prefix x.ident_name ~prefix:fallback_prefix

(** The prefix of the variables that a call binds the existentials of its callee's
    postconditions to. A later exhale or assertion uses them as witnesses, see
    [held_fallbacks]. *)
let returned_prefix = "$returned$"

(** The witness [guard ? a : b]. Witnesses of one existential may spell its type
    differently, as an alias and its definition, whose join is [Any]: it then has [b]'s
    type. *)
let witness_ite ?loc guard a b =
  let ite = Expr.mk_ite ?loc guard a b in
  if Type.equal (Expr.to_type ite) Type.any then Expr.set_type ite (Expr.to_type b)
  else ite

type fallback = { existential : Ident.t; value : expr; origin : string }
(** A witness of [existential] for where none is computed: [value], described by [origin].
*)

(** The prefix of the existentials that a fold's fallback witnesses become again, apart
    from every name of the program. *)
let abstracted_prefix = "$abstracted$"

(** The name of the existential [x], as the user wrote it. *)
let source_name (x : Ident.t) =
  Option.value
    (String.chop_prefix (Ident.name x) ~prefix:abstracted_prefix)
    ~default:(Ident.name x)

(** [expr] with the existentials [vds] bound where the original existentials were: around
    the smallest part of it, through conjunctions, conditionals and implications, that
    contains all occurrences of each. *)
let rec requantify ~loc (vds : var_decl list) (expr : expr) : expr =
  let occurs e (vd : var_decl) = Set.mem (Expr.local_vars e) vd.var_name in
  let here vds e = match vds with [] -> e | _ -> Expr.mk_binder ~loc Exists vds e in
  let vds = List.filter vds ~f:(occurs expr) in
  match (vds, expr) with
  | [], _ -> expr
  | _, App (Ite, [ c; a; b ], attr) ->
      let shared, rest =
        List.partition_tf vds ~f:(fun vd -> occurs c vd || (occurs a vd && occurs b vd))
      in
      here shared
        (App
           ( Ite,
             [
               c;
               requantify ~loc (List.filter rest ~f:(occurs a)) a;
               requantify ~loc (List.filter rest ~f:(occurs b)) b;
             ],
             attr ))
  | _, App (And, args, attr) ->
      let shared, rest =
        List.partition_tf vds ~f:(fun vd -> List.count args ~f:(fun a -> occurs a vd) > 1)
      in
      here shared
        (Expr.mk_and ~loc:attr.expr_loc
           (List.map args ~f:(fun a -> requantify ~loc (List.filter rest ~f:(occurs a)) a)))
  | _, App (Impl, [ c; b ], attr) ->
      let shared, rest = List.partition_tf vds ~f:(occurs c) in
      here shared (App (Impl, [ c; requantify ~loc rest b ], attr))
  | _ -> here vds expr

let ident_to_skolem_fn_ident ~loc ident =
  Ident.fresh_member loc ("$skolem_" ^ Ident.to_string ident)

type skolem_function_def = {
  universal_quants : universal_quants;
  var_decl : var_decl;
  preconds : expr list;
  postconds : expr list;
  optn_args : (var_decl * expr) list;
  skolem_fn_id : ident;
  loc : location;
}
(** Whether [e] applies a function that names a witness read off the heap. *)

(** `generate_skolem_function` generates the symbol for the skolem function to be added.
    These are type-checked and added to the state by `generate_skolem_functions`. *)
let generate_skolem_function (universal_quants : universal_quants) (var_decl : var_decl)
    ?(preconds : expr list = []) ?(postconds : expr list = [])
    ?(optn_args : (var_decl * expr) list = []) ~skolem_id ~loc :
    (Module.symbol * expr) Rewriter.t =
  let open Rewriter.Syntax in
  let univ_quants_list = universal_quants.univ_vars in

  let skolem_fn_ident = skolem_id in

  let* () =
    Rewriter.Logs.debug (fun printers m ->
        m
          "WitnessComputation.generate_skolem_function INIT: skolem_fn_ident: %a \n\
          \ universal_quants: %a \n\
          \ var_decl: %a \n\
          \ preconds: %a \n\
          \ postconds: %a \n\
          \ optn_args: %a \n\
          \ "
          Ident.pr skolem_fn_ident printers.pr_type_var_decl_list
          (List.map ~f:snd universal_quants.univ_vars)
          printers.pr_type_var_decl var_decl printers.pr_expr_list preconds
          printers.pr_expr_list postconds
          (Util.Print.pr_list_comma (fun ppf (vd, e) ->
               Stdlib.Format.fprintf ppf "%a -> %a" printers.pr_type_var_decl vd
                 printers.pr_expr e))
          optn_args)
  in

  let formal_var_decls =
    List.map univ_quants_list ~f:(fun (v, v_decl) ->
        {
          Type.var_name = v_decl.var_name;
          var_loc = loc;
          var_type = v_decl.var_type |> Type.set_ghost true;
          var_const = true;
          var_ghost = true;
          var_implicit = false;
        })
    @ List.map optn_args ~f:(fun (v_decl, _) ->
        {
          Type.var_name = v_decl.var_name;
          var_loc = loc;
          var_type = v_decl.var_type |> Type.set_ghost true;
          var_const = true;
          var_ghost = true;
          var_implicit = false;
        })
  in

  let ret_var_decl =
    {
      Type.var_name = Ident.fresh loc ("ret_" ^ Ident.to_string var_decl.var_name);
      var_loc = loc;
      var_type = var_decl.var_type |> Type.set_ghost true;
      var_const = true;
      var_ghost = true;
      var_implicit = false;
    }
  in

  let preconds, postconds =
    let ret_var_renam_map =
      Map.singleton
        (module QualIdent)
        (QualIdent.from_ident var_decl.var_name)
        (Expr.from_var_decl ret_var_decl)
    in

    ( List.map preconds ~f:(fun precond -> Expr.alpha_renaming precond ret_var_renam_map),
      List.map postconds ~f:(fun postcond ->
          Expr.alpha_renaming postcond ret_var_renam_map) )
  in

  (* Funcs can't carry a `requires` (their contracts must be total), so fold the
     precondition into the antecedent of each postcondition instead. For a body-less
     func this is not just equivalent but identical to what used to be assumed: see
     the `FuncDef { func_body = None }` case in [Checker.check_callable], which turns
     a separate precond/postcond pair into exactly `pre(args) ==> post(args, f(args))`. *)
  let precond_conj = Expr.mk_and preconds in
  let postconds =
    List.map postconds ~f:(fun postcond ->
        Stmt.mk_spec (Expr.mk_impl precond_conj postcond))
  in

  let call_decl =
    Callable.mk_call_decl ~kind:Func ~name:skolem_fn_ident ~loc ~formals:formal_var_decls
      ~returns:[ ret_var_decl ] ~postcond:postconds ()
  in

  let* skolem_fn_qual_ident =
    let+ module_qual_ident = Rewriter.current_module_name in

    QualIdent.append module_qual_ident skolem_fn_ident
  in

  let callable = Callable.{ call_decl; call_def = FuncDef { func_body = None } } in

  let symbol = Module.CallDef callable in

  let ret_expr_args_list =
    List.map univ_quants_list ~f:(fun (_, vd) -> Expr.from_var_decl vd)
    @ List.map optn_args ~f:(fun (_, expr) -> expr)
  in

  let ret_expr =
    Expr.mk_app ~typ:var_decl.var_type (Expr.Var skolem_fn_qual_ident) ret_expr_args_list
  in

  let* () =
    Rewriter.Logs.debug (fun printers m ->
        m
          "WitnessComputation.generate_skolem_function: universal_quants: %a \n\
          \ var_decl: %a \n\
          \ postconds: %a \n\
          \ optn_args: %a \n\
          \ output_expr: %a\n\
          \  "
          printers.pr_type_var_decl_list
          (List.map ~f:snd universal_quants.univ_vars)
          printers.pr_type_var_decl var_decl
          (printers.pr_stmt_spec_list "skolemPostConds")
          postconds
          (Util.Print.pr_list_comma (fun ppf (vd, e) ->
               Stdlib.Format.fprintf ppf "%a -> %a" printers.pr_type_var_decl vd
                 printers.pr_expr e))
          optn_args printers.pr_expr ret_expr)
  in

  Rewriter.return (symbol, ret_expr)

(* The contract returns an already computed argument on every path. Any other shape is
   kept as a skolem function. *)
let inline_identity_witness (skolem_fn : skolem_function_def) =
  match (skolem_fn.preconds, skolem_fn.postconds) with
  | ( [],
      [
        App
          ( Impl,
            [
              App (Bool true, [], _);
              App (Eq, [ App (Var result, [], _); App (Var formal, [], _) ], _);
            ],
            _ );
      ] )
    when QualIdent.equal result (QualIdent.from_ident skolem_fn.var_decl.var_name) ->
      List.find_map skolem_fn.optn_args ~f:(fun (decl, actual) ->
          Option.some_if
            (QualIdent.equal formal (QualIdent.from_ident decl.var_name)
            && Type.equal
                 (Type.set_ghost false skolem_fn.var_decl.var_type)
                 (Type.set_ghost false (Expr.to_type actual)))
            actual)
  | _ -> None

(** The witnesses of [skolem_fns], and the functions introduced for those that no single
    candidate determines. *)
let generate_skolem_functions ?(resource_views = Set.empty (module Ident))
    (skolem_fns : skolem_function_def list) =
  let open Rewriter.Syntax in
  (* Sibling contracts and arguments can already contain applications at the original
     arity, including in triggers. *)
  let dependencies =
    List.fold skolem_fns
      ~init:(Set.empty (module QualIdent))
      ~f:(fun acc fn ->
        List.fold
          (fn.preconds @ fn.postconds @ List.map fn.optn_args ~f:snd)
          ~init:acc
          ~f:(fun acc expr -> Expr.symbols ~acc expr))
  in
  let* module_name = Rewriter.current_module_name in
  let* symbols__ret_exprs =
    Rewriter.List.map skolem_fns ~f:(fun skolem_fn ->
        let name = skolem_fn.skolem_fn_id in
        let referenced =
          Set.mem dependencies (QualIdent.from_ident name)
          || Set.mem dependencies (QualIdent.append module_name name)
        in
        let inline = if referenced then None else inline_identity_witness skolem_fn in
        match inline with
        | Some candidate -> return (None, candidate)
        | None ->
            let optn_args =
              if referenced || Set.is_empty resource_views then skolem_fn.optn_args
              else
                let used =
                  List.fold
                    (skolem_fn.preconds @ skolem_fn.postconds)
                    ~init:(Set.empty (module QualIdent))
                    ~f:(fun acc expr -> Expr.symbols ~acc expr)
                in
                List.filter skolem_fn.optn_args ~f:(fun (vd, _) ->
                    (not (Set.mem resource_views vd.var_name))
                    || Set.mem used (QualIdent.from_ident vd.var_name))
            in
            let+ symbol, result =
              generate_skolem_function skolem_fn.universal_quants skolem_fn.var_decl
                ~preconds:skolem_fn.preconds ~postconds:skolem_fn.postconds ~optn_args
                ~skolem_id:name ~loc:skolem_fn.loc
            in
            (Some symbol, result))
  in

  let symbols, ret_exprs = List.unzip symbols__ret_exprs in
  let introduced =
    List.filter_map (List.zip_exn symbols skolem_fns) ~f:(fun (symbol, skolem_fn) ->
        Option.map symbol ~f:(fun _ ->
            QualIdent.append module_name skolem_fn.skolem_fn_id))
  in
  match List.filter_opt symbols with
  | [] -> return (ret_exprs, introduced)
  | symbols ->
      let+ _ =
        Rewriter.introduce_typecheck_symbols ~loc:(List.hd_exn skolem_fns).loc
          ~f:Typing.check_symbol symbols
      in
      (ret_exprs, introduced)

(** Choose a matching element without assuming the set contains one. *)
let singleton_choice (exists : var_decl list) concrete_set pattern =
  let open Rewriter.Syntax in
  let loc = Expr.to_loc pattern in
  let variable name typ =
    {
      Type.var_name = Ident.fresh loc name;
      var_loc = loc;
      var_type = typ;
      var_const = true;
      var_ghost = true;
      var_implicit = false;
    }
  in
  let* element_type = !Rewriter.expand_type_expr_ref (Expr.to_type pattern) in
  let result = variable "$set_element" element_type in
  let set_arg = variable "$set" (Type.set_typed element_type) in
  let existential id = List.exists exists ~f:(fun vd -> Ident.equal vd.var_name id) in
  let rec constraints selected pattern (arguments, occurrences, facts) =
    if not (Set.exists (Expr.local_vars pattern) ~f:existential) then
      let arg = variable "$known" (Expr.to_type pattern) in
      Some
        ( (arg, pattern) :: arguments,
          occurrences,
          Expr.mk_eq selected (Expr.from_var_decl arg) :: facts )
    else
      match pattern with
      | App (Var id, [], _) when existential (QualIdent.unqualify id) ->
          let id = QualIdent.unqualify id in
          begin match Map.find occurrences id with
          | None -> Some (arguments, Map.set occurrences ~key:id ~data:selected, facts)
          | Some previous ->
              Some (arguments, occurrences, Expr.mk_eq selected previous :: facts)
          end
      | App (Tuple, parts, _) ->
          List.foldi parts
            ~init:(Some (arguments, occurrences, facts))
            ~f:(fun index state part ->
              Option.bind state ~f:(fun state ->
                  constraints (Expr.mk_tuple_lookup selected index) part state))
      | _ -> None
  in
  match
    constraints (Expr.from_var_decl result) pattern ([], Map.empty (module Ident), [])
  with
  | None -> Rewriter.return None
  | Some (arguments, _, facts) ->
      let condition =
        Expr.mk_and
          (Expr.mk_eq
             (Expr.mk_maplookup (Expr.from_var_decl set_arg) (Expr.from_var_decl result))
             (Expr.mk_bool true)
          :: facts)
      in
      let existence = Expr.mk_binder ~loc Exists [ result ] condition in
      let+ choices, _ =
        generate_skolem_functions
          [
            {
              universal_quants = { univ_vars = []; triggers = [] };
              var_decl = result;
              preconds = [ existence ];
              postconds = [ condition ];
              optn_args = (set_arg, concrete_set) :: List.rev arguments;
              skolem_fn_id = Ident.fresh_member loc HeapNames.set_choice_name;
              loc;
            };
          ]
      in
      List.hd choices

(** Normalized guard literals, with contradictory paths removed syntactically. *)
let normalize_conditions conditions =
  let rec flatten positive expr =
    match (positive, expr) with
    | _, App (Not, [ expr ], _) -> flatten (not positive) expr
    | true, App (And, args, _) | false, App (Or, args, _) ->
        List.concat_map args ~f:(flatten positive)
    | _, App (Bool value, [], _) ->
        if Bool.equal positive value then [] else [ (true, Expr.mk_bool false) ]
    | _ -> [ (positive, expr) ]
  in
  let literals = List.concat_map conditions ~f:(flatten true) in
  let same (positive, expr) (other_positive, other) =
    Bool.equal positive other_positive && Expr.alpha_equal expr other
  in
  let literals =
    List.fold literals ~init:[] ~f:(fun distinct literal ->
        if List.exists distinct ~f:(same literal) then distinct else literal :: distinct)
    |> List.rev
  in
  let known expr =
    Option.map
      (List.find literals ~f:(fun (_, other) -> Expr.alpha_equal expr other))
      ~f:fst
  in
  let rec truth expr =
    let computed =
      match expr with
      | App (Bool value, [], _) -> Some value
      | App (Not, [ expr ], _) -> Option.map (truth expr) ~f:not
      | App (And, args, _) -> combine false args
      | App (Or, args, _) -> combine true args
      | _ -> None
    in
    Option.first_some computed (known expr)
  and combine decisive args =
    let values = List.map args ~f:truth in
    if List.exists values ~f:(Option.value_map ~default:false ~f:(Bool.equal decisive))
    then Some decisive
    else if List.for_all values ~f:Option.is_some then Some (not decisive)
    else None
  in
  let inconsistent =
    List.exists literals ~f:(fun (positive, expr) ->
        List.exists literals ~f:(fun (other_positive, other) ->
            (not (Bool.equal positive other_positive)) && Expr.alpha_equal expr other)
        || Option.value_map (truth expr) ~default:false ~f:(fun value ->
            not (Bool.equal positive value)))
  in
  if inconsistent then None
  else
    Some
      (List.map literals ~f:(fun (positive, expr) ->
           if positive then expr else Expr.mk_not ~loc:(Expr.to_loc expr) expr))

let conditions_imply context conditions =
  match normalize_conditions context with
  | None -> true
  | Some context ->
      List.for_all conditions ~f:(fun condition ->
          match normalize_conditions [ condition ] with
          | None -> false
          | Some literals ->
              List.for_all literals ~f:(fun literal ->
                  List.exists context ~f:(Expr.alpha_equal literal)))

(** Rewrites the tests of a condition for the second of a data type's two constructors to
    negated tests for the first, so that either test decides the other. *)
let current_test_normalizer : (expr -> expr) Rewriter.t =
  let open Rewriter.Syntax in
  let+ tbl = Rewriter.get_table in
  let find name = SymbolTbl.resolve_and_find ~read_only:true name tbl in
  let other_constructor constr =
    match find constr with
    | Some (_, _, Module.ConstrDef { constr_return_type = App (Var typ, _, _); _ }, _) ->
        let sibling = QualIdent.append (QualIdent.pop constr) in
        begin match find (sibling (QualIdent.unqualify typ)) with
        | Some
            ( _,
              _,
              Module.TypeDef
                { type_def_expr = Some (App (Data (_, [ first; second ]), _, _)); _ },
              _ )
          when Ident.equal second.variant_name (QualIdent.unqualify constr) ->
            Some (sibling first.variant_name)
        | _ -> None
        end
    | _ -> None
  in
  let rec normalize expr =
    match expr with
    | App (DataTest constr, [ arg ], attr) ->
        Option.value_map (other_constructor constr) ~default:expr ~f:(fun other ->
            Expr.mk_not ~loc:(Expr.to_loc expr) (App (DataTest other, [ arg ], attr)))
    | App (((Not | And | Or | Impl) as c), args, attr) ->
        App (c, List.map args ~f:normalize, attr)
    | _ -> expr
  in
  normalize

let resolve_dependencies (vars : var_decl list) (outer_conds : conditions)
    (candidates : (conditions * expr) list ident_map) =
  let existential_vars =
    Set.of_list (module Ident) (List.map vars ~f:(fun v -> v.Type.var_name))
  in
  let dependencies (conds, witness) =
    List.fold conds ~init:(Expr.local_vars witness) ~f:(fun vars cond ->
        Set.union vars (Expr.local_vars cond))
    |> Set.inter existential_vars
  in
  let same_choice (conditions, value) (other_conditions, other_value) =
    Expr.alpha_equal value other_value
    && List.length conditions = List.length other_conditions
    && conditions_imply conditions other_conditions
  in
  let deduplicate choices =
    List.fold choices ~init:[] ~f:(fun distinct choice ->
        if List.exists distinct ~f:(same_choice choice) then distinct
        else choice :: distinct)
    |> List.rev
  in
  (* Expand each branch independently so opposite dependency orders cannot form a
     cycle through the global skolem substitution. *)
  let rec resolve visiting context var =
    if Set.mem visiting var then []
    else
      match Map.find candidates var with
      | None ->
          let vd = List.find_exn vars ~f:(fun vd -> Ident.equal vd.var_name var) in
          [ ([], Expr.from_var_decl vd) ]
      | Some choices ->
          let visiting = Set.add visiting var in
          let covered, conditional =
            List.partition_tf choices ~f:(fun (conds, _) ->
                conditions_imply context conds)
          in
          let expanded =
            List.concat_map covered ~f:(expand visiting context) |> deduplicate
          in
          let total =
            List.filter expanded ~f:(fun (conds, _) -> conditions_imply context conds)
          in
          if not (List.is_empty total) then total
          else
            deduplicate
              (expanded @ List.concat_map conditional ~f:(expand visiting context))
  and expand visiting context (conds, witness) =
    match normalize_conditions (outer_conds @ conds) with
    | None -> []
    | Some conds ->
        let vars = Set.to_list (dependencies (conds, witness)) in
        let rec substitute conds witness = function
          | [] -> [ (conds, witness) ]
          | var :: rest ->
              begin match normalize_conditions (context @ conds) with
              | None -> []
              | Some active ->
                  begin match resolve visiting active var with
                  | [] -> []
                  | choices ->
                      (* A piecewise dependency avoids enumerating products of
                         independent branch choices. Its guard retains coverage. *)
                      let value =
                        let default = snd (List.last_exn choices) in
                        List.fold_right choices ~init:default
                          ~f:(fun (guard, value) rest ->
                            witness_ite (Expr.mk_and guard) value rest)
                      in
                      let required =
                        if
                          List.exists choices ~f:(fun (guard, _) ->
                              conditions_imply active guard)
                        then []
                        else
                          [
                            Expr.mk_or
                              (List.map choices ~f:(fun (guard, _) -> Expr.mk_and guard));
                          ]
                      in
                      let substitution =
                        Map.singleton (module QualIdent) (QualIdent.from_ident var) value
                      in
                      let conds =
                        List.map (conds @ required) ~f:(fun condition ->
                            Expr.alpha_renaming condition substitution)
                      in
                      let witness = Expr.alpha_renaming witness substitution in
                      begin match normalize_conditions conds with
                      | None -> []
                      | Some conds -> substitute conds witness rest
                      end
                  end
              end
        in
        substitute conds witness vars
  in
  Map.filter_mapi candidates ~f:(fun ~key ~data:_ ->
      match resolve (Set.empty (module Ident)) outer_conds key with
      | [] -> None
      | choices -> Some choices)

(* The result of eliminating existentials: the expression, the [assume]s that bind their
   witnesses, and, for each existential without a witness, a note for the error that is
   reported if the enclosing statement fails. *)

(** A variable for the entries of an existential map [map_var], if it is one. *)
let entry_var (map_var : var_decl) : var_decl option =
  match map_var.var_type with
  | App (Map, [ _; value_type ], _) ->
      Some
        {
          map_var with
          var_name = Ident.fresh map_var.var_loc map_var.var_name.ident_name;
          var_type = value_type;
        }
  | _ -> None

(** [e] with each [map_var[key]] replaced by [entry], and whether there was one. *)
let read_entries ~(map_var : var_decl) ~(key : Ident.t) ~(entry : var_decl) (e : expr) :
    expr * bool =
  let rec replace e =
    match e with
    | Expr.App (MapLookUp, [ App (Var m, [], _); App (Var k, [], _) ], _)
      when QualIdent.(equal m (from_ident map_var.var_name) && equal k (from_ident key))
      ->
        (Expr.from_var_decl entry, true)
    | App (c, args, attr) ->
        let args, replaced = List.unzip (List.map args ~f:replace) in
        (App (c, args, attr), List.exists replaced ~f:Fn.id)
    | Binder _ -> (e, false)
  in
  replace e

(** [e] with the existential map [map_var] moved into the one quantifier [forall k] that
    reads it, if it reads it only as [map_var[k]]: [exists m :: A && forall k :: P(m[k])]
    is [A && forall k :: exists v :: P(v)], whose witnesses are those of the entries. *)
let push_map_existential (map_var : var_decl) (e : expr) : expr option =
  let occurs e = Set.mem (Expr.local_vars e) map_var.var_name in
  match entry_var map_var with
  | Some entry ->
      let rec under_guards key body =
        match body with
        | Expr.App (Impl, [ c; b ], attr) when not (occurs c) ->
            Expr.App (Impl, [ c; under_guards key b ], attr)
        (* Another map's entries, moved here before: this one's join them. *)
        | Expr.Binder (Exists, entries, trgs, b, attr)
          when not (List.exists (List.concat trgs) ~f:occurs) ->
            let b, _ = read_entries ~map_var ~key ~entry b in
            Expr.Binder (Exists, entries @ [ entry ], trgs, b, attr)
        | _ ->
            let body, _ = read_entries ~map_var ~key ~entry body in
            Expr.mk_binder ~loc:(Expr.to_loc body) Exists [ entry ] body
      in
      (* Moves the existential into the first quantifier that mentions it. *)
      let rec push moved e =
        match e with
        | _ when moved || not (occurs e) -> (moved, e)
        | Expr.Binder (Forall, [ key ], trgs, body, attr)
          when not (List.exists (List.concat trgs) ~f:occurs) ->
            (true, Binder (Forall, [ key ], trgs, under_guards key.var_name body, attr))
        | App (((And | Impl | Ite) as c), args, attr) ->
            let moved, args = List.fold_map args ~init:moved ~f:push in
            (moved, App (c, args, attr))
        | _ -> (moved, e)
      in
      let moved, e = push false e in
      Option.some_if (moved && not (occurs e)) e
  | None -> None

(** [expr] with its existentials eliminated by witnesses, the witnesses' definitions,
    notes on existentials whose witnesses are unknown or fall back to [fallbacks], and the
    functions introduced for witnesses that no single candidate determines. *)
let rec find_witnesses_elim_exists ?(fallbacks = []) (expr : expr) :
    (expr * expr list * Error.t list * QualIdent.t list) Rewriter.t =
  elim_a ~fallbacks { univ_vars = []; triggers = [] } [] expr

(** [fallbacks] are witnesses of existentials outside any universal quantifier, used where
    none is computed. *)
and elim_a ?(fallbacks = []) (universal_quants : universal_quants) (conds : conditions)
    (expr : expr) : (expr * expr list * Error.t list * QualIdent.t list) Rewriter.t =
  let open Rewriter.Syntax in
  if%bind ProgUtils.is_expr_pure expr then Rewriter.return (expr, [], [], [])
  else
    match expr with
    | App (Ite, [ c; e1; e2 ], expr_attr) ->
        let* e1, wtns_specs1, notes1, chosen1 =
          elim_a ~fallbacks universal_quants (c :: conds) e1
        in

        let not_c = Expr.mk_not ~loc:(Expr.to_loc c) c in
        let* e2, wtns_specs2, notes2, chosen2 =
          elim_a ~fallbacks universal_quants (not_c :: conds) e2
        in

        Rewriter.return
          ( Expr.App (Ite, [ c; e1; e2 ], expr_attr),
            wtns_specs1 @ wtns_specs2,
            notes1 @ notes2,
            chosen1 @ chosen2 )
    | App (Impl, [ c; e2 ], expr_attr) ->
        let+ e2, wtns_specs, notes, chosen =
          elim_a ~fallbacks universal_quants (c :: conds) e2
        in
        (Expr.App (Impl, [ c; e2 ], expr_attr), wtns_specs, notes, chosen)
    | App (And, e_list, expr_attr) ->
        let* e_wtns_specs_list =
          Rewriter.List.map e_list ~f:(fun e ->
              elim_a ~fallbacks universal_quants conds e)
        in

        let e_list = List.map e_wtns_specs_list ~f:(fun (e, _, _, _) -> e) in
        let concat f = List.concat_map e_wtns_specs_list ~f in
        Rewriter.return
          ( Expr.mk_and ~loc:expr_attr.expr_loc e_list,
            concat (fun (_, wtns_specs, _, _) -> wtns_specs),
            concat (fun (_, _, notes, _) -> notes),
            concat (fun (_, _, _, chosen) -> chosen) )
    | Binder (Forall, var_decls, trgs, e, expr_attr) ->
        let universal_quants =
          let new_quants =
            List.map var_decls ~f:(fun var_decl -> (var_decl.var_name, var_decl))
          in
          {
            univ_vars = universal_quants.univ_vars @ new_quants;
            triggers =
              (match universal_quants.triggers with
              | [] -> trgs
              | _ ->
                  List.concat_map universal_quants.triggers ~f:(fun trigs ->
                      List.map trgs ~f:(fun trg -> trigs @ trg)));
          }
        in

        let+ e, wtns_specs, notes, chosen = elim_a universal_quants conds e in
        (Expr.Binder (Forall, var_decls, trgs, e, expr_attr), wtns_specs, notes, chosen)
    | _ -> elim_a1 ~fallbacks universal_quants conds expr

and elim_a1 ?(fallbacks = []) (univ_vars : universal_quants) (univ_conds : conditions)
    (expr : expr) : (expr * expr list * Error.t list * QualIdent.t list) Rewriter.t =
  let open Rewriter.Syntax in
  (* Flattens multiple existentials *)
  let normalize_expr expr =
    let rec helper_fn expr =
      match expr with
      | Expr.Binder (Exists, vds, bdrs, e, expr_attr) ->
          let vd1, bdrs1, e1 = helper_fn e in
          (vds @ vd1, bdrs @ bdrs1, e1)
      | Expr.App (And, exprs, expr_attr) ->
          let vds_bdrs_exprs = List.map exprs ~f:(fun e -> helper_fn e) in
          let vds, bdrs, exprs = List.unzip3 vds_bdrs_exprs in
          (List.concat vds, List.concat bdrs, Expr.mk_and ~loc:expr_attr.expr_loc exprs)
      | Expr.App (Impl, [ c; e2 ], expr_attr) ->
          let vds, bdrs, e2 = helper_fn e2 in
          (vds, bdrs, Expr.mk_impl ~loc:expr_attr.expr_loc c e2)
      | Expr.App (Ite, [ c; e1; e2 ], expr_attr) ->
          let vds1, bdrs1, e1 = helper_fn e1 in
          let vds2, bdrs2, e2 = helper_fn e2 in
          (vds1 @ vds2, bdrs1 @ bdrs2, Expr.mk_ite ~loc:expr_attr.expr_loc c e1 e2)
      | _ -> ([], [], expr)
    in

    match expr with
    | Expr.Binder (Exists, _, _, _, expr_attr) ->
        let vds, bdrs, e = helper_fn expr in
        Expr.Binder (Exists, vds, bdrs, e, expr_attr)
    | _ -> expr
  in

  let* () =
    Rewriter.Logs.debug (fun printers m ->
        m "WitnessComputation.elim_a1: Pre expr = %a" printers.pr_expr expr)
  in

  let expr = normalize_expr expr in
  (* Existential maps without fallbacks move into the quantifiers that read them. *)
  let expr =
    match expr with
    | Binder (Exists, var_decls, trgs, e, attr) ->
        let var_decls, e =
          List.fold var_decls ~init:([], e) ~f:(fun (kept, e) vd ->
              let has_fallback =
                List.exists fallbacks ~f:(fun f -> Ident.(f.existential = vd.var_name))
              in
              match if has_fallback then None else push_map_existential vd e with
              | Some e -> (kept, e)
              | None -> (vd :: kept, e))
        in
        if List.is_empty var_decls then e
        else Binder (Exists, List.rev var_decls, trgs, e, attr)
    | _ -> expr
  in

  match expr with
  | Binder (Forall, _, _, _, _) | App ((And | Impl | Ite), _, _) ->
      (* All existentials moved into quantifiers *)
      elim_a ~fallbacks univ_vars univ_conds expr
  | Binder (Exists, var_decls, trgs, e, expr_attr) ->
      let* () =
        Rewriter.Logs.debug (fun printers m ->
            m "WitnessComputation.elim_a1: expr = %a" printers.pr_expr expr)
      in

      let loc = expr_attr.expr_loc in
      let var_decls_skolem_idents =
        List.map var_decls ~f:(fun vd -> (vd, ident_to_skolem_fn_ident ~loc vd.var_name))
      in

      let compute_raw ?(resource_fallback = false) (vars : var_decl list) =
        let init_map =
          List.fold vars
            ~init:(Map.empty (module Ident))
            ~f:(fun map var_decl -> Map.add_exn map ~key:var_decl.var_name ~data:[])
        in

        elim_a0 ~resource_fallback univ_vars vars (univ_conds, []) e init_map
      in

      (* Sanitizing witnesses:
       * a. getting rid of expr option; and
       * b. filtering empty lists [] from map *)
      let sanitize (raw : (conditions * expr option) list ident_map) :
          (conditions * expr) list ident_map =
        let witnesses : (conditions * expr) list ident_map =
          Map.map raw ~f:(fun cnd_expr_optn_list ->
              List.filter_map cnd_expr_optn_list ~f:(fun (cnd, expr_optn) ->
                  match expr_optn with None -> None | Some e -> Some (cnd, e)))
        in

        let witnesses : (conditions * expr) list ident_map =
          Map.filter witnesses ~f:(fun cnd_expr_list ->
              not @@ List.is_empty cnd_expr_list)
        in

        witnesses
      in

      let* (raw_witnesses : (conditions * expr option) list ident_map) =
        compute_raw var_decls
      in

      let witnesses =
        resolve_dependencies var_decls univ_conds (sanitize raw_witnesses)
      in

      (* Set-member choices and available permissions are guesses, unlike exact
         values. Use them only where primary candidates leave a witness undetermined. *)
      let* witnesses =
        let unsolved =
          List.filter var_decls ~f:(fun var_decl ->
              match Map.find witnesses var_decl.var_name with
              | None -> true
              | Some choices ->
                  List.for_all choices ~f:(fun (conds, _) -> not (List.is_empty conds)))
        in
        if List.is_empty unsolved then Rewriter.return witnesses
        else
          let+ raw_fallback = compute_raw ~resource_fallback:true unsolved in
          Map.fold (sanitize raw_fallback) ~init:witnesses ~f:(fun ~key ~data acc ->
              Map.update acc key ~f:(function
                | None -> data
                | Some choices ->
                    (* Keep the fallback only where no primary witness applies. *)
                    let uncovered =
                      List.map choices ~f:(fun (conds, _) ->
                          Expr.mk_not ~loc (Expr.mk_and ~loc conds))
                    in
                    choices
                    @ List.map data ~f:(fun (conds, witness) ->
                        (uncovered @ conds, witness))))
      in

      (* An existential that the unfold of the same predicate instance bound keeps that
         value where no computed witness applies. *)
      let fallen_back =
        if not (List.is_empty univ_vars.univ_vars) then []
        else
          List.filter_map var_decls ~f:(fun var_decl ->
              let unsolved =
                match Map.find witnesses var_decl.var_name with
                | None -> true
                | Some choices ->
                    List.for_all choices ~f:(fun (conds, _) -> not (List.is_empty conds))
              in
              Option.bind
                (List.find fallbacks ~f:(fun f ->
                     Ident.(f.existential = var_decl.var_name)))
                ~f:(fun fallback -> Option.some_if unsolved (var_decl, fallback)))
      in
      let witnesses =
        List.fold fallen_back ~init:witnesses
          ~f:(fun witnesses (var_decl, { value; _ }) ->
            Map.update witnesses var_decl.var_name ~f:(function
              | None -> [ ([], value) ]
              | Some choices ->
                  let uncovered =
                    List.map choices ~f:(fun (conds, _) ->
                        Expr.mk_not ~loc (Expr.mk_and ~loc conds))
                  in
                  choices @ [ (uncovered, value) ]))
      in
      let fallback_notes =
        List.map fallen_back ~f:(fun (var_decl, { origin; _ }) ->
            ( Error.RelatedLoc,
              var_decl.var_loc,
              Printf.sprintf "No witness could be computed for %s, so %s was used"
                (source_name var_decl.var_name)
                origin ))
      in

      let witnesses = resolve_dependencies var_decls univ_conds witnesses in
      let selected = Set.of_list (module Ident) (Map.keys witnesses) in
      let* () =
        if
          Map.exists witnesses ~f:(fun choices ->
              List.exists choices ~f:(fun (conds, witness) ->
                  List.exists (witness :: conds) ~f:(fun expr ->
                      not (Set.is_empty (Set.inter selected (Expr.local_vars expr))))))
        then
          Error.internal_error loc "Witness resolution left dependent selected witnesses"
        else Rewriter.return ()
      in

      let views, closure_conds =
        List.fold_map univ_conds
          ~init:(Map.empty (module Ident))
          ~f:abstract_resource_views
      in
      let views, witnesses =
        Map.fold witnesses
          ~init:(views, Map.empty (module Ident))
          ~f:(fun ~key ~data:choices (views, witnesses) ->
            let views, choices =
              List.fold_map choices ~init:views ~f:(fun views (conds, value) ->
                  let views, conds =
                    List.fold_map conds ~init:views ~f:abstract_resource_views
                  in
                  let views, value = abstract_resource_views views value in
                  (views, (conds, value)))
            in
            (views, Map.set witnesses ~key ~data:choices))
      in
      let existential_vars =
        Set.of_list (module Ident) (List.map var_decls ~f:(fun vd -> vd.var_name))
      in
      let bound_vars =
        Set.union existential_vars
          (Set.of_list (module Ident) (List.map univ_vars.univ_vars ~f:fst))
      in
      let outer_locals =
        List.fold closure_conds
          ~init:(Set.empty (module Ident))
          ~f:(fun vars cond -> Set.union vars (Expr.local_vars cond))
      in
      let witness_locals =
        Map.map witnesses ~f:(fun choices ->
            List.fold choices ~init:outer_locals ~f:(fun vars (conds, witness) ->
                List.fold (witness :: conds) ~init:vars ~f:(fun vars expr ->
                    Set.union vars (Expr.local_vars expr))))
      in
      (* A substituted witness brings its arguments into another witness's guard. *)
      let rec close_environments environments =
        let expanded =
          Map.map environments ~f:(fun vars ->
              Set.fold vars ~init:vars ~f:(fun vars ident ->
                  match Map.find environments ident with
                  | None -> vars
                  | Some dependencies -> Set.union vars dependencies))
        in
        if Map.equal Set.equal environments expanded then environments
        else close_environments expanded
      in
      let environments =
        Map.map (close_environments witness_locals) ~f:(fun vars ->
            Set.diff vars bound_vars)
      in
      let all_env_vars =
        Map.fold environments
          ~init:(Set.empty (module Ident))
          ~f:(fun ~key:_ ~data vars -> Set.union vars data)
      in
      let* env_decls =
        Rewriter.List.map (Set.to_list all_env_vars) ~f:(fun ident ->
            let+ var_decl = captured_var views ident in
            (ident, var_decl))
      in
      let env_decls = Map.of_alist_exn (module Ident) env_decls in
      let witness_environments =
        Map.map environments ~f:(fun vars ->
            List.map (Set.to_list vars) ~f:(fun ident ->
                let vd = Map.find_exn env_decls ident in
                (vd, Expr.from_var_decl vd)))
      in
      let environment ident =
        Map.find witness_environments ident |> Option.value ~default:[]
      in

      let witness_args_conds_exprs_map =
        Map.mapi witnesses ~f:(fun ~key:iden ~data:witness_list ->
            let witness_arg_exprs =
              List.map witness_list ~f:(fun (conds, witness) ->
                  let optn_arg =
                    {
                      Type.var_name = Ident.fresh loc ("witness_" ^ Ident.to_string iden);
                      var_loc = loc;
                      var_type = Expr.to_type witness |> Type.set_ghost false;
                      var_const = true;
                      var_ghost = false;
                      var_implicit = false;
                    }
                  in

                  (optn_arg, conds, witness))
            in

            witness_arg_exprs)
      in

      let skolem_vars_alpha_renaming_map =
        List.fold var_decls_skolem_idents
          ~init:(Map.empty (module QualIdent))
          ~f:(fun map (vd, skolem_id) ->
            let skolemized_expr =
              let univ_args =
                List.map univ_vars.univ_vars ~f:(fun (_, vd) -> Expr.from_var_decl vd)
              in
              let optn_args =
                begin match Map.find witness_args_conds_exprs_map vd.var_name with
                | None -> []
                | Some arg_conds_expr_list ->
                    List.map arg_conds_expr_list ~f:(fun (arg, cond, expr) -> expr)
                    @ List.map (environment vd.var_name) ~f:snd
                end
              in
              Expr.mk_app ~loc ~typ:vd.var_type
                (Expr.Var (QualIdent.from_ident skolem_id))
                (univ_args @ optn_args)
            in

            match
              Map.add ~key:(QualIdent.from_ident vd.var_name) ~data:skolemized_expr map
            with
            | `Ok map -> map
            | `Duplicate ->
                Error.internal_error loc "Duplicate existentially quantified var")
      in

      let skolem_vars_alpha_renaming_map =
        (* Only unselected existential leaves remain in candidate arguments. *)
        Map.map skolem_vars_alpha_renaming_map ~f:(fun expr ->
            Expr.alpha_renaming expr skolem_vars_alpha_renaming_map)
      in

      let* () =
        Rewriter.Logs.debug (fun printers m ->
            m "WitnessComputation.elim_a1: witness_map: %a"
              (Fmt.Dump.list (fun ppf (i, e) ->
                   Stdlib.Format.fprintf ppf "%a -> %a" Ident.pr i
                     (Fmt.Dump.list (fun ppf (c, e) ->
                          Stdlib.Format.fprintf ppf "%a -> %a"
                            (Util.Print.pr_list_comma printers.pr_expr)
                            c printers.pr_expr e))
                     e))
              (Map.to_alist witnesses))
      in

      let e_local_vars = Expr.local_vars e in

      let* skolem_fn_records =
        Rewriter.List.map var_decls_skolem_idents ~f:(fun (var_decl, skolem_ident) ->
            let* preconds, postconds, optn_args, note =
              match Map.find witness_args_conds_exprs_map var_decl.var_name with
              | None | Some [] ->
                  (* Only warn if the variable actually occurs somewhere in the
                   exhaled/asserted expression. If it doesn't occur at all -- e.g.
                   it dropped out entirely once other existentials in the same
                   quantifier were instantiated by an explicit `fold`/`unfold`
                   binding -- then leaving it unconstrained is provably inert:
                   there's nothing left for its value to influence. If it does
                   occur (even only in a pure guard the search doesn't look
                   inside), its value can still affect what gets exhaled or what
                   later code can prove, so the warning stays. *)
                  let note =
                    if Set.mem e_local_vars var_decl.var_name then
                      (* Point at the variable's own binder, `var_decl.var_loc`, rather
                       than the whole existential's `expr` -- which can span many
                       lines and puts the caret nowhere near the actual variable. *)
                      Some
                        ( Error.RelatedLoc,
                          var_decl.var_loc,
                          Printf.sprintf
                            "No witness could be computed for %s, so it was treated as \
                             an arbitrary value"
                            (Ident.name var_decl.var_name) )
                    else None
                  in
                  Rewriter.return ([], [], [], note)
              | Some witness_arg_exprs ->
                  let postconds =
                    List.map witness_arg_exprs ~f:(fun (optn_arg, conds, e) ->
                        Expr.mk_impl (Expr.mk_and conds)
                          (Expr.mk_eq (Expr.from_var_decl var_decl)
                             (Expr.from_var_decl optn_arg)))
                  in

                  let preconds =
                    List.concat
                    @@ List.mapi witness_arg_exprs
                         ~f:(fun index_outer (optn_arg1, conds1, e1) ->
                           List.rev
                             (List.foldi witness_arg_exprs ~init:[]
                                ~f:(fun index_inner accum (optn_arg2, conds2, e2) ->
                                  if index_outer >= index_inner then accum
                                  else
                                    Expr.mk_impl
                                      (Expr.mk_and (conds1 @ conds2))
                                      (Expr.mk_eq
                                         (Expr.from_var_decl optn_arg1)
                                         (Expr.from_var_decl optn_arg2))
                                    :: accum)))
                  in

                  let witness_optn_args =
                    List.map witness_arg_exprs ~f:(fun (vd, _, e) -> (vd, e))
                  in

                  let optn_args = witness_optn_args @ environment var_decl.var_name in

                  Rewriter.return (preconds, postconds, optn_args, None)
            in

            let preconds_sanitized, postconds_sanitized =
              let skolem_vars_alpha_renaming_map_local =
                Map.remove skolem_vars_alpha_renaming_map
                  (QualIdent.from_ident var_decl.var_name)
              in

              let preconds_sanitized =
                List.map preconds ~f:(fun expr ->
                    Expr.alpha_renaming expr skolem_vars_alpha_renaming_map_local)
              in

              let postconds_sanitized =
                List.map postconds ~f:(fun expr ->
                    Expr.alpha_renaming expr skolem_vars_alpha_renaming_map_local)
              in

              (preconds_sanitized, postconds_sanitized)
            in

            Rewriter.return
              ( {
                  universal_quants = univ_vars;
                  var_decl;
                  preconds = preconds_sanitized;
                  postconds = postconds_sanitized;
                  optn_args;
                  skolem_fn_id = skolem_ident;
                  loc = var_decl.var_loc;
                },
                note ))
      in
      let skolem_fn_records, notes = List.unzip skolem_fn_records in
      let notes = List.filter_opt notes @ fallback_notes in

      let* skolemized_exprs, chosen =
        let resource_views = Set.of_list (module Ident) (Map.keys views) in
        generate_skolem_functions ~resource_views skolem_fn_records
      in
      let skolemized_exprs =
        List.map skolemized_exprs ~f:(restore_resource_views views)
      in

      let* temp_skolem_var_decls__wtns_specs_list : (var_decl * expr) list =
        Rewriter.List.map (List.zip_exn var_decls skolemized_exprs)
          ~f:(fun (var_decl, skolem_expr) ->
            let skolem_wtns_var_tp =
              if List.is_empty univ_vars.univ_vars then var_decl.var_type
              else
                Type.mk_map loc
                  (Type.mk_prod loc
                     (List.map univ_vars.univ_vars ~f:(fun (_, vd) -> vd.var_type)))
                  (* ~~~> *)
                  var_decl.var_type
            in

            let temp_skolem_var_decl =
              {
                var_decl with
                var_name =
                  Ident.fresh loc @@ "$skolem_expr_placeholder$$"
                  ^ Ident.to_string var_decl.var_name;
                var_type = skolem_wtns_var_tp;
                var_const = true;
              }
            in

            let skolem_placeholder_var_def =
              Module.VarDef
                {
                  var_decl = temp_skolem_var_decl;
                  var_init = None;
                  var_is_free = MachineFree;
                }
            in

            let+ _ =
              Rewriter.introduce_typecheck_symbol ~loc ~f:Typing.check_symbol
                skolem_placeholder_var_def
            in

            let wtns_constraint_expr =
              match univ_vars.univ_vars with
              | [] ->
                  Expr.mk_eq ~loc (Expr.from_var_decl temp_skolem_var_decl) skolem_expr
              | _ ->
                  Expr.mk_binder ~loc Forall
                    (List.map univ_vars.univ_vars ~f:(fun (_, vd) -> vd)
                    (* TODO: ^^^ Check if SMTLIB requires univ_vars need to be renamed when used in quantifiers. *))
                    (* :: *)
                    (Expr.mk_eq ~loc
                       (* skolem_var[ univ_vars ] *)
                       (Expr.mk_maplookup
                          (Expr.from_var_decl temp_skolem_var_decl)
                          (Expr.mk_tuple
                             (List.map univ_vars.univ_vars ~f:(fun (_, vd) ->
                                  Expr.from_var_decl vd))))
                       (* == *)
                       skolem_expr)
            in

            (temp_skolem_var_decl, wtns_constraint_expr))
      in

      let temp_skolem_var_var_decls, wtns_specs_exprs =
        List.unzip temp_skolem_var_decls__wtns_specs_list
      in

      let renaming_map =
        List.fold2_exn var_decls temp_skolem_var_var_decls
          ~init:(Map.empty (module QualIdent))
          ~f:(fun map var_decl temp_skolem_var_decl ->
            Map.set map
              ~key:(QualIdent.from_ident var_decl.var_name)
              ~data:
                (match univ_vars.univ_vars with
                | [] -> Expr.from_var_decl temp_skolem_var_decl
                | _ ->
                    Expr.mk_maplookup
                      (Expr.from_var_decl temp_skolem_var_decl)
                      (* [ *)
                      (Expr.mk_tuple
                         (List.map univ_vars.univ_vars ~f:(fun (_, vd) ->
                              Expr.from_var_decl vd)))
                    (* ] *)))
      in

      let* () =
        Rewriter.Logs.debug (fun printers m ->
            m "WitnessComputation.elim_a1: renaming_map: %a"
              (Fmt.Dump.list (fun ppf (qi, e) ->
                   Stdlib.Format.fprintf ppf "%a -> %a" QualIdent.pr qi printers.pr_expr e))
              (Map.to_alist renaming_map))
      in

      let renaming_map_sanitized =
        (* Need to sanitize renaming_map if an existentially quantified expression occurs in a computed witness.
          eg: exists a, b :: x.f |-> (a, 1.) && a.f |-> (b, 1.)
          here renaming map would map
          a ~> (x.f)#0
          b ~> (a.f)#0

        This occurence of `a` in `renaming_map[b]` needs alpha-renamed. *)
        Map.map renaming_map ~f:(fun e -> Expr.alpha_renaming e renaming_map)
      in

      let e = Expr.alpha_renaming e renaming_map_sanitized in
      let wtns_specs_exprs =
        List.map wtns_specs_exprs ~f:(fun wtns_expr ->
            Expr.alpha_renaming wtns_expr renaming_map_sanitized)
      in
      let* e, wtns_specs, inner_notes, inner_chosen = elim_a univ_vars univ_conds e in

      Rewriter.return
        (e, wtns_specs_exprs @ wtns_specs, notes @ inner_notes, chosen @ inner_chosen)
  | _ ->
      (* No existentials found *)
      Rewriter.return (expr, [], [], [])

and elim_a0 ?(resource_fallback = false) (univ_vars : universal_quants)
    (exist_vars : var_decl list) ((univ_conds, exist_conds) : conditions * conditions)
    (expr : expr) (witness_map : (conditions * expr option) list ident_map) :
    (conditions * expr option) list ident_map Rewriter.t =
  let open Rewriter.Syntax in
  let elim_a0 = elim_a0 ~resource_fallback in
  match expr with
  | App (And, e_list, _) ->
      let* witness_map =
        Rewriter.List.fold_left e_list ~init:witness_map ~f:(fun map e ->
            elim_a0 univ_vars exist_vars (univ_conds, exist_conds) e map)
      in

      Rewriter.return witness_map
  | App (Impl, [ c; e2 ], _) ->
      let* witness_map =
        elim_a0 univ_vars exist_vars (univ_conds, c :: exist_conds) e2 witness_map
      in

      Rewriter.return witness_map
  | App (Ite, [ c; e1; e2 ], _) ->
      let* witness_map =
        elim_a0 univ_vars exist_vars (univ_conds, c :: exist_conds) e1 witness_map
      in

      let not_c = Expr.mk_not ~loc:(Expr.to_loc c) c in
      let* witness_map =
        elim_a0 univ_vars exist_vars (univ_conds, not_c :: exist_conds) e2 witness_map
      in

      Rewriter.return witness_map
  | App (Eq, [ left; right ], _) ->
      let add_candidates pattern value witness_map =
        let+ candidates =
          core_witness_comp ~resource_fallback exist_vars value pattern true
        in
        Map.fold candidates ~init:witness_map ~f:(fun ~key ~data witnesses ->
            Map.update witnesses key ~f:(fun existing ->
                (exist_conds, Some data) :: Option.value existing ~default:[]))
      in
      let* witness_map = add_candidates left right witness_map in
      add_candidates right left witness_map
  | App (Own, [ loc_expr; field_expr; val_expr ], _) ->
      let field_name =
        match field_expr with
        | App (Var field_name, _, _) -> field_name
        | _ -> Error.type_error (Expr.to_loc field_expr) "Expected field identifier."
      in

      (* Resolve before deriving the heap's name, as at the three Own sites
         above: a witness computed against a manifest field's own heap would
         be computed against an empty one. *)
      let* resource = ResourceDescriptor.field field_name in

      let concrete_expr =
        let view = ResourceDescriptor.view ~loc:(Expr.to_loc expr) resource in
        let lookup = Expr.mk_maplookup view loc_expr in
        Expr.set_type lookup (Type.field_val (Expr.to_type field_expr))
      in

      let relevant_vars =
        List.filter exist_vars ~f:(fun var_decl ->
            Set.exists (Expr.local_vars val_expr) ~f:(Ident.equal var_decl.var_name))
      in

      (* For an RA whose rep type is a bare primitive (e.g. `MaxNat`'s `rep type T
         = Int`), expand_type_expr has no nominal wrapper to preserve, so
         `Expr.to_type val_expr` comes back as just `Int` by this point -- unlike
         an ADT-backed RA (e.g. `Auth`), whose data type keeps the module
         identity. Look the RA up directly from the field declaration itself as a
         fallback for core_witness_comp to use when the expression's type alone
         isn't enough to identify it. *)
      let* witnesses =
        core_witness_comp ~ra_hint:(Some resource.ra) ~resource_fallback relevant_vars
          concrete_expr val_expr false
      in

      let* () =
        Rewriter.Logs.debug (fun printers m ->
            m "WitnessComputation.elim_a0: witnesses: %a"
              (Fmt.Dump.list (fun ppf (i, e) ->
                   Stdlib.Format.fprintf ppf "%a -> %a" Ident.pr i printers.pr_expr e))
              (Map.to_alist witnesses))
      in

      let witness_map =
        List.fold relevant_vars ~init:witness_map ~f:(fun witness_map var_decl ->
            let existing_val =
              match Map.find witness_map var_decl.var_name with None -> [] | Some v -> v
            in

            let new_val =
              (exist_conds, Map.find witnesses var_decl.var_name) :: existing_val
            in

            Map.set witness_map ~key:var_decl.var_name ~data:new_val)
      in

      Rewriter.return witness_map
  | App (Var qual_ident, args, _) -> (
      let* symbol = Rewriter.find qual_ident in

      match Rewriter.Symbol.orig_symbol symbol with
      | CallDef c
        when Poly.(
               c.call_decl.call_decl_kind = Pred || c.call_decl.call_decl_kind = Invariant)
        ->
          let* pred_in_types = ProgUtils.pred_in_types qual_ident in
          let* pred_out_types = ProgUtils.pred_out_types qual_ident in

          let* resource = ResourceDescriptor.predicate qual_ident in
          let pred_heap_expr =
            ResourceDescriptor.view ~loc:(QualIdent.to_loc qual_ident) resource
          in

          let* pred_val_destr =
            ProgUtils.pred_ra_val_destr_qual_ident (Expr.to_loc expr) qual_ident
          in

          let pred_heap_val =
            Expr.mk_app
              ~typ:(Type.mk_prod (Expr.to_loc expr) pred_out_types)
              (DataDestr pred_val_destr)
              [
                Expr.mk_maplookup pred_heap_expr
                  (Expr.mk_tuple (List.take args (List.length pred_in_types)));
              ]
          in

          let* pred_heap_expanded_type =
            !Rewriter.expand_type_expr_ref (Expr.to_type pred_heap_val)
          in

          let* () =
            Rewriter.Logs.debug (fun printers m ->
                m "WitnessComputation.elim_a0: pred_heap_expanded_type: %a"
                  printers.pr_type pred_heap_expanded_type)
          in

          let pred_heap_val_expanded_typ =
            Expr.set_type pred_heap_val pred_heap_expanded_type
          in

          let concrete_exprs =
            List.mapi
              (List.drop args (List.length pred_in_types))
              ~f:(fun i _ ->
                if List.length pred_out_types = 1 then pred_heap_val_expanded_typ
                else Expr.mk_tuple_lookup pred_heap_val_expanded_typ i)
          in

          let out_args_concrete_exprs =
            List.zip_exn (List.drop args (List.length pred_in_types)) concrete_exprs
          in

          let* witness_map =
            Rewriter.List.fold_left out_args_concrete_exprs ~init:witness_map
              ~f:(fun witness_map (out_arg, concrete_expr) ->
                let* witnesses =
                  core_witness_comp ~resource_fallback exist_vars concrete_expr out_arg
                    true
                in

                let witness_map =
                  List.fold exist_vars ~init:witness_map ~f:(fun witness_map var_decl ->
                      let existing_val =
                        Option.value (Map.find witness_map var_decl.var_name) ~default:[]
                      in

                      let new_val =
                        (exist_conds, Map.find witnesses var_decl.var_name)
                        :: existing_val
                      in

                      Map.set witness_map ~key:var_decl.var_name ~data:new_val)
                in

                Rewriter.return witness_map)
          in

          let* () =
            Rewriter.Logs.debug (fun printers m ->
                m "WitnessComputation.elim_a0: witness_map: %a"
                  (Fmt.Dump.list (fun ppf (i, e) ->
                       Stdlib.Format.fprintf ppf "%a -> %a" Ident.pr i
                         (Fmt.Dump.list (fun ppf (c, e) ->
                              Stdlib.Format.fprintf ppf "%a -> %a"
                                (Util.Print.pr_list_comma printers.pr_expr)
                                c
                                (Fmt.Dump.option printers.pr_expr)
                                e))
                         e))
                  (Map.to_alist witness_map))
          in

          Rewriter.return witness_map
      | _ -> Rewriter.return witness_map)
  | _ -> Rewriter.return witness_map

and core_witness_comp ?(ra_hint : qual_ident option = None) ?(resource_fallback = false)
    (exists : var_decl list) (concrete_expr : expr) (given_expr : expr) (exact : bool) :
    expr ident_map Rewriter.t =
  let open Rewriter.Syntax in
  let* () =
    Rewriter.Logs.debug (fun printers m ->
        m
          "WitnessComputation.core_witness_comp: exists: %a, concrete_expr: %a, \
           given_expr: %a, exact: %b"
          (Fmt.Dump.list Ident.pr)
          (List.map exists ~f:(fun v -> v.var_name))
          printers.pr_expr concrete_expr printers.pr_expr given_expr exact)
  in

  let* expanded =
    match given_expr with
    | App (Var f, (_ :: _ as args), _) when not exact -> Rewriter.inline_func_body f args
    | _ -> Rewriter.return None
  in
  match (exact, expanded, given_expr) with
  | false, Some body, _ ->
      core_witness_comp ~ra_hint ~resource_fallback exists concrete_expr body false
  | false, None, Binder (Compr, [ key ], _, body, _) ->
      comprehension_witnesses ~resource_fallback exists concrete_expr key body
  | _ -> (
      match exact with
      | false ->
          let ra_name =
            match Expr.to_type given_expr with
            | App (Var ra_name, [], _) -> QualIdent.pop ra_name
            | App (Data (ra_name, _), [], _) -> QualIdent.pop ra_name
            | tp -> (
                match ra_hint with
                | Some ra_name -> ra_name
                | None ->
                    Error.type_error (Expr.to_loc given_expr)
                      ("Expected an RA type; found: " ^ Type.to_string tp))
          in

          (* Resolve before the destructor names below are derived from it: the type
         this came from can name the RA through a manifest field's module rather
         than the module the RA was generated in, and the backend keys on the name
         it is given, not on what that name resolves to. *)
          let* ra_name = Rewriter.resolve ra_name in

          let* orig_name, ra_def, _ = Rewriter.find ra_name in

          if QualIdent.(orig_name = Predefs.lib_auth_mod_qual_ident) then
            match given_expr with
            | App (DataConstr constr_ident, exprs, _) | App (Var constr_ident, exprs, _)
              ->
                (* #TODO: This exception is added to tackle the case of using AuthRA.auth()/AuthRA.full() functions, which are different from the AuthRA.auth_frag() data constructor. As such, this exception is not added in the explicit calculation which should ideally be fixed. *)
                if
                  Ident.(
                    QualIdent.unqualify constr_ident = Predefs.lib_auth_frag_constr_ident)
                  || Ident.(QualIdent.unqualify constr_ident = Predefs.lib_auth_fun_ident)
                  || Ident.(
                       QualIdent.unqualify constr_ident = Predefs.lib_auth_full_fun_ident)
                then
                  let auth_chunk =
                    Expr.mk_app
                      ~typ:(Expr.to_type (List.hd_exn exprs))
                      (Expr.DataDestr
                         (QualIdent.append ra_name Predefs.lib_auth_frag_destr1_ident))
                      [ concrete_expr ]
                  in
                  core_witness_comp ~resource_fallback exists auth_chunk
                    (List.hd_exn exprs) true (* Error.error_simple "unimplemented" *)
                else if
                  String.equal (Ident.name (QualIdent.unqualify constr_ident)) "frag"
                then
                  begin match exprs with
                  | [ fragment ] ->
                      let project member =
                        Expr.mk_app ~typ:(Expr.to_type fragment)
                          (Expr.DataDestr
                             (QualIdent.append ra_name (Ident.make Loc.dummy member 0)))
                          [ concrete_expr ]
                      in
                      let is_fragment =
                        Expr.mk_app ~typ:Type.bool
                          (Expr.DataTest
                             (QualIdent.append ra_name (Ident.make Loc.dummy "frag" 0)))
                          [ concrete_expr ]
                      in
                      (* The fragment's type can be the representation of [M], not [M]. *)
                      core_witness_comp ~resource_fallback
                        ~ra_hint:
                          (Some (QualIdent.append ra_name (Ident.make Loc.dummy "M" 0)))
                        exists
                        (Expr.mk_ite is_fragment (project "f_proj1") (project "af_proj2"))
                        fragment false
                  | _ -> Rewriter.return (Map.empty (module Ident))
                  end
                else Rewriter.return (Map.empty (module Ident))
            | _ ->
                Error.type_error (Expr.to_loc given_expr) "Expected a data constructor."
          else if QualIdent.(orig_name = Predefs.lib_set_ra_mod_qual_ident) then
            begin match given_expr with
            | App (DataConstr constructor, [ elements ], _)
              when String.equal (Ident.name (QualIdent.unqualify constructor)) "set" ->
                let actual =
                  Expr.mk_app ~typ:(Expr.to_type elements)
                    (Expr.DataDestr
                       (QualIdent.append ra_name (Ident.make Loc.dummy "value" 0)))
                    [ concrete_expr ]
                in
                core_witness_comp ~resource_fallback exists actual elements true
            | _ -> Rewriter.return (Map.empty (module Ident))
            end
          else if Predefs.is_lib_frac_mod orig_name then
            match given_expr with
            | App (DataConstr constr_ident, exprs, _) -> (
                if
                  not
                    Ident.(
                      QualIdent.unqualify constr_ident
                      = Predefs.lib_frac_chunk_constr_ident)
                then Rewriter.return (Map.empty (module Ident))
                else
                  (* The value must match exactly; the available fraction is only a
                 fallback. Traverse values in both passes for nested resource choices. *)
                  match exprs with
                  | [ value; fraction ] ->
                      let project destructor typ =
                        Expr.mk_app ~typ
                          (Expr.DataDestr (QualIdent.append ra_name destructor))
                          [ concrete_expr ]
                      in
                      let* values =
                        core_witness_comp ~resource_fallback exists
                          (project Predefs.lib_frac_chunk_destr1_ident
                             (Expr.to_type value))
                          value true
                      in
                      if not resource_fallback then Rewriter.return values
                      else
                        let+ fractions =
                          core_witness_comp ~resource_fallback exists
                            (project Predefs.lib_frac_chunk_destr2_ident
                               (Expr.to_type fraction))
                            fraction true
                        in
                        Map.merge values fractions ~f:(fun ~key:_ -> function
                          | `Both (value, _) | `Left value -> Some value
                          | `Right fraction -> Some fraction)
                  | _ -> Rewriter.return (Map.empty (module Ident)))
            | _ ->
                Error.type_error (Expr.to_loc given_expr) "Expected a data constructor."
          else if QualIdent.(orig_name = Predefs.lib_agree_mod_qual_ident) then
            match given_expr with
            | App (DataConstr constr_ident, exprs, _) ->
                if
                  Ident.(
                    QualIdent.unqualify constr_ident = Predefs.lib_agree_constr_ident)
                then
                  let agree_chunk =
                    Expr.mk_app
                      ~typ:(Expr.to_type (List.hd_exn exprs))
                      (Expr.DataDestr
                         (QualIdent.append ra_name Predefs.lib_agree_destr1_ident))
                      [ concrete_expr ]
                  in
                  core_witness_comp ~resource_fallback exists agree_chunk
                    (List.hd_exn exprs) true
                else Rewriter.return (Map.empty (module Ident))
            | _ ->
                Error.type_error (Expr.to_loc given_expr) "Expected a data constructor."
          else Rewriter.return (Map.empty (module Ident))
      | true -> (
          match given_expr with
          | App (((Plus | Minus) as operator), [ left; right ], attr)
            when Type.is_num (Expr.to_type concrete_expr) && Type.is_num attr.expr_type ->
              let invert target other operator first second =
                let target_vars = Expr.local_vars target in
                let other_vars = Expr.local_vars other in
                (* Invert only targets that occur on one side of this operation. *)
                let vars =
                  List.filter exists ~f:(fun var ->
                      Set.mem target_vars var.var_name
                      && not (Set.mem other_vars var.var_name))
                in
                let typ = Type.join (Expr.to_type first) (Expr.to_type second) in
                if List.is_empty vars || not (Type.subtype_of typ (Expr.to_type target))
                then Rewriter.return (Map.empty (module Ident))
                else
                  let inverse =
                    Expr.mk_app ~loc:attr.expr_loc ~typ operator [ first; second ]
                  in
                  core_witness_comp ~resource_fallback vars inverse target true
              in
              let* left_witnesses =
                match operator with
                | Plus -> invert left right Minus concrete_expr right
                | _ -> invert left right Plus concrete_expr right
              in
              let* right_witnesses =
                match operator with
                | Plus -> invert right left Minus concrete_expr left
                | _ -> invert right left Minus left concrete_expr
              in
              Rewriter.return
                (Map.merge left_witnesses right_witnesses ~f:(fun ~key:_ -> function
                  | `Both (left, _) | `Left left -> Some left
                  | `Right right -> Some right))
          | App (Uminus, [ operand ], attr)
            when Type.is_num (Expr.to_type concrete_expr)
                 && Type.subtype_of (Expr.to_type concrete_expr) (Expr.to_type operand) ->
              core_witness_comp ~resource_fallback exists
                (Expr.mk_app ~loc:attr.expr_loc ~typ:(Expr.to_type concrete_expr) Uminus
                   [ concrete_expr ])
                operand true
          | App (Var ident, [], _) ->
              if
                List.exists exists ~f:(fun var_decl ->
                    QualIdent.(QualIdent.from_ident var_decl.var_name = ident))
              then
                Rewriter.return
                  (Map.singleton (module Ident) (QualIdent.unqualify ident) concrete_expr)
              else Rewriter.return (Map.empty (module Ident))
          | App (Var singleton, [ pattern ], _)
            when resource_fallback
                 && String.equal
                      (Ident.name (QualIdent.unqualify singleton))
                      (Expr.enumeration_name "{" ~singleton:true)
                 && Type.is_set (Expr.to_type concrete_expr)
                 && List.exists exists ~f:(fun vd ->
                     Set.mem (Expr.local_vars pattern) vd.var_name) ->
              let* original, _, _ = Rewriter.find singleton in
              if QualIdent.(pop original = Predefs.lib_sets_mod_qual_ident) then
                let* chosen = singleton_choice exists concrete_expr pattern in
                begin match chosen with
                | None -> Rewriter.return (Map.empty (module Ident))
                | Some chosen ->
                    core_witness_comp ~resource_fallback exists chosen pattern true
                end
              else Rewriter.return (Map.empty (module Ident))
          | App (Enumeration "{", [ pattern ], _)
            when resource_fallback
                 && Type.is_set (Expr.to_type concrete_expr)
                 && List.exists exists ~f:(fun vd ->
                     Set.mem (Expr.local_vars pattern) vd.var_name) ->
              let* chosen = singleton_choice exists concrete_expr pattern in
              begin match chosen with
              | None -> Rewriter.return (Map.empty (module Ident))
              | Some chosen ->
                  core_witness_comp ~resource_fallback exists chosen pattern true
              end
          | App (Tuple, exprs, _) ->
              let* concrete_type =
                !Rewriter.expand_type_expr_ref (Expr.to_type concrete_expr)
              in
              let concrete_expr = Expr.set_type concrete_expr concrete_type in
              let indexed_exprs = List.mapi exprs ~f:(fun i expr -> (expr, i)) in

              let* witness_map =
                Rewriter.List.fold_left indexed_exprs
                  ~init:(Map.empty (module Ident))
                  ~f:(fun witness_map (expr, index) ->
                    let* new_witness_map =
                      core_witness_comp ~resource_fallback exists
                        (if Int.(List.length indexed_exprs = 1) then concrete_expr
                         else Expr.mk_tuple_lookup concrete_expr index)
                        expr true
                    in

                    let witness_map =
                      Map.merge witness_map new_witness_map ~f:(fun ~key:_ -> function
                        | `Both (w1, w2) -> Some w1
                        | `Left w1 -> Some w1
                        | `Right w2 -> Some w2)
                    in

                    Rewriter.return witness_map)
              in

              Rewriter.return witness_map
          | App (DataConstr qual_iden, exprs, _) ->
              let* destrs = ProgUtils.get_data_destrs_from_constr qual_iden in

              let* destrs =
                Rewriter.List.map destrs ~f:(fun destr ->
                    let+ destr_ret_type =
                      let* destr_symbol = Rewriter.find_and_reify destr in
                      match destr_symbol with
                      | DestrDef destr -> Rewriter.return destr.destr_return_type
                      | _ ->
                          Error.internal_error (Expr.to_loc given_expr)
                            "expected a destructor definition"
                    in

                    (destr, destr_ret_type))
              in

              let destr_concrete_exprs_and_sub_exprs =
                List.map2_exn destrs exprs ~f:(fun (destr, ret_typ) expr ->
                    ( Expr.mk_app ~typ:ret_typ (Expr.DataDestr destr) [ concrete_expr ],
                      expr ))
              in

              let* witness_map =
                Rewriter.List.fold_left destr_concrete_exprs_and_sub_exprs
                  ~init:(Map.empty (module Ident))
                  ~f:(fun witness_map (destr_concrete_expr, sub_expr) ->
                    let* new_witness_map =
                      core_witness_comp ~resource_fallback exists destr_concrete_expr
                        sub_expr true
                    in

                    let witness_map =
                      Map.merge witness_map new_witness_map ~f:(fun ~key:_ -> function
                        | `Both (w1, w2) -> Some w1
                        | `Left w1 -> Some w1
                        | `Right w2 -> Some w2)
                    in

                    Rewriter.return witness_map)
              in
              Rewriter.return witness_map
          | _ ->
              Rewriter.return (Map.empty (module Ident))
              (* Adds the notes on existentials without a witness to the errors [spec] reports if it
   fails. A [spec] that reports no error of its own gets them as warnings instead. *)
          ))

and comprehension_witnesses ?(resource_fallback = false) (exists : var_decl list)
    (concrete_expr : expr) (key : var_decl) (body : expr) : expr ident_map Rewriter.t =
  let open Rewriter.Syntax in
  let loc = Expr.to_loc body in
  let is_key = function
    | Expr.App (Var x, [], _) -> QualIdent.equal x (QualIdent.from_ident key.var_name)
    | _ -> false
  in
  let mentions_key e = Set.mem (Expr.local_vars e) key.var_name in
  let entry_at i = Expr.mk_maplookup ~loc concrete_expr i in
  match body with
  | App (Ite, [ App (Eq, [ l; r ], _); pattern; _ ], _)
    when (is_key l && not (mentions_key r)) || (is_key r && not (mentions_key l)) ->
      let i = if is_key l then r else l in
      let pattern =
        Expr.alpha_renaming pattern
          (Map.singleton (module QualIdent) (QualIdent.from_ident key.var_name) i)
      in
      core_witness_comp ~resource_fallback exists (entry_at i) pattern false
  | App (Ite, [ _; pattern; _ ], _) ->
      Rewriter.List.fold_left exists
        ~init:(Map.empty (module Ident))
        ~f:(fun witnesses map_var ->
          match entry_var map_var with
          | Some entry ->
              let replaced, changed =
                read_entries ~map_var ~key:key.var_name ~entry pattern
              in
              if not changed then Rewriter.return witnesses
              else
                let* inner =
                  core_witness_comp ~resource_fallback [ entry ]
                    (entry_at (Expr.from_var_decl key))
                    replaced false
                in
                begin match Map.find inner entry.var_name with
                | Some witness
                  when not
                         (List.exists exists ~f:(fun vd ->
                              Set.mem (Expr.local_vars witness) vd.var_name)) ->
                    let map =
                      Expr.mk_binder ~loc ~typ:map_var.var_type Compr [ key ] witness
                    in
                    Rewriter.return (Map.set witnesses ~key:map_var.var_name ~data:map)
                | _ -> Rewriter.return witnesses
                end
          | None -> Rewriter.return witnesses)
  | _ -> Rewriter.return (Map.empty (module Ident))

let with_witness_notes (notes : Error.t list) (spec : Stmt.spec) : Stmt.spec =
  match spec.spec_error with
  | [] ->
      List.iter notes ~f:(fun (_, loc, msg) ->
          Logs.warn (fun m -> m "%s%s" (Loc.to_string loc) msg));
      spec
  | spec_error ->
      { spec with spec_error = spec_error @ List.map notes ~f:Stmt.mk_const_spec_error }

(** What a resource comes from: a statement, a resource in it, and that one's position. *)
module Origin = struct
  module T = struct
    type t = Loc.t * Loc.t * int [@@deriving compare, sexp_of]
  end

  include T
  include Comparator.Make (T)
end

type held = {
  atom : expr;
  guards : expr list;
  quantified : var_decl list;
  inner : expr list;
  held_loc : Loc.t;
  origin : Origin.t;
}
(** A resource inhaled at [held_loc], by a precondition, a call or an unfold, if [guards]
    hold: for all values of the variables [quantified], [atom] where [inner] holds.
    Entries with the same [origin] name the same resource, such as through a copied
    variable. *)

(** [h] as one expression, to compare resources up to the names of their variables. *)
let held_form (h : held) =
  if List.is_empty h.quantified then h.atom
  else
    let loc = Expr.to_loc h.atom in
    Expr.mk_binder ~loc Forall h.quantified
      (Expr.mk_impl ~loc (Expr.mk_and ~loc h.inner) h.atom)

let is_resource (expr : expr) =
  Type.equal (Expr.to_type expr |> Type.set_ghost false) Type.perm

(** The resources of [expr] outside universal quantifiers, with the conditions under which
    [expr] contains them, and the existentials [bound] around them that they or the
    conditions mention. *)
let rec resource_atoms ?(bound = []) ?(guards = []) (expr : expr) :
    (expr * expr list * var_decl list) list =
  match expr with
  | Binder (Exists, vds, _, e, _) -> resource_atoms ~bound:(vds @ bound) ~guards e
  | Binder _ -> []
  | App ((Var _ | Own | AUPredCommit _), _ :: _, _) when is_resource expr ->
      let mentioned =
        Set.union_list (module Ident) (List.map (expr :: guards) ~f:Expr.local_vars)
      in
      [ (expr, guards, List.filter bound ~f:(fun vd -> Set.mem mentioned vd.var_name)) ]
  | App (Ite, [ c; a; b ], _) ->
      resource_atoms ~bound ~guards:(c :: guards) a
      @ resource_atoms ~bound ~guards:(Expr.mk_not c :: guards) b
  | App (Impl, [ c; a ], _) -> resource_atoms ~bound ~guards:(c :: guards) a
  | App (_, es, _) -> List.concat_map es ~f:(resource_atoms ~bound ~guards)

type quantified_atom = {
  q_vars : var_decl list;  (** The variables of the quantifier. *)
  q_guards : expr list;  (** The conditions outside it. *)
  q_atom : expr;
  q_inner : expr list;  (** The conditions inside it. *)
  q_inner_bound : var_decl list;  (** The existentials inside it that these mention. *)
  q_bound : var_decl list;  (** The existentials around it that these mention. *)
}

(** The predicate instances of [expr] under one universal quantifier. Field resources
    under one are left to the witnesses computed entry by entry, from the heap. *)
let rec quantified_atoms ?(bound = []) ?(guards = []) (expr : expr) : quantified_atom list
    =
  match expr with
  | Binder (Exists, vds, _, e, _) -> quantified_atoms ~bound:(vds @ bound) ~guards e
  | Binder (Forall, qvs, _, e, _) ->
      List.filter_map (resource_atoms e) ~f:(fun (atom, inner, inner_bound) ->
          let open Option.Let_syntax in
          let%map () = match atom with App (Var _, _, _) -> Some () | _ -> None in
          let mentioned =
            Set.union_list
              (module Ident)
              (List.map ((atom :: inner) @ guards) ~f:Expr.local_vars)
          in
          {
            q_vars = qvs;
            q_guards = guards;
            q_atom = atom;
            q_inner = inner;
            q_inner_bound = inner_bound;
            q_bound = List.filter bound ~f:(fun vd -> Set.mem mentioned vd.var_name);
          })
  | Binder _ -> []
  | App (Ite, [ c; a; b ], _) ->
      quantified_atoms ~bound ~guards:(c :: guards) a
      @ quantified_atoms ~bound ~guards:(Expr.mk_not c :: guards) b
  | App (Impl, [ c; a ], _) -> quantified_atoms ~bound ~guards:(c :: guards) a
  | App (_, es, _) -> List.concat_map es ~f:(quantified_atoms ~bound ~guards)

(** Whether [value] stays the value of what it names: it reads no resource, which may have
    changed since, and has no binders, such as comprehensions, whose copies the encoding
    need not prove equal. *)
let rec stable = function
  | Expr.Binder _ | App (ResourceView _, _, _) -> false
  | App (_, args, _) -> List.for_all args ~f:stable

(** [e] with the variables in [pinned] replaced by their values, which may name other
    pinned variables, such as a bound argument of an earlier call. *)
let named_by (pinned : (QualIdent.t * expr) list) (e : expr) : expr =
  let pinned = List.filter pinned ~f:(fun (_, value) -> stable value) in
  let values = Map.of_alist_reduce (module QualIdent) pinned ~f:(fun v _ -> v) in
  let rec named fuel e =
    let e' = Expr.alpha_renaming e values in
    if fuel = 0 || Expr.alpha_equal e e' then e' else named (fuel - 1) e'
  in
  named (List.length pinned) e

(** The resources held after [stmt], a basic statement, given those [held] before it: a
    cut ends them all, an inhale adds its resources, an assignment ends those that mention
    the assigned variables and copies those that mention a variable it copies. *)
let track_held (stmt : Stmt.t) (held : held list) : held list =
  match stmt.stmt_desc with
  | Basic (Spec (Cut _, _)) -> []
  | Basic (Spec (Inhale, spec)) ->
      let atoms = resource_atoms spec.spec_form in
      let origin atom i = (stmt.stmt_loc, Expr.to_loc atom, i) in
      List.filter_mapi atoms ~f:(fun i (atom, guards, bound) ->
          Option.some_if (List.is_empty bound)
            {
              atom;
              guards;
              quantified = [];
              inner = [];
              held_loc = stmt.stmt_loc;
              origin = origin atom i;
            })
      @ List.filter_mapi (quantified_atoms spec.spec_form) ~f:(fun i q ->
          Option.some_if
            (List.is_empty q.q_bound && List.is_empty q.q_inner_bound)
            {
              atom = q.q_atom;
              guards = q.q_guards;
              quantified = q.q_vars;
              inner = q.q_inner;
              held_loc = stmt.stmt_loc;
              origin = origin q.q_atom (List.length atoms + i);
            })
      @ held
  | _ ->
      let assigned = StructuredFlow.assigned_vars stmt in
      let mentions_any vars h =
        List.exists
          ((h.atom :: h.guards) @ h.inner)
          ~f:(fun e -> List.exists vars ~f:(Set.mem (Expr.local_vars e)))
      in
      let copies =
        match stmt.stmt_desc with
        | Basic (Assign { assign_lhs; assign_rhs; _ }) -> begin
            let rhs = match assign_rhs with App (Tuple, es, _) -> es | e -> [ e ] in
            match List.zip assign_lhs rhs with
            | Ok pairs ->
                List.fold pairs
                  ~init:(Map.empty (module QualIdent))
                  ~f:(fun renaming (x, e) ->
                    match e with
                    | App (Var y, [], _) when List.is_empty (QualIdent.path y) ->
                        Map.set renaming ~key:y
                          ~data:(Expr.mk_var ~typ:(Expr.to_type e) x)
                    | _ -> renaming)
            | Unequal_lengths -> Map.empty (module QualIdent)
          end
        | _ -> Map.empty (module QualIdent)
      in
      let copied =
        List.filter_map held ~f:(fun h ->
            Option.some_if
              (mentions_any (List.map (Map.keys copies) ~f:QualIdent.unqualify) h)
              {
                h with
                atom = Expr.alpha_renaming h.atom copies;
                guards = List.map h.guards ~f:(fun g -> Expr.alpha_renaming g copies);
                inner = List.map h.inner ~f:(fun g -> Expr.alpha_renaming g copies);
              })
      in
      copied @ List.filter held ~f:(fun h -> not (mentions_any assigned h))

(** The resources held after a branch on [test] whose arms leave [a] and [b] held: those
    of each arm, guarded by its condition, or, without a condition, those of both. *)
let join_held (test : expr option) (a : held list) (b : held list) : held list =
  let same h h' =
    Expr.alpha_equal (held_form h) (held_form h')
    && List.equal Expr.alpha_equal h.guards h'.guards
  in
  let common = List.filter a ~f:(fun h -> List.exists b ~f:(same h)) in
  let only arm other guard =
    List.filter_map arm ~f:(fun h ->
        Option.some_if
          (not (List.exists other ~f:(same h)))
          { h with guards = guard :: h.guards })
  in
  match test with
  | None -> common
  | Some test -> only a b test @ only b a (Expr.mk_not test) @ common

(** Witnesses of the existentials [vds] in the arguments of [atom] from the resource
    [held], with the conditions under which it is the same instance: that its other
    arguments are equal. [None] if it is another predicate or the arguments do not fit. *)
let held_witnesses ~expand ~printers (atom : expr) (vds : var_decl list) (held : expr) :
    ((Ident.t * expr) list * expr list) option =
  (* Tuples, such as an update's results, are matched by component. *)
  let rec arguments args1 args2 acc =
    List.fold2_exn args1 args2 ~init:acc ~f:(fun acc a h ->
        Option.bind acc ~f:(fun (binds, conds) ->
            let mentioned =
              List.filter vds ~f:(fun vd -> Set.mem (Expr.local_vars a) vd.var_name)
            in
            match (a, h) with
            | _ when List.is_empty mentioned ->
                if Expr.alpha_equal a h then Some (binds, conds)
                else Some (binds, Expr.mk_eq ~loc:(Expr.to_loc a) a h :: conds)
            | App (Tuple, parts1, _), App (Tuple, parts2, _)
              when List.length parts1 = List.length parts2 ->
                arguments parts1 parts2 (Some (binds, conds))
            | _ ->
                Option.map
                  (ExpressionMatching.match_up_expr ~expand ~printers a h mentioned)
                  ~f:(fun matched ->
                    ( Map.fold matched ~init:binds ~f:(fun ~key ~data:(_, value) binds ->
                          (key, value) :: binds),
                      conds ))))
  in
  match (atom, held) with
  | App (c1, args1, _), App (c2, args2, _)
    when Expr.equal_constr c1 c2 && List.length args1 = List.length args2 ->
      arguments args1 args2 (Some ([], []))
  | _ -> None

(** Witnesses of the existentials of [expr] outside universal quantifiers that are
    arguments of its resources, from the resources [held] before it: the values in the
    same arguments of the latest instance of the same predicate that is held, as its
    guards say, and whose other arguments are equal to the resource's. *)
let held_fallbacks ~expand ~printers (held : held list) (expr : expr) : fallback list =
  let plain, quantified =
    List.partition_tf held ~f:(fun h -> List.is_empty h.quantified)
  in
  let candidates =
    List.concat_map (resource_atoms expr) ~f:(fun (atom, _, vds) ->
        if List.is_empty vds then []
        else
          List.filter_map plain ~f:(fun h ->
              Option.map (held_witnesses ~expand ~printers atom vds h.atom)
                ~f:(fun (binds, conds) -> (binds, h.guards @ conds, h.held_loc))))
  in
  (* A resource under a quantifier, from one held under a quantifier over the same types:
     its variables renamed to the resource's, where no value depends on them. *)
  let quantified_candidate (q : quantified_atom) (h : held) =
    match List.zip h.quantified q.q_vars with
    | Unequal_lengths -> None
    | Ok pairs ->
        let same_types =
          List.for_all pairs ~f:(fun ((v : var_decl), (w : var_decl)) ->
              Type.equal v.var_type w.var_type)
        in
        let renaming =
          List.fold pairs
            ~init:(Map.empty (module QualIdent))
            ~f:(fun map ((v : var_decl), w) ->
              Map.set map
                ~key:(QualIdent.from_ident v.var_name)
                ~data:(Expr.from_var_decl w))
        in
        let names = List.map q.q_vars ~f:(fun vd -> vd.var_name) in
        let independent e = not (List.exists names ~f:(Set.mem (Expr.local_vars e))) in
        Option.bind (Option.some_if same_types ()) ~f:(fun () ->
            held_witnesses ~expand ~printers q.q_atom q.q_bound
              (Expr.alpha_renaming h.atom renaming))
        |> Option.bind ~f:(fun (binds, conds) ->
            Option.some_if
              (List.for_all conds ~f:independent
              && List.for_all binds ~f:(fun (_, value) -> independent value))
              (binds, h.guards @ conds, h.held_loc))
  in
  let quantified_candidates =
    List.concat_map (quantified_atoms expr) ~f:(fun q ->
        if List.is_empty q.q_bound then []
        else List.filter_map quantified ~f:(quantified_candidate q))
  in
  (* Per existential, the latest unconditional candidate, which is held, or else its
     candidate values, the latest first. *)
  let by_existential candidates =
    List.fold candidates
      ~init:(Map.empty (module Ident))
      ~f:(fun map (binds, conds, held_loc) ->
        List.fold binds ~init:map ~f:(fun map (x, value) ->
            Map.update map x ~f:(fun choices ->
                match Option.value choices ~default:[] with
                | [ ([], _, _) ] as choices -> choices
                | _ when List.is_empty conds -> [ (conds, value, held_loc) ]
                | choices -> choices @ [ (conds, value, held_loc) ])))
  in
  let fallbacks candidates =
    Map.fold (by_existential candidates) ~init:[] ~f:(fun ~key ~data:choices fallbacks ->
        match List.rev choices with
        | [] -> fallbacks
        | (_, last, _) :: earlier ->
            let value =
              List.fold earlier ~init:last ~f:(fun value (conds, v, _) ->
                  witness_ite ~loc:(Expr.to_loc v) (Expr.mk_and conds) v value)
            in
            let lines =
              List.map choices ~f:(fun (_, _, loc) -> Int.to_string (Loc.start_line loc))
              |> List.dedup_and_sort ~compare:String.compare
            in
            {
              existential = key;
              value;
              origin =
                Printf.sprintf "the value of the instance held since line %s"
                  (String.concat ~sep:" or " lines);
            }
            :: fallbacks)
  in
  (* Instances held without a quantifier take precedence. *)
  let plain = fallbacks candidates in
  plain
  @ List.filter (fallbacks quantified_candidates) ~f:(fun f ->
      not (List.exists plain ~f:(fun p -> Ident.equal p.existential f.existential)))

(** The variables of [expr] outside the implicit arguments of predicate instances, which
    the heap encoding fixes. *)
let rec pinnable_vars (expr : expr) : (Ident.t, Ident.comparator_witness) Set.t Rewriter.t
    =
  let open Rewriter.Syntax in
  let union exprs =
    let+ sets = Rewriter.List.map exprs ~f:pinnable_vars in
    Set.union_list (module Ident) sets
  in
  match expr with
  | App (Var qual_ident, (_ :: _ as args), _) -> (
      let* symbol = Rewriter.find qual_ident in
      match Rewriter.Symbol.orig_symbol symbol with
      | CallDef
          { call_decl = { call_decl_kind = Pred | Invariant; call_decl_formals; _ }; _ }
        ->
          union (List.take args (List.length call_decl_formals))
      | _ -> union args)
  | App (_, [], _) -> Rewriter.return (Expr.local_vars expr)
  | App (_, args, _) -> union args
  | Binder (_, vds, _, body, _) ->
      let+ vars = pinnable_vars body in
      List.fold vds ~init:vars ~f:(fun vars vd -> Set.remove vars vd.var_name)

(** The variables of the existentials in [expr]. *)
let rec existentials (expr : expr) =
  match expr with
  | Binder (Exists, vds, _, e, _) -> vds @ existentials e
  | Binder (_, _, _, e, _) -> existentials e
  | App (_, es, _) -> List.concat_map es ~f:existentials

(** [expr] with the existentials that share a name with a variable of the resources [held]
    renamed apart, since their values may become the existentials' witnesses. *)
let rename_existentials_apart ~(held : held list) (expr : expr) : expr Rewriter.t =
  let open Rewriter.Syntax in
  let avoid =
    List.concat_map held ~f:(fun h ->
        List.map ((h.atom :: h.guards) @ h.inner) ~f:Expr.local_vars)
    |> Set.union_list (module Ident)
  in
  let rename_decl (vd : var_decl) =
    if not (Set.mem avoid vd.var_name) then Rewriter.return (vd, None)
    else
      let fresh = { vd with var_name = Ident.fresh vd.var_loc vd.var_name.ident_name } in
      let+ _ =
        Rewriter.introduce_symbol
          (Module.VarDef { var_decl = fresh; var_init = None; var_is_free = NotFree })
      in
      (fresh, Some (QualIdent.from_ident vd.var_name, Expr.from_var_decl fresh))
  in
  let rec rename (expr : expr) =
    match expr with
    | Binder (Exists, vds, trgs, e, attr) ->
        let* renamed = Rewriter.List.map vds ~f:rename_decl in
        let substitution =
          Map.of_alist_exn (module QualIdent) (List.filter_map renamed ~f:snd)
        in
        let+ e = rename e in
        let trgs =
          List.map trgs ~f:(List.map ~f:(fun t -> Expr.alpha_renaming t substitution))
        in
        Binder
          (Exists, List.map renamed ~f:fst, trgs, Expr.alpha_renaming e substitution, attr)
    | Binder (b, vds, trgs, e, attr) ->
        let+ e = rename e in
        Binder (b, vds, trgs, e, attr)
    | App (c, es, attr) ->
        let+ es = Rewriter.List.map es ~f:rename in
        App (c, es, attr)
  in
  if Set.is_empty avoid then Rewriter.return expr else rename expr

(** [stmt], a basic statement, with the witnesses of its existentials computed if it is an
    exhale or assertion, where [follows_assert] is the assertion right before it, if any,
    and [held] the resources held before it. *)
let rec rewrite_one ~follows_assert ~held (stmt : Stmt.t) : Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  let loc = Stmt.to_loc stmt in
  match stmt.stmt_desc with
  | Basic (Spec (Exhale, spec)) ->
      (* The fallback witnesses of a fold become existentials again, which keep them
         where no witness is computed. *)
      let* exhale_expr, fallbacks =
        let fallback_vars =
          Set.to_list (Set.filter (Expr.local_vars spec.spec_form) ~f:is_fallback)
        in
        if List.is_empty fallback_vars then Rewriter.return (spec.spec_form, [])
        else
          let* abstracted =
            Rewriter.List.map fallback_vars ~f:(fun x ->
                let* symbol = Rewriter.find (QualIdent.from_ident x) in
                let+ fallback = Rewriter.Symbol.reify_var_decl symbol in
                let name = String.chop_prefix_exn x.ident_name ~prefix:fallback_prefix in
                let existential =
                  {
                    fallback with
                    var_name = Ident.fresh loc (abstracted_prefix ^ name);
                    var_loc = loc;
                  }
                in
                (x, fallback, existential))
          in
          (* Declared, as the bound variables of predicate bodies are. *)
          let+ () =
            Rewriter.List.iter abstracted ~f:(fun (_, _, var_decl) ->
                let+ _ =
                  Rewriter.introduce_symbol
                    (Module.VarDef { var_decl; var_init = None; var_is_free = NotFree })
                in
                ())
          in
          let renaming =
            List.fold abstracted
              ~init:(Map.empty (module QualIdent))
              ~f:(fun map (x, _, existential) ->
                Map.set map ~key:(QualIdent.from_ident x)
                  ~data:(Expr.from_var_decl existential))
          in
          ( requantify ~loc
              (List.map abstracted ~f:(fun (_, _, e) -> e))
              (Expr.alpha_renaming spec.spec_form renaming),
            List.map abstracted ~f:(fun (_, fallback, existential) ->
                {
                  existential = existential.var_name;
                  value = Expr.from_var_decl fallback;
                  origin =
                    Printf.sprintf "the value from the unfold at line %d"
                      (Loc.start_line fallback.var_loc);
                }) )
      in
      let* exhale_expr = rename_existentials_apart ~held exhale_expr in
      (* The existentials of an exhale that matches up with the assertion before it are
         those of the assertion, as the heap translation finds for those not abstracted. *)
      let* printers = Rewriter.current_printers in
      let* expand = Rewriter.current_type_expander in
      let exhale_expr =
        match
          Option.bind follows_assert ~f:(fun assertion ->
              ExpressionMatching.match_up_expr ~expand ~printers exhale_expr assertion
                (existentials exhale_expr))
        with
        | None -> exhale_expr
        | Some matched ->
            let values =
              Map.fold matched
                ~init:(Map.empty (module QualIdent))
                ~f:(fun ~key ~data:(_, value) map ->
                  Map.set map ~key:(QualIdent.from_ident key) ~data:value)
            in
            let rec substitute (expr : expr) =
              match expr with
              | Binder (Exists, vds, trgs, e, attr) -> begin
                  let e = Expr.alpha_renaming (substitute e) values in
                  match
                    List.filter vds ~f:(fun vd -> not (Map.mem matched vd.var_name))
                  with
                  | [] -> e
                  | vds -> Binder (Exists, vds, trgs, e, attr)
                end
              | Binder (b, vds, trgs, e, attr) -> Binder (b, vds, trgs, substitute e, attr)
              | App (And, es, attr) ->
                  Expr.mk_and ~loc:attr.expr_loc (List.map es ~f:substitute)
              | App (Or, es, attr) ->
                  Expr.mk_or ~loc:attr.expr_loc (List.map es ~f:substitute)
              | App (c, es, attr) -> App (c, List.map es ~f:substitute, attr)
            in
            substitute exhale_expr
      in
      let fallbacks = fallbacks @ held_fallbacks ~expand ~printers held exhale_expr in
      let* elim_expr, wtns_specs, notes, _ =
        find_witnesses_elim_exists ~fallbacks exhale_expr
      in

      let* () =
        Rewriter.Logs.debug (fun printers m ->
            m
              "WitnessComputation.rewrite_stmt: \n\
              \ init exhale_expr: %a \n\
              \ elim exhale_expr: %a\n\
              \          "
              printers.pr_expr exhale_expr printers.pr_expr elim_expr)
      in

      let spec = with_witness_notes notes { spec with spec_form = elim_expr } in
      let exhale_stmt = { stmt with stmt_desc = Basic (Spec (Exhale, spec)) } in

      let wtns_specs_stmts =
        List.map wtns_specs ~f:(fun spec_expr ->
            Stmt.mk_assume_expr ~loc spec_expr
              ~cmnt:"Witness binding `assume`, for existentials during exhale.")
      in

      Rewriter.return (Stmt.mk_block_stmt ~loc (wtns_specs_stmts @ [ exhale_stmt ]))
  | Basic (Spec (Assert, spec)) ->
      let* spec_form = rename_existentials_apart ~held spec.spec_form in
      let+ stmt, _, _, _ = rewrite_assert ~held stmt { spec with spec_form } in
      stmt
  | Basic (Bind bind_desc) ->
      let+ stmt, _ = rewrite_bind ~held stmt bind_desc in
      stmt
  | _ -> Rewriter.return stmt

(** The assertion [stmt] of [spec] with the witnesses of its existentials computed, given
    the resources [held] before it, its assertion with the existentials eliminated, and
    the definitions of the witnesses. *)
and rewrite_assert ~held (stmt : Stmt.t) (spec : Stmt.spec) :
    (Stmt.t * expr * expr list * QualIdent.t list) Rewriter.t =
  let open Rewriter.Syntax in
  let loc = Stmt.to_loc stmt in
  let assert_expr = spec.spec_form in
  let* printers = Rewriter.current_printers in
  let* expand = Rewriter.current_type_expander in
  let fallbacks = held_fallbacks ~expand ~printers held assert_expr in
  let+ elim_expr, wtns_specs, notes, chosen =
    find_witnesses_elim_exists ~fallbacks assert_expr
  in
  let spec = with_witness_notes notes { spec with spec_form = elim_expr } in
  let assert_stmt = { stmt with stmt_desc = Basic (Spec (Assert, spec)) } in
  let wtns_specs_stmts =
    List.map wtns_specs ~f:(fun spec_expr ->
        Stmt.mk_assume_expr ~loc spec_expr
          ~cmnt:"Witness binding `assume`, for existentials during assert.")
  in
  ( Stmt.mk_block_stmt ~loc (wtns_specs_stmts @ [ assert_stmt ]),
    elim_expr,
    wtns_specs,
    chosen )

(** The bind [stmt] of [bind_desc] lowered: the assertion that values satisfy its
    right-hand side, with witnesses computed, then the bound variables take the asserted
    values where the elimination of the assertion's existentials shows them, and arbitrary
    values that satisfy it otherwise. Choosing their values is sound since bound
    variables, implicit arguments included, are ghost. *)
and rewrite_bind ~held (stmt : Stmt.t) (bind_desc : Stmt.bind_desc) :
    (Stmt.t * (QualIdent.t * expr) list) Rewriter.t =
  let open Rewriter.Syntax in
  let loc = Stmt.to_loc stmt in
  let* bind = ResourceRewrites.lower_bind stmt bind_desc in
  let* assert_stmt, elim_expr, definitions, chosen =
    match bind.bind_assert.stmt_desc with
    | Basic (Spec (Assert, spec)) -> rewrite_assert ~held bind.bind_assert spec
    | _ -> Error.internal_error loc "A bind lowers to an assertion"
  in
  let* printers = Rewriter.current_printers in
  let* expand = Rewriter.current_type_expander in
  let values =
    match bind.bind_assert.stmt_desc with
    | Basic (Spec (Assert, { spec_form; _ })) ->
        ExpressionMatching.match_up_expr ~partial:true ~expand ~printers spec_form
          elim_expr (existentials spec_form)
    | _ -> None
  in
  let* pinnable =
    match bind.bind_assert.stmt_desc with
    | Basic (Spec (Assert, { spec_form = Binder (Exists, _, _, body, _); _ })) ->
        pinnable_vars body
    | _ -> Rewriter.return (Set.empty (module Ident))
  in
  (* A value that mentions a bound variable would read its new value. *)
  let mentions_bound value =
    let vars = Expr.local_vars value in
    List.exists bind.bind_targets ~f:(fun { target; existential; _ } ->
        Set.mem vars existential.var_name
        || Set.mem vars (QualIdent.unqualify (Expr.to_qual_ident target)))
  in
  let pins =
    List.filter_map bind.bind_targets ~f:(fun ResourceRewrites.{ target; existential } ->
        Option.some_if (Set.mem pinnable existential.var_name) ()
        |> Option.bind ~f:(fun () -> values)
        |> Option.bind ~f:(fun values -> Map.find values existential.var_name)
        |> Option.bind ~f:(fun (_, value) ->
            Option.some_if (not (mentions_bound value)) (target, value)))
  in
  let pin_stmts =
    List.map pins ~f:(fun (target, value) ->
        Stmt.mk_assume_expr ~loc ~cmnt:"The value the bind statement asserted."
          (Expr.mk_eq ~loc target value))
  in
  (* The pinned values, with the witnesses outside quantifiers spelled out. *)
  let defined =
    List.fold definitions
      ~init:(Map.empty (module QualIdent))
      ~f:(fun defined definition ->
        match definition with
        | App (Eq, [ App (Var placeholder, [], _); value ], _) ->
            Map.set defined ~key:placeholder ~data:value
        | _ -> defined)
  in
  (* For tracking held instances, a value read off the heap is named by the held
     instance it falls back to, which has the same value. *)
  let held_values =
    match bind.bind_assert.stmt_desc with
    | Basic (Spec (Assert, { spec_form; _ })) ->
        held_fallbacks ~expand ~printers held spec_form
    | _ -> []
  in
  (* A value is determined if it names no function introduced for a witness that no single
     candidate determines. *)
  let chosen = Set.of_list (module QualIdent) chosen in
  let determined value = Set.is_empty (Set.inter (Expr.symbols value) chosen) in
  (* Otherwise, or if it reads a resource, the held instance it falls back to names it. *)
  let tracked_value target value =
    let value = Expr.alpha_renaming value defined in
    if determined value && stable value then Some value
    else
      List.find_map bind.bind_targets
        ~f:(fun ResourceRewrites.{ target = t; existential } ->
          Option.some_if (Expr.alpha_equal t target) existential.var_name)
      |> Option.bind ~f:(fun name ->
          List.find held_values ~f:(fun f -> Ident.equal f.existential name))
      |> Option.bind ~f:(fun f ->
          match f.value with App (Ite, _, _) -> None | v -> Some v)
      |> fun fallback ->
      Option.first_some fallback (Option.some_if (determined value) value)
  in
  let+ assume_stmt = ResourceRewrites.rewriter_skolemize_assume_stmts bind.bind_assume in
  ( Stmt.mk_block_stmt ~loc
      ((assert_stmt :: bind.bind_havocs) @ pin_stmts @ [ assume_stmt ]),
    List.filter_map pins ~f:(fun (target, value) ->
        Option.map (tracked_value target value) ~f:(fun value ->
            (Expr.to_qual_ident target, value))) )

type state = {
  held : held list;  (** The resources held. *)
  pinned : (QualIdent.t * expr) list;  (** The values binds gave their variables. *)
  previous_assert : expr option;  (** The assertion right before, if any. *)
}

(** [held] without the entries that name the same resources as those [dropped]. *)
let drop_origins (held : held list) (dropped : held list) : held list =
  if List.is_empty dropped then held
  else
    let origins = Set.of_list (module Origin) (List.map dropped ~f:(fun h -> h.origin)) in
    List.filter held ~f:(fun h -> not (Set.mem origins h.origin))

(** Whether both are resources of the same predicate, or both fields. *)
let same_constructor (atom : expr) (atom' : expr) : bool =
  match (atom, atom') with
  | App (c, _, _), App (c', _, _) -> Expr.equal_constr c c'
  | _ -> false

(** Whether a guard of [h] negates one of [h']. *)
let exclusive ~normalize (h : held) (h' : held) : bool =
  let literals g = normalize_conditions [ normalize g ] in
  let negates g g' =
    match (literals g, literals (Expr.mk_not g')) with
    | Some [ l ], Some [ l' ] -> Expr.alpha_equal l l'
    | _ -> false
  in
  List.exists h.guards ~f:(fun g -> List.exists h'.guards ~f:(negates g))

(** The resources [held] where [test] holds: without the guards it implies, and without
    the resources whose guards it contradicts. *)
let narrow_held ~normalize (test : expr) (held : held list) : held list =
  let test = normalize test in
  let contradicts h =
    Option.is_none (normalize_conditions (test :: List.map h.guards ~f:normalize))
  in
  let held = drop_origins held (List.filter held ~f:contradicts) in
  List.map held ~f:(fun h ->
      {
        h with
        guards =
          List.filter h.guards ~f:(fun g ->
              not (conditions_imply [ test ] [ normalize g ]));
      })

(** [held] without one instance of each resource that [stmt] exhales unconditionally,
    named with the values in [pinned]. An instance exhaled under an existential ends the
    held resources that can be it, if at most one of them is held at a time. *)
let consume_held ~expand ~printers ~normalize pinned (stmt : Stmt.t) (held : held list) :
    held list =
  match stmt.stmt_desc with
  | Basic (Spec (Exhale, spec)) ->
      let named = named_by pinned in
      (* The entry the exhaled [form] names. *)
      let consume (entries : held list) (form : expr) held =
        let forms = List.map entries ~f:(fun h -> (h, named (held_form h))) in
        List.find forms ~f:(fun (_, f) -> Expr.alpha_equal f form)
        |> Option.value_map ~default:held ~f:(fun (h, _) -> drop_origins held [ h ])
      in
      let consume_bound atom bound held =
        let atom = named atom in
        let candidates =
          List.filter held ~f:(fun h ->
              List.is_empty h.quantified && same_constructor atom h.atom
              &&
              match held_witnesses ~expand ~printers atom bound (named h.atom) with
              | Some (_, conds) -> List.is_empty conds
              | None -> false)
        in
        (* The copies of an entry spell its guards differently, so any may show that it
           excludes another entry. *)
        let resources =
          List.sort_and_group candidates ~compare:(fun h h' ->
              Origin.compare h.origin h'.origin)
        in
        let excludes copies copies' =
          List.exists copies ~f:(fun h -> List.exists copies' ~f:(exclusive ~normalize h))
        in
        let rec at_most_one = function
          | [] -> true
          | copies :: rest -> List.for_all rest ~f:(excludes copies) && at_most_one rest
        in
        if at_most_one resources then drop_origins held candidates else held
      in
      List.fold (resource_atoms spec.spec_form) ~init:held
        ~f:(fun held (atom, guards, bound) ->
          if not (List.is_empty guards) then held
          else if not (List.is_empty bound) then consume_bound atom bound held
          else
            consume
              (List.filter held ~f:(fun h -> List.is_empty h.quantified))
              (named atom) held)
      |> fun held ->
      List.fold (quantified_atoms spec.spec_form) ~init:held ~f:(fun held q ->
          if
            not
              (List.is_empty q.q_guards && List.is_empty q.q_bound
             && List.is_empty q.q_inner_bound)
          then held
          else
            let form =
              held_form
                {
                  atom = q.q_atom;
                  guards = [];
                  quantified = q.q_vars;
                  inner = q.q_inner;
                  held_loc = stmt.stmt_loc;
                  origin = (stmt.stmt_loc, stmt.stmt_loc, -1);
                }
            in
            consume
              (List.filter held ~f:(fun h -> not (List.is_empty h.quantified)))
              (named form) held)
  | _ -> held

(** [pinned] without the values that [stmt] changes, and with those it pins. *)
let track_pinned pins (stmt : Stmt.t) pinned =
  let assigned = StructuredFlow.assigned_vars stmt in
  let changed (x, value) =
    List.exists assigned ~f:(fun a ->
        Ident.equal a (QualIdent.unqualify x) || Set.mem (Expr.local_vars value) a)
  in
  pins @ List.filter pinned ~f:(fun p -> not (changed p))

(** [stmt] with the witnesses of the existentials of its exhales and assertions computed.
    An exhale that matches up with the assertion right before it leaves the existentials
    no witness is computed for to the heap translation, which witnesses them from the
    assertion, rather than falling back to the values of an unfold. Existentials without a
    computed witness also fall back to the arguments of resources held before them. *)
let rewrite_stmt (stmt : Stmt.t) : Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  let* printers = Rewriter.current_printers in
  let* expand = Rewriter.current_type_expander in
  let* normalize = current_test_normalizer in
  let basic state stmt =
    (* Held instances named by the values binds pinned, such as a call's arguments. *)
    let held =
      List.map state.held ~f:(fun h ->
          let named = named_by state.pinned in
          {
            h with
            atom = named h.atom;
            guards = List.map h.guards ~f:named;
            inner = List.map h.inner ~f:named;
          })
    in
    let+ stmt', pins =
      match stmt.Stmt.stmt_desc with
      | Basic (Bind bind_desc) -> rewrite_bind ~held stmt bind_desc
      | _ ->
          let+ stmt' = rewrite_one ~follows_assert:state.previous_assert ~held stmt in
          (stmt', [])
    in
    let previous_assert =
      match stmt.Stmt.stmt_desc with
      | Basic (Spec (Assert, spec)) -> Some spec.spec_form
      | _ -> None
    in
    ( stmt',
      {
        held =
          track_held stmt
            (consume_held ~expand ~printers ~normalize state.pinned stmt state.held);
        pinned = track_pinned pins stmt state.pinned;
        previous_assert;
      } )
  in
  let analysis : state StructuredFlow.analysis =
    {
      empty = { held = []; pinned = []; previous_assert = None };
      basic;
      join =
        (fun cond after_then after_else ->
          {
            held = join_held cond.cond_test after_then.held after_else.held;
            pinned =
              List.filter after_then.pinned ~f:(fun (x, v) ->
                  List.exists after_else.pinned ~f:(fun (y, w) ->
                      QualIdent.equal x y && Expr.alpha_equal v w));
            previous_assert = None;
          });
      narrow =
        (fun test state -> { state with held = narrow_held ~normalize test state.held });
      boundary = (fun state -> { state with previous_assert = None });
    }
  in
  let+ stmt, _ = StructuredFlow.walk analysis analysis.empty stmt in
  stmt
