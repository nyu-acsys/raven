open Base
open Ast
open Util
open Smt

(* A marker is an identity function. The term itself, via congruence, licenses
   one step of a limited call. No trigger matches on a bare constructor. *)
type rule = {
  formals : Type.var_decl list;
  measured : (int * Type.var_decl) list;
  limited : expr;
  body : expr;
}

type macros = (Callable.call_decl * expr) qual_ident_map

type registry = {
  rules : rule qual_ident_map;
  constructors : macros;
  definitions : macros;
}

let empty =
  {
    rules = Map.empty (module QualIdent);
    constructors = Map.empty (module QualIdent);
    definitions = Map.empty (module QualIdent);
  }

let register registry name decl limited body =
  let measures =
    Ext.DecreasesExtInstance.find_decreases_measure decl |> Option.value ~default:[]
  in
  let variables =
    Set.union_list
      (module Ident)
      (List.map measures ~f:(fun spec -> Expr.local_vars spec.Stmt.spec_form))
  in
  let formals = decl.call_decl_formals in
  let measured =
    List.filter_mapi formals ~f:(fun i v ->
        Option.some_if (Set.mem variables v.Type.var_name) (i, v))
  in
  match measured with
  | [] -> registry
  | _ ->
      let rule = { formals; measured; limited; body } in
      { registry with rules = Map.set registry.rules ~key:name ~data:rule }

let register_definition registry name decl body =
  {
    registry with
    definitions = Map.set registry.definitions ~key:name ~data:(decl, body);
  }

(* Inline singleton literals are constructor applications after macro expansion. *)
let register_macro registry name decl = function
  | Expr.App (DataConstr _, _, _) as body ->
      {
        registry with
        constructors = Map.set registry.constructors ~key:name ~data:(decl, body);
      }
  | _ -> registry

type t = {
  markers : (Type.t, QualIdent.t, Type.comparator_witness) Map.t;
  rules : rule qual_ident_map;
  constructors : macros;
  limited_rules : rule qual_ident_map;
  definitions : macros;
}

let sort = function Type.App (Data (id, _), _, _) -> Type.mk_var id | tp -> tp

let marker markers e =
  let typ = sort (Expr.to_type e) in
  Option.map (Map.find markers typ) ~f:(fun id -> Expr.mk_app ~typ (Var id) [ e ])

let constructor constructors = function
  | Expr.DataConstr _ -> true
  | Var id -> Map.mem constructors id
  | _ -> false

let declare session ~key:typ ~data:id =
  let module Session = SmtSolver.SmtSession in
  Session.write session (SmtLibAst.mk_declare_fun id [ typ ] typ);
  let x = Type.mk_var_decl (Ident.make Loc.dummy "$x" 0) typ in
  let v = Expr.from_var_decl x in
  let term = Expr.mk_app ~typ (Var id) [ v ] in
  Session.assert_expr session
    (Expr.mk_binder Forall [ x ] ~trigs:[ [ term ] ] (Expr.mk_eq term v))

(* Propagate through integer arithmetic only when every variable is marked.
   In particular, a literal exponent does not make its base literal. *)
let rec integer ~known = function
  | Expr.App (Int _, [], _) -> true
  | App (Var name, [], _) -> known name
  | App ((Plus | Minus | Mult | Uminus), args, _) -> List.for_all args ~f:(integer ~known)
  | _ -> false

let seed_term session active e =
  Option.iter (marker active.markers e) ~f:(fun term ->
      SmtSolver.SmtSession.assert_expr session (Expr.mk_eq term e))

let assume_equation session active rule =
  let mark e = Option.value (marker active.markers e) ~default:e in
  let measured name =
    List.exists rule.measured ~f:(fun (_, v) ->
        QualIdent.equal (QualIdent.from_ident v.Type.var_name) name)
  in
  let rec propagate = function
    | Expr.Binder _ as e -> e
    | App (DataConstr _, [], _) as e ->
        (* Constants such as nil are already ground, even when a call like
           length(singleton(x)) hides them from the caller. *)
        seed_term session active e;
        e
    | App (op, args, attr) ->
        let callee =
          match op with Var f -> Map.find active.limited_rules f | _ -> None
        in
        let argument i arg =
          match callee with
          | Some callee
            when List.Assoc.mem callee.measured i ~equal:Int.equal
                 && integer ~known:measured arg ->
              mark arg
          | _ -> propagate arg
        in
        let e = Expr.App (op, List.mapi args ~f:argument, attr) in
        if constructor active.constructors op then mark e else e
  in
  let terms = List.map rule.measured ~f:(fun (_, v) -> mark (Expr.from_var_decl v)) in
  let trigs = [ rule.limited :: terms ] in
  SmtSolver.SmtSession.assert_expr session
    (Expr.mk_binder Forall rule.formals ~trigs
       (Expr.mk_eq rule.limited (propagate rule.body)))

(* Visit literal terms without descending into local quantifiers. Definitions are
   expanded only when inspecting an explicit application in a proof term. *)
let fold_literals ?(definition = fun _ -> None) active ~f init expr =
  let literal acc e = if integer ~known:(Fn.const false) e then f acc e else acc in
  let rec visit acc = function
    | Expr.Binder _ -> acc
    | App (Var name, args, _) when Map.mem active.constructors name ->
        let decl, body = Map.find_exn active.constructors name in
        Option.value_map
          (Rewriter.instantiate_func_body decl body args)
          ~default:acc ~f:(visit acc)
    | App (op, args, _) as e -> (
        let acc = List.fold args ~init:acc ~f:visit in
        match (op, args) with
        | DataConstr _, _ -> f acc e
        | Eq, [ App (Var _, [], _); rhs ] -> literal acc rhs
        | Var name, _ ->
            let acc =
              Option.value_map (Map.find active.rules name) ~default:acc ~f:(fun rule ->
                  List.fold rule.measured ~init:acc ~f:(fun acc (i, _) ->
                      Option.value_map (List.nth args i) ~default:acc ~f:(literal acc)))
            in
            Option.value_map (definition name) ~default:acc ~f:(fun (decl, body) ->
                Option.value_map
                  (Rewriter.instantiate_func_body decl body args)
                  ~default:acc ~f:(visit acc))
        | _ -> acc)
  in
  visit init expr

(* Only expand definitions that can expose a marker, either directly or through a
   nonrecursive call. This avoids expanding unrelated bodies at every proof step. *)
let relevant_definitions active definitions =
  let module Graph = Dependencies.Graph in
  let roots, callers =
    Map.fold definitions
      ~init:(Set.empty (module QualIdent), Graph.empty)
      ~f:(fun ~key:name ~data:(_, body) (roots, callers) ->
        let has_literal =
          fold_literals active
            ~f:(fun found e -> found || Option.is_some (marker active.markers e))
            false body
        in
        let roots = if has_literal then Set.add roots name else roots in
        let callers =
          Set.fold (Expr.symbols body) ~init:callers ~f:(fun graph callee ->
              if Map.mem definitions callee then Graph.add_edge graph callee name
              else graph)
        in
        (roots, callers))
  in
  let relevant = Graph.reachable callers roots in
  Map.filter_keys definitions ~f:(Set.mem relevant)

(* Install only equations whose symbols the procedure's solver replays. *)
let start ~opaque session (registry : registry) covered =
  let rules = Map.filter_keys registry.rules ~f:(Set.mem covered) in
  if Map.is_empty rules then None
  else
    let markers =
      Map.fold rules
        ~init:(Map.empty (module Type))
        ~f:(fun ~key:_ ~data:rule acc ->
          List.fold rule.measured ~init:acc ~f:(fun m (_, v) ->
              let key = sort v.Type.var_type in
              if Map.mem m key then m
              else
                Map.set m ~key
                  ~data:
                    (QualIdent.from_ident (Ident.make Loc.dummy "$Lit" (Map.length m)))))
    in
    let limited_rules =
      Map.of_alist_exn
        (module QualIdent)
        (List.map (Map.data rules) ~f:(fun rule ->
             (Expr.to_qual_ident rule.limited, rule)))
    in
    let definitions = Map.filter_keys registry.definitions ~f:(Set.mem covered) in
    let active =
      { markers; rules; limited_rules; constructors = registry.constructors; definitions }
    in
    Map.iteri markers ~f:(declare session);
    Map.iteri rules ~f:(fun ~key ~data ->
        if not (opaque key) then assume_equation session active data);
    Some { active with definitions = relevant_definitions active definitions }

let reveal session active name =
  Option.iter (Map.find active.rules name) ~f:(assume_equation session active)

(* Inspect literals hidden in explicit nonrecursive calls, without installing a
   quantified marker axiom that could license solver-generated recursive calls. *)
let seed ~visible session active expr =
  let definition name = if visible name then Map.find active.definitions name else None in
  fold_literals ~definition active ~f:(fun () e -> seed_term session active e) () expr
