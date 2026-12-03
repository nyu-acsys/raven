(** Set algebra operations with a known singleton use membership and a point update. *)

open Base
open Ast

type operation = Compose | Frame | Compare

let member module_name name =
  QualIdent.append module_name (Ident.make (QualIdent.to_loc module_name) name 0)

let library_module name = member (QualIdent.from_ident Predefs.lib_ident) name
let disj_set = library_module "DisjSet"

let set_singleton =
  member (library_module "Sets") (Expr.enumeration_name "{" ~singleton:true)

let lookup name = Rewriter.resolve_and_find_opt name

let rec operation name =
  let open Rewriter.Syntax in
  let* found = lookup name in
  match found with
  | Some (resolved, ((origin, _, _) as symbol)) when QualIdent.is_qualified origin ->
      let parent = QualIdent.pop origin in
      let name = Ident.name (QualIdent.unqualify origin) in
      if QualIdent.equal parent disj_set then
        let ra = QualIdent.pop resolved in
        return
          (match name with
          | "comp" -> Some (Compose, ra)
          | "frame" -> Some (Frame, ra)
          | _ -> None)
      else if
        QualIdent.equal parent Predefs.lowering_heap_utils_mod_qual_ident
        || QualIdent.equal parent Predefs.lowering_frac_heap_utils_mod_qual_ident
      then
        let* symbol = Rewriter.Symbol.reify symbol in
        match (name, symbol) with
        | ( ("heapChunkComp" | "heapChunkFrame"),
            CallDef { call_def = FuncDef { func_body = Some (App (Var op, _, _)) }; _ } )
          ->
            operation op
        | ( "heapChunkCompare",
            CallDef
              {
                call_def =
                  FuncDef { func_body = Some (App (Var _, [ App (Var frame, _, _) ], _)) };
                _;
              } ) ->
            let+ frame = operation frame in
            Option.map frame ~f:(fun (_, ra) -> (Compare, ra))
        | _ -> return None
      else return None
  | _ -> return None

let singleton_set = function
  | Expr.App (MapUpdate, [ App (Empty, [], _); key; App (Bool true, [], _) ], _) ->
      Rewriter.return (Some key)
  | App (Var name, [ key ], _)
    when Ident.equal (QualIdent.unqualify name) (QualIdent.unqualify set_singleton) ->
      let open Rewriter.Syntax in
      let+ found = lookup name in
      Option.bind found ~f:(fun (_, (origin, _, _)) ->
          Option.some_if (QualIdent.equal origin set_singleton) key)
  | _ -> Rewriter.return None

let singleton_chunk = function
  | Expr.App (DataConstr constructor, [ set ], _)
    when String.equal (Ident.name (QualIdent.unqualify constructor)) "set" ->
      let open Rewriter.Syntax in
      let* found = lookup constructor in
      begin match found with
      | Some (_, (origin, _, _)) when QualIdent.equal origin (member disj_set "set") ->
          singleton_set set
      | _ -> return None
      end
  | _ -> Rewriter.return None

let singleton expr =
  let open Rewriter.Syntax in
  match expr with
  | Expr.App (Var name, args, _) when QualIdent.is_qualified name -> (
      let* found = lookup name in
      match found with
      | Some (_, symbol) -> (
          let* callable = Rewriter.Symbol.reify symbol in
          match callable with
          | CallDef
              {
                call_decl =
                  {
                    call_decl_kind = Func;
                    call_decl_precond = [];
                    call_decl_contract_ext = [];
                    call_decl_formals;
                    _;
                  };
                call_def = FuncDef { func_body = Some body };
              } -> (
              (* Inspect one wrapper's result without unfolding calls in its body. *)
              match List.zip call_decl_formals args with
              | Unequal_lengths -> return None
              | Ok parameters ->
                  let+ key = singleton_chunk body in
                  let subst =
                    List.fold parameters
                      ~init:(Map.empty (module QualIdent))
                      ~f:(fun map (formal, actual) ->
                        Map.set map
                          ~key:(QualIdent.from_ident formal.Type.var_name)
                          ~data:actual)
                  in
                  Option.map key ~f:(fun key -> Expr.alpha_renaming key subst))
          | _ -> return None)
      | _ -> return None)
  | _ -> singleton_chunk expr

let rewrite_operation ~loc op ra held held_key key =
  let typ = Expr.to_type held in
  let set_type = Type.mk_set loc (Expr.to_type key) in
  let constructor = member ra "set" in
  let empty = Expr.mk_app ~loc ~typ:set_type Empty [] in
  let has_key, elements =
    match held_key with
    | Some held_key ->
        ( Expr.mk_eq ~loc held_key key,
          Expr.mk_mapupdate ~loc empty held_key (Expr.mk_bool ~loc true) )
    | None ->
        let elements =
          Expr.mk_app ~loc ~typ:set_type (DataDestr (member ra "value")) [ held ]
        in
        (Expr.mk_maplookup ~loc elements key, elements)
  in
  let check =
    match op with Compose -> Expr.mk_not ~loc has_key | Frame | Compare -> has_key
  in
  let valid =
    match held_key with
    | Some _ -> check
    | None ->
        Expr.mk_and ~loc
          [ Expr.mk_app ~loc ~typ:Type.bool (DataTest constructor) [ held ]; check ]
  in
  match op with
  | Compare -> valid
  | Compose | Frame ->
      let updated =
        match (op, held_key) with
        | Frame, Some _ -> empty
        | _ ->
            Expr.mk_mapupdate ~loc elements key
              (Expr.mk_bool ~loc (Poly.equal op Compose))
      in
      Expr.mk_ite ~loc valid
        (Expr.mk_app ~loc ~typ (DataConstr constructor) [ updated ])
        (Expr.mk_app ~loc ~typ (DataConstr (member ra "top")) [])

let rec rewrite_expr expr =
  let open Rewriter.Syntax in
  match expr with
  | Expr.App (constructor, args, attr) -> (
      let* args = Rewriter.List.map args ~f:rewrite_expr in
      let original = Expr.App (constructor, args, attr) in
      match (constructor, args) with
      | Var name, [ held; supplied ]
        when List.mem
               [ "comp"; "frame"; "heapChunkComp"; "heapChunkFrame"; "heapChunkCompare" ]
               (Ident.name (QualIdent.unqualify name))
               ~equal:String.equal ->
          let* op = operation name in
          begin match op with
          | None -> return original
          | Some (op, ra) ->
              let* supplied_key = singleton supplied in
              let loc = attr.expr_loc in
              begin match supplied_key with
              | Some key ->
                  let+ held_key = singleton held in
                  rewrite_operation ~loc op ra held held_key key
              | None when Poly.equal op Compose ->
                  let+ key = singleton held in
                  Option.value_map key ~default:original
                    ~f:(rewrite_operation ~loc op ra supplied None)
              | None -> return original
              end
          end
      | _ -> return original)
  | Binder _ -> Rewriter.return expr

let rewrite_callable (callable : Callable.t) =
  let open Rewriter.Syntax in
  match callable.call_def with
  | ProcDef { proc_body = Some body } ->
      let+ body = Rewriter.Stmt.rewrite_expressions ~f:rewrite_expr body in
      { callable with call_def = ProcDef { proc_body = Some body } }
  | _ -> return callable
