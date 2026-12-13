(** Counterexamples of symbolic execution: the heap cells a failed check involves, and the
    symbolic heap as text. *)

open Base
open Ast
open Expr
open Util
open SymbolicHeap
open SymbolicPath

let counterexample_variables path =
  Map.to_alist path.store
  |> List.filter_map ~f:(fun (key, value) ->
      let name = Ident.name (QualIdent.unqualify key) in
      Option.some_if (not (String.contains name '$')) (name, value))

let counterexample_cells env ~loc ~variables ~checks ~fact path heap =
  let rec key_sources (keys, deltas) = function
    | [] -> (keys, deltas)
    | { update = Point { key; _ }; _ } :: rest -> key_sources (key :: keys, deltas) rest
    | { update = Iterated { delta; _ }; _ } :: rest ->
        key_sources (keys, Set.add deltas delta) rest
    | { update = Framed saved; _ } :: rest ->
        key_sources (key_sources (keys, deltas) saved) rest
    | { update = Version { version; replaced }; _ } :: rest ->
        key_sources (key_sources (keys, Set.add deltas version) replaced) rest
  in
  let rec checked_keys deltas keys = function
    | App (Var delta, [ key ], _) when Set.mem deltas delta ->
        checked_keys deltas (key :: keys) key
    | App (_, args, _) -> List.fold args ~init:keys ~f:(checked_keys deltas)
    | Binder _ -> keys
  in
  let families =
    List.map heap ~f:(fun entry -> entry.family)
    |> List.dedup_and_sort ~compare:Expr.compare_resource_family
  in
  List.concat_map families ~f:(fun family ->
      let resource = resolve env (resource_view family) in
      let heap = family_entries family heap in
      let keys =
        match support heap with
        | Finite keys -> keys
        | Indexed _ ->
            let local_keys =
              List.filter_map variables ~f:(fun (_, value) ->
                  Option.some_if (Type.equal resource.key_type (Expr.to_type value)) value)
            in
            let access_keys =
              List.filter_map checks ~f:(fun (check : Counterexample.resource_check) ->
                  Option.some_if
                    (Expr.equal_resource_family family check.family)
                    check.key)
            in
            let keys, deltas =
              key_sources (access_keys @ local_keys, Set.empty (module QualIdent)) heap
            in
            List.dedup_and_sort ~compare:Expr.compare (checked_keys deltas keys fact)
      in
      List.map keys ~f:(fun key : Counterexample.symbolic_cell ->
          let chunk = lookup ~equality:path.equality ~loc resource key heap in
          { family; key; chunk; is_identity = Expr.mk_eq ~loc chunk (identity resource) }))

let counterexample_expression variables =
  let names_for_printing : SourceNames.t =
    {
      ident_to_string =
        (fun id ->
          if Option.is_some id.Ident.ident_display then Ident.to_string_user id
          else Ident.to_source_string id);
    }
  in
  let _, _, _, _, _, _, _, _, _, _, _, to_string =
    Expr.make_printers_with_names ~names:names_for_printing
      ~pr_type_ext:Type.default_pr_type_ext
      ~type_ext_to_name:Type.default_type_ext_to_name
      ~expr_ext_to_string:Expr.default_expr_ext_to_string
      ~pr_expr_ext:Expr.default_pr_expr_ext
  in
  let names =
    List.fold variables
      ~init:(Map.empty (module QualIdent))
      ~f:(fun names (name, value) ->
        match value with
        | App (Var key, [], attr) when not (Map.mem names key) ->
            let local = QualIdent.from_ident (Ident.make attr.expr_loc name 0) in
            Map.set names ~key ~data:(Expr.mk_var ~typ:attr.expr_type local)
        | _ -> names)
  in
  fun expr ->
    Expr.alpha_renaming expr names
    |> to_string |> String.split_lines |> List.map ~f:String.strip
    |> String.concat ~sep:" "

let symbolic_heap_lines ~show ~title heap =
  let origin = function
    | None -> ""
    | Some expr -> " (defined at update as " ^ show expr ^ ")"
  in
  let rec entries ~depth heap =
    let heap = updates heap in
    let limit = if depth = 0 then 20 else 8 in
    let prefix = String.make (2 * (depth + 1)) ' ' in
    let show_entry { family; update } =
      let name = Counterexample.resource_name family in
      match update with
      | Point { key; value; origin = rhs; _ } ->
          [ prefix ^ name ^ "[" ^ show key ^ "] := " ^ show value ^ origin rhs ]
      | Iterated { operation; delta; definition } ->
          let key = "$key" in
          let at = name ^ "[" ^ key ^ "]" in
          let contribution = QualIdent.to_string delta ^ "(" ^ key ^ ")" in
          let update =
            prefix ^ at ^ " := "
            ^ Ident.name (QualIdent.unqualify operation)
            ^ "(" ^ at ^ ", " ^ contribution ^ ") for each key"
          in
          let definition =
            Option.map definition ~f:(fun (vd, body) ->
                let local = QualIdent.from_ident (Ident.make vd.var_loc key 0) in
                let subst =
                  Map.singleton
                    (module QualIdent)
                    (QualIdent.from_ident vd.var_name)
                    (Expr.mk_var ~typ:vd.var_type local)
                in
                prefix ^ "  " ^ contribution ^ " at update = "
                ^ show (Expr.alpha_renaming body subst))
          in
          update :: Option.to_list definition
      | Framed saved ->
          let frame =
            prefix ^ name ^ "[k] := frame(" ^ name ^ "[k], saved[k]) for each key k"
          in
          if depth = 0 then
            frame :: entries ~depth:(depth + 1) (family_entries family saved)
          else [ frame; prefix ^ "  Nested saved heap omitted" ]
      | Version { version; _ } ->
          [
            prefix ^ name ^ "[k] := " ^ QualIdent.to_string version ^ "(k) for each key k";
          ]
    in
    match heap with
    | [] -> [ prefix ^ "empty" ]
    | _ ->
        let omitted =
          if List.length heap > limit then [ prefix ^ "Earlier updates omitted" ] else []
        in
        omitted @ List.concat_map (List.rev (List.take heap limit)) ~f:show_entry
  in
  title :: entries ~depth:0 heap

let symbolic_resource_check ~show (check : Counterexample.resource_check) =
  let cell = Counterexample.resource_name check.family ^ "[" ^ show check.key ^ "]" in
  [
    cell ^ " available = " ^ show check.held;
    cell ^ " requested = " ^ show check.requested;
  ]
