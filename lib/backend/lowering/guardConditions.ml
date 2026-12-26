(** Conditions under which resources are held and values apply, compared syntactically. *)

open Base
open Ast
open Ast.Expr

type conditions = Expr.t list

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
