open Base
open Ast
open Util

module Symbol = struct
  type t = Expr.constr * Type.t [@@deriving compare]

  let sexp_of_t _ = Sexp.Atom "<application>"

  include Comparator.Make (struct
    type nonrec t = t

    let compare = compare
    let sexp_of_t = sexp_of_t
  end)
end

type t = (Symbol.t, Symbol.comparator_witness) CongruenceClosure.t
type fact = Equality of expr * expr | Disequality of expr * expr

let empty = CongruenceClosure.empty Symbol.comparator

(* A symbol records the result sort as well as the head; its arguments have their own
   sorted symbols. Binders and resource expressions remain outside the closure. *)
let application = function
  | Expr.App ((ExprExt _ | Read | ResourceView _ | Own | AUPred _ | AUPredCommit _), _, _)
  | Binder _ ->
      None
  | App (head, args, attr) -> Some ((head, attr.expr_type), args)

let rec lookup t expr =
  let open Util.Option.Syntax in
  let* head, args = application expr in
  let* args = Option.all (List.map args ~f:(lookup t)) in
  CongruenceClosure.lookup t head args

let rec intern t expr =
  let open Util.Option.Syntax in
  let* head, args = application expr in
  let rec arguments t acc = function
    | [] -> Some (CongruenceClosure.intern t head (List.rev acc))
    | arg :: rest ->
        let* t, id = intern t arg in
        arguments t (id :: acc) rest
  in
  arguments t [] args

let add t fact =
  let left, right, learn =
    match fact with
    | Equality (left, right) -> (left, right, CongruenceClosure.equate)
    | Disequality (left, right) -> (left, right, CongruenceClosure.separate)
  in
  let updated =
    let open Util.Option.Syntax in
    let* t, left = intern t left in
    let+ t, right = intern t right in
    learn t left right
  in
  Option.value updated ~default:t

let definition left right = Equality (left, right)

let facts ?(normalize = Fn.id) expr =
  let pair acc ~make left right =
    if Type.equal (Expr.to_type left) (Expr.to_type right) then
      make (normalize left, normalize right) :: acc
    else acc
  in
  let rec collect acc = function
    | Expr.App (Eq, [ left; right ], _) ->
        pair acc ~make:(fun (left, right) -> Equality (left, right)) left right
    | App (Not, [ App (Eq, [ left; right ], _) ], _) ->
        pair acc ~make:(fun (left, right) -> Disequality (left, right)) left right
    | App (And, facts, _) -> List.fold facts ~init:acc ~f:collect
    | App (Impl, [ App (Bool true, [], _); fact ], _)
    | App (Not, [ App (Not, [ fact ], _) ], _) ->
        collect acc fact
    | _ -> acc
  in
  List.rev (collect [] expr)

let rec relate t left right : CongruenceClosure.relation =
  match (lookup t left, lookup t right) with
  | Some left, Some right -> CongruenceClosure.relate t left right
  | _ -> (
      (* A query need not add nodes just to compare congruent applications. *)
      match (application left, application right) with
      | Some (left_head, left), Some (right_head, right)
        when Symbol.compare left_head right_head = 0 -> (
          match
            List.for_all2 left right ~f:(fun a b ->
                match relate t a b with Equal -> true | _ -> false)
          with
          | Ok true -> Equal
          | Ok false | Unequal_lengths -> Unknown)
      | _ -> Unknown)

let equal t left right = match relate t left right with Equal -> true | _ -> false
let distinct t left right = match relate t left right with Distinct -> true | _ -> false

let constrained t expr =
  Option.exists (lookup t expr) ~f:(CongruenceClosure.has_disequality t)
