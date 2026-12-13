(** A unary inverse for positive assumptions of guarded array injectivity. *)

open Base
open Ast
open Expr
open SmtLibAst

let rec conjuncts acc = function
  | App (And, parts, _) -> List.fold parts ~init:acc ~f:conjuncts
  | App (Bool true, [], _) -> acc
  | expr -> expr :: acc

let rec premises acc = function
  | App (Impl, [ condition; body ], _) -> premises (conjuncts acc condition) body
  | body -> (List.rev acc, body)

let rec same_term left right =
  Type.equal (to_type left) (to_type right)
  &&
  match (left, right) with
  | App (head, args, _), App (other, more, _) -> (
      equal_constr head other
      &&
      match List.for_all2 args more ~f:same_term with
      | Ok same -> same
      | Unequal_lengths -> false)
  | _ -> false

let same_pair a b left right =
  (same_term a left && same_term b right) || (same_term a right && same_term b left)

let match_fact = function
  | Binder (Forall, [ i; j ], [], body, attr)
    when Type.equal i.var_type Type.int
         && Type.equal j.var_type Type.int
         && not (Ident.equal i.var_name j.var_name) ->
      let index = from_var_decl i and other = from_var_decl j in
      let conditions, goal = premises [] body in
      let lookup_pair = function
        | App
            ( Eq,
              [
                (App (MapLookUp, [ (App (Var _, [], _) as a); x ], _) as left);
                (App (MapLookUp, [ b; y ], _) as right);
              ],
              _ )
          when same_term a b && same_pair index other x y
               && Type.equal (to_type left) (to_type right)
               && not (same_term a index || same_term a other) ->
            Some (if same_term index x then left else right)
        | _ -> None
      in
      begin match goal with
      | App (Eq, [ left; right ], _) when same_pair index other left right -> (
          let reads, guards =
            List.partition_map conditions ~f:(fun condition ->
                match lookup_pair condition with
                | Some read -> First read
                | None -> Second condition)
          in
          let i_name = QualIdent.from_ident i.var_name in
          let j_name = QualIdent.from_ident j.var_name in
          let left, right, mixed =
            List.fold guards ~init:([], [], false) ~f:(fun (left, right, mixed) guard ->
                let names = symbols guard in
                match (Set.mem names i_name, Set.mem names j_name) with
                | true, false -> (guard :: left, right, mixed)
                | false, true -> (left, guard :: right, mixed)
                | _ -> (left, right, true))
          in
          let rename = Map.singleton (module QualIdent) i_name other in
          match reads with
          | [ read ]
            when (not mixed)
                 && (not (List.is_empty left))
                 && List.length left = List.length right
                 && List.for_all left ~f:(fun a ->
                     List.exists right ~f:(same_term (alpha_renaming a rename)))
                 && List.for_all right ~f:(fun b ->
                     List.exists left ~f:(fun a -> same_term (alpha_renaming a rename) b))
            ->
              let loc = attr.expr_loc in
              Some (i, read, mk_and ~loc (List.rev left))
          | _ -> None)
      | _ -> None
      end
  | _ -> None

let encode (index_decl, read, guard) =
  let loc = to_loc read in
  let fresh name = QualIdent.from_ident (Ident.fresh_shared loc name) in
  let sort = fresh "$injectivity_sort" in
  let ctor = fresh "$injectivity_tuple" in
  let key = fresh "$injectivity_key" in
  let inverse = fresh "$injectivity_inverse" in
  let element = to_type read in
  let key_type = Type.mk_var sort in
  let index = from_var_decl index_decl in
  let tagged =
    mk_app ~loc ~typ:key_type (DataConstr ctor)
      [ guard; read; mk_ite ~loc guard (mk_int ~loc 0) index ]
  in
  let key_at = mk_app ~loc ~typ:key_type (Var key) [ index ] in
  let index_at = mk_app ~loc ~typ:Type.int (Var inverse) [ key_at ] in
  let forall pattern left right =
    mk_binder ~loc ~trigs:[ [ pattern ] ] Forall [ index_decl ] (mk_eq ~loc left right)
  in
  let declarations =
    [
      mk_declare_datatype
        ( sort,
          [],
          [
            ( ctor,
              [
                (fresh "$injectivity_in_domain", Type.bool);
                (fresh "$injectivity_value", element);
                (fresh "$injectivity_index", Type.int);
              ] );
          ] );
      mk_declare_fun key [ Type.int ] key_type;
      mk_declare_fun inverse [ key_type ] Type.int;
    ]
  in
  (* The tag separates in-domain keys from the rest, where the index itself makes the
     key injective. A fresh inverse exists exactly when the assumed fact holds. *)
  (declarations, mk_and ~loc [ forall key_at key_at tagged; forall read index_at index ])

(* Rewrite in positive positions outside binders, so each fact can have its own
   witnesses. The caller asserts the result in the original branch and cut epoch. *)
let rewrite ~declare expr =
  let rec visit = function
    | App (And, parts, attr) -> App (And, List.map parts ~f:visit, attr)
    | App (Impl, [ guard; body ], attr) -> App (Impl, [ guard; visit body ], attr)
    | fact -> (
        match match_fact fact with
        | None -> fact
        | Some injectivity ->
            let declarations, formula = encode injectivity in
            List.iter declarations ~f:declare;
            formula)
  in
  visit expr
