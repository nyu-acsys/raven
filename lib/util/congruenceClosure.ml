open Base

type id = int
type relation = Equal | Distinct | Unknown

module Signature = Comparator.Derived (struct
  type 'a t = 'a * int list [@@deriving compare, sexp_of]
end)

type class_info = { size : int; uses : Set.M(Int).t; distinct : Set.M(Int).t }
type node = Root of class_info | Parent of id

type ('symbol, 'cmp) t = {
  nodes : node Map.M(Int).t;
  applications : ('symbol * id list) Map.M(Int).t;
  signatures : ('symbol * id list, id, 'cmp Signature.comparator_witness) Map.t;
}

let empty comparator =
  {
    nodes = Map.empty (module Int);
    applications = Map.empty (module Int);
    signatures = Map.Using_comparator.empty ~comparator:(Signature.comparator comparator);
  }

let rec root t id =
  match Map.find_exn t.nodes id with
  | Root info -> (id, info)
  | Parent parent -> root t parent

let representative t id = fst (root t id)
let signature t (head, args) = (head, List.map args ~f:(representative t))
let lookup t head args = Map.find t.signatures (signature t (head, args))

let intern t head args =
  let representatives = List.map args ~f:(representative t) in
  let key = (head, representatives) in
  match Map.find t.signatures key with
  | Some id -> (t, id)
  | None ->
      let id = Map.length t.nodes in
      let nodes =
        List.fold representatives ~init:t.nodes ~f:(fun nodes arg ->
            let rep, info = root { t with nodes } arg in
            Map.set nodes ~key:rep ~data:(Root { info with uses = Set.add info.uses id }))
      in
      let info =
        { size = 1; uses = Set.empty (module Int); distinct = Set.empty (module Int) }
      in
      ( {
          nodes = Map.set nodes ~key:id ~data:(Root info);
          applications = Map.set t.applications ~key:id ~data:(head, args);
          signatures = Map.set t.signatures ~key ~data:id;
        },
        id )

let relate t a b =
  let a, info = root t a in
  let b = representative t b in
  if Int.equal a b then Equal else if Set.mem info.distinct b then Distinct else Unknown

let has_disequality t id =
  let _, info = root t id in
  not (Set.is_empty info.distinct)

let separate t a b =
  let a, left = root t a and b, right = root t b in
  if Int.equal a b || Set.mem left.distinct b then t
  else
    let nodes =
      Map.set t.nodes ~key:a ~data:(Root { left with distinct = Set.add left.distinct b })
    in
    let nodes =
      Map.set nodes ~key:b ~data:(Root { right with distinct = Set.add right.distinct a })
    in
    { t with nodes }

let merge t pending (keep, kept) (drop, dropped) =
  let uses = Set.union kept.uses dropped.uses in
  let distinct = Set.union kept.distinct dropped.distinct in
  let distinct = Set.remove (Set.remove distinct keep) drop in
  let info = { size = kept.size + dropped.size; uses; distinct } in
  let nodes = Map.set t.nodes ~key:keep ~data:(Root info) in
  let nodes = Map.set nodes ~key:drop ~data:(Parent keep) in
  let nodes =
    Set.fold dropped.distinct ~init:nodes ~f:(fun nodes neighbor ->
        if Int.equal neighbor keep then nodes
        else
          let _, info = root t neighbor in
          let distinct = Set.add (Set.remove info.distinct drop) keep in
          Map.set nodes ~key:neighbor ~data:(Root { info with distinct }))
  in
  (* Every old signature containing the losing root is visited through its use list. *)
  let affected =
    Set.to_list dropped.uses
    |> List.map ~f:(fun id -> (id, Map.find_exn t.applications id))
  in
  let signatures =
    List.fold affected ~init:t.signatures ~f:(fun signatures (_, application) ->
        Map.remove signatures (signature t application))
  in
  let t = { t with nodes; signatures } in
  List.fold affected ~init:(t, pending) ~f:(fun (t, pending) (id, application) ->
      let key = signature t application in
      match Map.find t.signatures key with
      | Some other -> (t, (id, other) :: pending)
      | None -> ({ t with signatures = Map.set t.signatures ~key ~data:id }, pending))

let equate t a b =
  let rec close t = function
    | [] -> t
    | (a, b) :: pending ->
        let ((a, left) as left_root) = root t a
        and ((b, right) as right_root) = root t b in
        if Int.equal a b then close t pending
        else
          let keep, drop =
            if left.size >= right.size then (left_root, right_root)
            else (right_root, left_root)
          in
          let t, pending = merge t pending keep drop in
          close t pending
  in
  close t [ (a, b) ]
