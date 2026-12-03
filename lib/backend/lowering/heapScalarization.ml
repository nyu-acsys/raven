(** Heap scalarization: a procedure's reads and writes of heap entries whose keys it can
    tell apart, rewritten to scalar chunk variables, so that the SMT encoding needs fewer
    array stores and selects.

    Walking the SSA body in order, the pass tracks what it knows about reference keys:
    equalities from definitions and facts, and disequalities from facts. These include the
    disjointness that heap translation assumes after two exclusive inhales. A written heap
    is represented either as a store over an earlier heap, whose entry at the key is a
    scalar chunk, or as a finite support: cells at keys that are pairwise distinct, with
    the identity everywhere else. Reads through either become the chunks, or conditionals
    over them where keys are not told apart. Each chunk is defined by an assumption equal
    to the value it stands for, so every rewrite preserves the meaning of the program.
    What is learned in a branch is dropped at the join, except supports that both arms
    define, and a cut retires everything but the SSA values. Definitions that no remaining
    statement needs are pruned at the end. *)

open Base
open Ast

type reference = Null | Local of qual_ident | Term of expr

let reference expr =
  match expr with
  | Expr.App (Null, [], _) -> Some Null
  | App (Var name, [], _)
    when QualIdent.is_local name
         && Type.equal (Type.set_ghost false (Expr.to_type expr)) Type.ref ->
      Some (Local name)
  | _ -> None

let key expr =
  match expr with
  | Expr.App (Null, [], _) -> Some Null
  | App (Var name, [], _) when QualIdent.is_local name -> Some (Local name)
  | App _ -> Some (Term expr)
  | Binder _ -> None

let equal_ref left right =
  match (left, right) with
  | Null, Null -> true
  | Local left, Local right -> QualIdent.equal left right
  | Term left, Term right ->
      Type.equal (Expr.to_type left) (Expr.to_type right) && Expr.alpha_equal left right
  | _ -> false

type store = { heap : expr; key : reference; guard : expr; slot : expr }
type cell = { address : expr; address_key : reference; chunk : expr }

(* The cells are pairwise distinct. Every other entry is the identity. *)
type support = { empty_heap : expr; identity : expr; cells : cell list }

type state = {
  pointwise : bool;
  values : expr qual_ident_map;
  aliases : reference qual_ident_map;
  distinct : (reference * reference) list;
  stores : store qual_ident_map;
  supports : support qual_ident_map;
  prunable : QualIdentSet.t;
      (** The variables this pass defines or rewrites, whose definitions go if unused. *)
}

let empty ~pointwise =
  {
    pointwise;
    values = Map.empty (module QualIdent);
    aliases = Map.empty (module QualIdent);
    distinct = [];
    stores = Map.empty (module QualIdent);
    supports = Map.empty (module QualIdent);
    prunable = Set.empty (module QualIdent);
  }

(* SSA definitions are recorded in normal form when they become available. *)
let rec normalize_key state expr =
  match expr with
  | Expr.App (Var name, [], _) -> Map.find state.values name |> Option.value ~default:expr
  | App (TupleLookUp, [ tuple; (App (Int index, [], _) as position) ], attr) ->
      let tuple = normalize_key state tuple in
      let fallback = Expr.App (TupleLookUp, [ tuple; position ], attr) in
      begin match tuple with
      | App (Tuple, components, _) ->
          Option.bind (Int64.to_int index) ~f:(List.nth components)
          |> Option.value ~default:fallback
      | _ -> fallback
      end
  | App (constr, args, attr) -> App (constr, List.map args ~f:(normalize_key state), attr)
  | Binder _ -> expr

let note_value state name rhs =
  match rhs with
  | Expr.App (Var _, [], _) | App ((Tuple | TupleLookUp), _, _) ->
      let value = normalize_key state rhs in
      { state with values = Map.set state.values ~key:name ~data:value }
  | _ -> state

let rec representative state = function
  | (Null | Term _) as key -> key
  | Local name as key -> (
      match Map.find state.aliases name with
      | Some other -> representative state other
      | None -> key)

let equal state left right =
  equal_ref (representative state left) (representative state right)

let distinct state left right =
  List.exists state.distinct ~f:(fun (a, b) ->
      (equal state left a && equal state right b)
      || (equal state left b && equal state right a))

let learn_equality state left right =
  let left = representative state left and right = representative state right in
  if equal_ref left right then state
  else
    match (left, right) with
    | Local name, key | key, Local name ->
        { state with aliases = Map.set state.aliases ~key:name ~data:key }
    | (Null | Term _), (Null | Term _) -> state

let tracks_key_type = function
  | Type.App ((Ref | AtomicToken _), [], _) -> true
  | _ -> false

let learn_pair state left right ~f =
  let typ = Expr.to_type left in
  if tracks_key_type typ && Type.equal typ (Expr.to_type right) then
    match (key (normalize_key state left), key (normalize_key state right)) with
    | Some left, Some right -> f state left right
    | _ -> state
  else state

(* Whether some fact tells [key] apart from another key. *)
let constrained state key =
  List.exists state.distinct ~f:(fun (a, b) -> equal state a key || equal state b key)

let learn_distinct state left right =
  if equal state left right || distinct state left right then state
  else { state with distinct = (left, right) :: state.distinct }

let rec learn_fact state = function
  | Expr.App (Eq, [ left; right ], _) -> learn_pair state left right ~f:learn_equality
  | App (Not, [ App (Eq, [ left; right ], _) ], _) ->
      learn_pair state left right ~f:learn_distinct
  | App (And, facts, _) -> List.fold facts ~init:state ~f:learn_fact
  | App (Impl, [ App (Bool true, [], _); fact ], _)
  | App (Not, [ App (Not, [ fact ], _) ], _) ->
      learn_fact state fact
  | _ -> state

let lookup map = function Expr.App (Var heap, [], _) -> Map.find map heap | _ -> None
let is_heap name = QualIdent.is_local name && HeapNames.is_heap (QualIdent.unqualify name)

let is_snapshot name =
  QualIdent.is_local name && ProgUtils.is_abort_frame (QualIdent.unqualify name)

let heap_utils_member name member =
  QualIdent.append (QualIdent.pop name) (Ident.make (QualIdent.to_loc name) member 0)

let is_heap_utils name member =
  String.equal (Ident.name (QualIdent.unqualify name)) member
  && Option.exists (List.last (QualIdent.path name)) ~f:ProgUtils.is_heap_utils_module

let empty_support expr =
  match expr with
  | Expr.Binder (Compr, [ index ], [], (App (Var id, [], _) as identity), _)
    when is_heap_utils id "id"
         && not (QualIdent.equal id (QualIdent.from_ident index.var_name)) ->
      Some { empty_heap = expr; identity; cells = [] }
  | _ -> None

let uses_identity name support =
  match support.identity with
  | Expr.App (Var id, [], _) -> QualIdent.equal id (heap_utils_member name "id")
  | _ -> false

let lookup_cell state cells address_key =
  List.find cells ~f:(fun cell -> equal state cell.address_key address_key)

let chunk_at state support address_key =
  Option.value_map (lookup_cell state support.cells address_key) ~default:support.identity
    ~f:(fun cell -> cell.chunk)

let select_supported state ~loc support index index_key =
  match lookup_cell state support.cells index_key with
  | Some cell -> cell.chunk
  | None ->
      List.fold_right support.cells ~init:support.identity ~f:(fun cell fallback ->
          if distinct state cell.address_key index_key then fallback
          else Expr.mk_ite ~loc (Expr.mk_eq ~loc index cell.address) cell.chunk fallback)

(* An unresolved alias leaves a read of the exact array version where the lookup stopped. *)
let rec select state ~loc heap index index_key =
  match lookup state.supports heap with
  | Some support -> select_supported state ~loc support index index_key
  | None -> (
      match lookup state.stores heap with
      | Some { heap; key = written; guard; slot } when equal state written index_key -> (
          match guard with
          | Expr.App (Bool true, [], _) -> slot
          | _ -> Expr.mk_ite ~loc guard slot (select state ~loc heap index index_key))
      | Some { heap; key = written; _ } when distinct state written index_key ->
          select state ~loc heap index index_key
      | _ -> Expr.mk_maplookup ~loc heap index)

let rec rewrite_expr state expr =
  if Map.is_empty state.stores && Map.is_empty state.supports then expr
  else
    match expr with
    | Expr.App (MapLookUp, [ heap; index ], attr) -> (
        let index = rewrite_expr state index in
        let index_key =
          if
            Option.is_some (lookup state.supports heap)
            || Option.is_some (lookup state.stores heap)
          then key (normalize_key state index)
          else None
        in
        match index_key with
        | Some index_key -> select state ~loc:attr.expr_loc heap index index_key
        | None -> Expr.App (MapLookUp, [ heap; index ], attr))
    | App (Var valid, [ heap ], attr) when is_heap_utils valid "valid" -> (
        match lookup state.supports heap with
        | Some support when uses_identity valid support ->
            let checks =
              List.map support.cells ~f:(fun cell ->
                  Expr.mk_app ~loc:attr.expr_loc ~typ:Type.bool
                    (Var (heap_utils_member valid "heapChunkValid"))
                    [ cell.chunk ])
            in
            Expr.mk_and ~loc:attr.expr_loc checks
        | _ -> App (Var valid, [ rewrite_expr state heap ], attr))
    | App (constr, args, attr) -> App (constr, List.map args ~f:(rewrite_expr state), attr)
    | Binder _ as expr -> expr

(* An assumption defines a heap or a scalar chunk, both of which [HeapNames.is_heap]
   covers, and which a cut retires. *)
let definition (stmt : Stmt.t) =
  match stmt.stmt_desc with
  | Basic (Assign { assign_lhs = [ lhs ]; assign_rhs; _ }) -> Some (lhs, assign_rhs)
  | Basic (Spec (Assume, { spec_form = App (Eq, [ App (Var lhs, [], _); rhs ], _); _ }))
    when is_heap lhs ->
      Some (lhs, rhs)
  | _ -> None

let point_update ~loc = function
  | Expr.App (MapUpdate, [ heap; key; value ], _) ->
      Some (heap, key, value, Expr.mk_bool ~loc true)
  | App (Ite, [ guard; App (MapUpdate, [ heap; key; value ], _); other ], _)
    when Expr.alpha_equal heap other ->
      Some (heap, key, value, guard)
  | _ -> None

let replace_rhs (stmt : Stmt.t) rhs =
  match stmt.stmt_desc with
  | Basic (Assign assign) ->
      { stmt with stmt_desc = Basic (Assign { assign with assign_rhs = rhs }) }
  | Basic (Spec (Assume, ({ spec_form = App (Eq, [ lhs; _ ], attr); _ } as spec))) ->
      {
        stmt with
        stmt_desc =
          Basic (Spec (Assume, { spec with spec_form = App (Eq, [ lhs; rhs ], attr) }));
      }
  | _ -> stmt

let track_prunable state name = { state with prunable = Set.add state.prunable name }

let track_support state name support =
  let state = track_prunable state name in
  { state with supports = Map.set state.supports ~key:name ~data:support }

let scalar ~loc state value =
  let open Rewriter.Syntax in
  let decl =
    Type.mk_var_decl ~loc
      (Ident.fresh loc HeapNames.scalar_chunk_name)
      (Expr.to_type value)
  in
  let+ () =
    Rewriter.introduce_symbol
      (Module.VarDef { var_decl = decl; var_init = None; var_is_free = NotFree })
  in
  let slot = Expr.from_var_decl decl in
  let definition = Stmt.mk_assume_expr ~loc (Expr.mk_eq ~loc slot value) in
  (definition, slot, track_prunable state (QualIdent.from_ident decl.var_name))

let materialize ~loc { empty_heap; cells; _ } =
  List.fold cells ~init:empty_heap ~f:(fun heap cell ->
      Expr.mk_mapupdate ~loc heap cell.address cell.chunk)

let union_cells state left right =
  let right_only =
    List.filter right ~f:(fun cell ->
        Option.is_none (lookup_cell state left cell.address_key))
  in
  let cells = left @ right_only in
  let rec pairwise_distinct = function
    | [] -> true
    | cell :: rest ->
        List.for_all rest ~f:(fun other ->
            distinct state cell.address_key other.address_key)
        && pairwise_distinct rest
  in
  Option.some_if (pairwise_distinct cells) cells

let update_cell state support address address_key =
  match lookup_cell state support.cells address_key with
  | Some cell -> Some (cell, support.cells)
  | None ->
      if
        List.for_all support.cells ~f:(fun cell ->
            distinct state cell.address_key address_key)
      then
        let cell = { address; address_key; chunk = support.identity } in
        Some (cell, support.cells @ [ cell ])
      else None

let frame_support state lhs rhs frame =
  (* Outside the union, idValid and frameId give frame(id, id) = id. *)
  match (lookup state.supports lhs, lookup state.supports rhs) with
  | Some lhs, Some rhs when uses_identity frame lhs && uses_identity frame rhs ->
      Option.map (union_cells state lhs.cells rhs.cells) ~f:(fun cells ->
          (lhs, rhs, cells))
  | _ -> None

let rewrite_frame state stmt name rhs =
  let open Rewriter.Syntax in
  let loc = stmt.Stmt.stmt_loc in
  match rhs with
  | Expr.App (Var frame, [ current; saved ], _) when is_heap_utils frame "frameHeap" -> (
      match frame_support state current saved frame with
      | Some (current, saved, cells) ->
          let* defs, cells, state =
            Rewriter.List.fold_left cells ~init:([], [], state)
              ~f:(fun (defs, cells, state) cell ->
                let held = chunk_at state current cell.address_key in
                let saved = chunk_at state saved cell.address_key in
                let frame_chunk =
                  Expr.mk_app ~loc ~typ:(Expr.to_type held)
                    (Var (heap_utils_member frame "heapChunkFrame"))
                    [ held; saved ]
                in
                let+ define, slot, state = scalar ~loc state frame_chunk in
                (define :: defs, { cell with chunk = slot } :: cells, state))
          in
          let support = { current with cells = List.rev cells } in
          let state = track_support state name support in
          let update = replace_rhs stmt (materialize ~loc support) in
          return (Stmt.mk_block_stmt ~loc (List.rev (update :: defs)), state)
      | None -> return (replace_rhs stmt rhs, state))
  | _ -> return (replace_rhs stmt rhs, state)

let rewrite_store state stmt name rhs (heap, address, value, guard) =
  let open Rewriter.Syntax in
  let loc = stmt.Stmt.stmt_loc in
  let address = normalize_key state address in
  match key address with
  | None -> return (replace_rhs stmt rhs, state)
  | Some address_key when (not state.pointwise) && not (constrained state address_key) ->
      return (replace_rhs stmt rhs, state)
  | Some address_key -> (
      let supported_update =
        Option.bind (lookup state.supports heap) ~f:(fun support ->
            Option.map (update_cell state support address address_key)
              ~f:(fun (cell, cells) -> (support, cell, cells)))
      in
      match supported_update with
      | Some (support, cell, cells) ->
          let value = Expr.mk_ite ~loc guard value cell.chunk in
          let+ define, slot, state = scalar ~loc state value in
          let support =
            {
              support with
              cells =
                List.map cells ~f:(fun old ->
                    if phys_equal old cell then { cell with chunk = slot } else old);
            }
          in
          let state = track_support state name support in
          ( Stmt.mk_block_stmt ~loc [ define; replace_rhs stmt (materialize ~loc support) ],
            state )
      | _ ->
          let+ define, slot, state = scalar ~loc state value in
          let state = track_prunable state name in
          let stores =
            Map.set state.stores ~key:name ~data:{ heap; key = address_key; guard; slot }
          in
          (Stmt.mk_block_stmt ~loc [ define; replace_rhs stmt rhs ], { state with stores })
      )

let rewrite_definition state stmt name rhs =
  let open Rewriter.Syntax in
  let rhs = rewrite_expr state rhs in
  let rewritten = replace_rhs stmt rhs in
  if is_heap name || is_snapshot name then
    let state = if is_snapshot name then track_prunable state name else state in
    begin match lookup state.supports rhs with
    | Some support -> return (rewritten, track_support state name support)
    | None -> (
        match lookup state.stores rhs with
        | Some store ->
            let state = track_prunable state name in
            let stores = Map.set state.stores ~key:name ~data:store in
            return (rewritten, { state with stores })
        | None -> (
            match if state.pointwise then empty_support rhs else None with
            | Some support -> return (rewritten, track_support state name support)
            | None -> (
                match point_update ~loc:stmt.stmt_loc rhs with
                | Some update -> rewrite_store state stmt name rhs update
                | None -> rewrite_frame state stmt name rhs)))
    end
  else
    let state =
      if QualIdent.is_local name then begin
        let state = note_value state name rhs in
        if tracks_key_type (Expr.to_type rhs) then
          match key (normalize_key state rhs) with
          | Some source -> learn_equality state (Local name) source
          | None -> state
        else state
      end
      else state
    in
    return (rewritten, state)

let join_supports state ~loc test then_state else_state =
  Map.merge then_state.supports else_state.supports ~f:(fun ~key:_ -> function
    | `Both (left, right) when phys_equal left right -> Some left
    | `Both (left, right) when Expr.alpha_equal left.identity right.identity ->
        Option.map (union_cells state left.cells right.cells) ~f:(fun cells ->
            let cells =
              List.map cells ~f:(fun cell ->
                  let then_chunk = chunk_at state left cell.address_key in
                  let else_chunk = chunk_at state right cell.address_key in
                  let chunk =
                    if Expr.alpha_equal then_chunk else_chunk then then_chunk
                    else Expr.mk_ite ~loc test then_chunk else_chunk
                  in
                  { cell with chunk })
            in
            { left with cells })
    | _ -> None)

let rec rewrite_stmt state (stmt : Stmt.t) =
  let open Rewriter.Syntax in
  match stmt.stmt_desc with
  | Block block ->
      let* _ = Rewriter.enter_block block in
      let* body, state =
        Rewriter.List.fold_left block.block_body ~init:([], state)
          ~f:(fun (body, state) child ->
            let+ child, state = rewrite_stmt state child in
            (child :: body, state))
      in
      let+ () = Rewriter.exit_block in
      ({ stmt with stmt_desc = Block { block with block_body = List.rev body } }, state)
  | Cond cond ->
      let test = Option.map cond.cond_test ~f:(rewrite_expr state) in
      let* cond_then, then_state =
        rewrite_stmt (Option.fold test ~init:state ~f:learn_fact) cond.cond_then
      in
      let else_state =
        Option.fold test ~init:state ~f:(fun state test ->
            learn_fact state (Expr.mk_not test))
      in
      let+ cond_else, else_state = rewrite_stmt else_state cond.cond_else in
      let prunable = Set.union then_state.prunable else_state.prunable in
      let values =
        if cond.cond_if_assumes_false then state.values
        else
          Map.merge then_state.values else_state.values ~f:(fun ~key:_ -> function
            | `Both (left, right) when Expr.alpha_equal left right -> Some left
            | _ -> None)
      in
      let supports =
        match test with
        | Some test when not cond.cond_if_assumes_false ->
            join_supports state ~loc:stmt.stmt_loc test then_state else_state
        | _ -> state.supports
      in
      ( { stmt with stmt_desc = Cond { cond with cond_test = test; cond_then; cond_else } },
        { state with prunable; supports; values } )
  | Basic (Spec (Cut, _)) ->
      let initial = empty ~pointwise:state.pointwise in
      (* The checker keeps SSA assignments when it retires the proof facts. *)
      Rewriter.return
        (stmt, { initial with values = state.values; prunable = state.prunable })
  | Basic _ -> (
      match definition stmt with
      | Some (name, rhs) -> rewrite_definition state stmt name rhs
      | None ->
          let+ stmt =
            Rewriter.Stmt.rewrite_expressions_top
              ~f:(fun expr -> Rewriter.return (rewrite_expr state expr))
              ~c:Rewriter.return stmt
          in
          let state =
            match stmt.stmt_desc with
            | Basic (Spec ((Assert | Assume), spec)) -> learn_fact state spec.spec_form
            | _ -> state
          in
          (stmt, state))
  | Loop _ | StmtExt _ -> Rewriter.return (stmt, state)

let rec prune prunable live (stmt : Stmt.t) =
  match stmt.stmt_desc with
  | Block block ->
      let body, live =
        List.fold (List.rev block.block_body) ~init:([], live)
          ~f:(fun (body, live) child ->
            let child, live = prune prunable live child in
            (Option.to_list child @ body, live))
      in
      (Some { stmt with stmt_desc = Block { block with block_body = body } }, live)
  | Cond cond ->
      let cond_then, then_live = prune prunable live cond.cond_then in
      let cond_else, else_live = prune prunable live cond.cond_else in
      let empty = Stmt.mk_skip ~loc:stmt.stmt_loc in
      let cond_then = Option.value cond_then ~default:empty in
      let cond_else = Option.value cond_else ~default:empty in
      let live = Set.union then_live else_live in
      let live =
        Option.fold cond.cond_test ~init:live ~f:(fun acc -> Expr.symbols ~acc)
      in
      (Some { stmt with stmt_desc = Cond { cond with cond_then; cond_else } }, live)
  | _ -> (
      match definition stmt with
      | Some (lhs, rhs) when Set.mem prunable lhs ->
          if Set.mem live lhs then (Some stmt, Expr.symbols ~acc:live rhs)
          else (None, live)
      | _ -> (Some stmt, Stmt.symbols ~accessed:live stmt))

let rewrite_callable ~enabled (callable : Callable.t) =
  let open Rewriter.Syntax in
  match callable.call_def with
  | FuncDef _ | ProcDef { proc_body = None } -> Rewriter.return callable
  | ProcDef { proc_body = Some _ } when not enabled -> Rewriter.return callable
  | ProcDef { proc_body = Some body } ->
      (* Preserve the array terms used to solve set-choice witnesses. *)
      let uses_set_choice =
        Set.exists (Stmt.symbols body) ~f:(fun id ->
            HeapNames.is_set_choice (QualIdent.unqualify id))
      in
      let+ body, state = rewrite_stmt (empty ~pointwise:(not uses_set_choice)) body in
      let pruned, _ = prune state.prunable (Set.empty (module QualIdent)) body in
      let body = Option.value pruned ~default:(Stmt.mk_skip ~loc:body.stmt_loc) in
      { callable with call_def = ProcDef { proc_body = Some body } }
