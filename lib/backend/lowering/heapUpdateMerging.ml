(** Merges runs of quantified transfers of one heap into a single heap version, a
    generalization of the fusion of an inhale with an exhale.

    Heap translation gives each quantified transfer its own heap version, defined by a
    frame quantifier, followed by the validity of that version. Over a run of transfers of
    one heap, with no other use of the heap in between, the intermediate versions are
    replaced by terms for their entries: the entry after step [k] at key [x] is
    [ite(g_k(x), op_k(v_{k-1}(x), c_k(x)), v_{k-1}(x))]. Each step's validity is stated in
    place on these terms, guarded by the step's image, and the run ends in one heap
    version defined by one frame quantifier. A transfer that no other joins keeps its
    encoding. *)

open Base
open Ast
open Util

type kind = Inhale | Exhale

(** A transfer of an iterated separating conjunction to or from a heap, as heap
    translation emits it:
    [havoc H2; assume forall k :: ite(in_image(k), H2[image(k)] == op(H[k], chunk(k)),
     H2[k] == H[k]); forward; H := H2; validity]. [to_stmt] builds these statements and
    [of_stmts] recovers the transfer from them. *)
module Transfer = struct
  type t = {
    heap : expr;
    scratch : expr;
    vars : Type.var_decl list;  (** The variables of the key [key]. *)
    key : expr;
    image : expr;  (** [key] in the conjunction's terms, through its inverse. *)
    in_image : expr;
    op : qual_ident;  (** [comp] for an inhale, [frame] for an exhale. *)
    element_type : Type.t;
    chunk : expr;
    triggers : expr list list;  (** The conjunction's triggers, at [key]. *)
    forward : Stmt.t list;  (** Facts about the conjunction's triggers. *)
    kind : kind;
    validity : Stmt.t;
        (** Assumes [validInhale] after an inhale, asserts [valid] after an exhale. *)
    comment : string;
  }

  let apply ~loc t entry =
    Expr.mk_app ~loc ~typ:t.element_type (Var t.op) [ entry; t.chunk ]

  let to_stmt ~loc t =
    let lookup heap key = Expr.mk_maplookup ~loc heap key in
    let frame =
      Expr.mk_binder ~loc
        ~trigs:([ [ lookup t.scratch t.key ]; [ lookup t.heap t.key ] ] @ t.triggers)
        ~typ:Type.bool Forall t.vars
        (Expr.mk_app ~loc ~typ:Type.bool Ite
           [
             t.in_image;
             Expr.mk_eq ~loc (lookup t.scratch t.image)
               (apply ~loc t (lookup t.heap t.key));
             Expr.mk_eq ~loc (lookup t.scratch t.key) (lookup t.heap t.key);
           ])
    in
    Stmt.mk_block_stmt ~loc
      ([
         Stmt.mk_havoc ~loc (Expr.to_qual_ident t.scratch);
         Stmt.mk_assume_expr ~loc ~cmnt:t.comment frame;
       ]
      @ t.forward
      @ [ Stmt.mk_assign ~loc [ Expr.to_qual_ident t.heap ] t.scratch; t.validity ])

  let var_of (expr : expr) = match expr with App (Var id, [], _) -> Some id | _ -> None
  let is_var name expr = Option.exists (var_of expr) ~f:(QualIdent.equal name)

  let validity_kind heap (stmt : Stmt.t) =
    match stmt.stmt_desc with
    | Basic (Spec (kind, { spec_form = App (Var valid, [ arg ], _); _ }))
      when is_var heap arg ->
        begin match kind with
        | Assume when HeapScalarization.is_heap_utils valid "validInhale" -> Some Inhale
        | Assert when HeapScalarization.is_heap_utils valid "valid" -> Some Exhale
        | _ -> None
        end
    | _ -> None

  (** The transfer whose statements [to_stmt] begin [stmts], and the statements after
      them. *)
  let of_stmts (stmts : Stmt.t list) : (t * Stmt.t list) option =
    let open Option.Syntax in
    match stmts with
    | { stmt_desc = Basic (Havoc { havoc_var = scratch_name; _ }); _ }
      :: {
           stmt_desc =
             Basic
               (Spec
                  ( Assume,
                    {
                      spec_form =
                        Binder
                          ( Forall,
                            vars,
                            triggers,
                            App
                              ( Ite,
                                [
                                  in_image;
                                  App
                                    ( Eq,
                                      [
                                        App (MapLookUp, [ scratch; image ], _);
                                        App
                                          ( Var op,
                                            [ App (MapLookUp, [ heap; key ], _); chunk ],
                                            op_attr );
                                      ],
                                      _ );
                                  App
                                    ( Eq,
                                      [
                                        App (MapLookUp, [ scratch'; key' ], _);
                                        App (MapLookUp, [ heap'; key'' ], _);
                                      ],
                                      _ );
                                ],
                                _ ),
                            _ );
                      spec_comment;
                      _;
                    } ));
           _;
         }
      :: rest ->
        let* heap_name = var_of heap in
        let* () =
          Option.some_if
            (is_var scratch_name scratch && is_var scratch_name scratch'
           && is_var heap_name heap' && Expr.alpha_equal key key'
           && Expr.alpha_equal key key'')
            ()
        in
        let is_assign (stmt : Stmt.t) =
          match stmt.stmt_desc with
          | Basic (Assign { assign_lhs = [ lhs ]; assign_rhs; _ }) ->
              QualIdent.equal lhs heap_name && is_var scratch_name assign_rhs
          | _ -> false
        in
        let forward, after = List.split_while rest ~f:(Fn.non is_assign) in
        let independent (s : Stmt.t) =
          let symbols = Stmt.symbols s in
          not (Set.mem symbols heap_name || Set.mem symbols scratch_name)
        in
        let* () = Option.some_if (List.for_all forward ~f:independent) () in
        let* validity, rest =
          match after with _ :: validity :: rest -> Some (validity, rest) | _ -> None
        in
        let* kind = validity_kind heap_name validity in
        let* triggers =
          match triggers with _ :: _ :: triggers -> Some triggers | _ -> None
        in
        Some
          ( {
              heap;
              scratch;
              vars;
              key;
              image;
              in_image;
              op;
              element_type = op_attr.expr_type;
              chunk;
              triggers;
              forward;
              kind;
              validity;
              comment = Option.value spec_comment ~default:"";
            },
            rest )
    | _ -> None
end

type step = {
  index : int;
  transfer : Transfer.t;
  heap : qual_ident;
  scratch : qual_ident;
  original : Stmt.t list;
}

(* A run of steps of one heap: the entry after its last step, and the free symbols of
   its terms. *)
type run = {
  first : step;
  value : expr;
  triggers : expr list list;
  last : kind;
  members : int list;
  symbols : QualIdentSet.t;
}

type state = {
  runs : run Map.M(QualIdent).t;
  next : int;
  closed : int list list;  (** The steps of each closed run. *)
}

let match_step index (stmts : Stmt.t list) : (step * Stmt.t list) option =
  let open Option.Syntax in
  let* transfer, rest = Transfer.of_stmts stmts in
  let* heap = Transfer.var_of transfer.heap in
  let+ scratch = Transfer.var_of transfer.scratch in
  let original = List.take stmts (List.length stmts - List.length rest) in
  ({ index; transfer; heap; scratch; original }, rest)

let loc (step : step) = step.transfer.validity.stmt_loc

(* [step] with its key's variables renamed to those of [run]. *)
let conform (run : run) (step : step) =
  let t = step.transfer and first = run.first.transfer in
  match List.zip first.vars t.vars with
  | Ok pairs
    when List.for_all pairs ~f:(fun ((v : Type.var_decl), (w : Type.var_decl)) ->
             Type.equal v.var_type w.var_type)
         && QualIdent.equal run.first.scratch step.scratch ->
      let subst =
        List.fold pairs
          ~init:(Map.empty (module QualIdent))
          ~f:(fun map ((v : Type.var_decl), (w : Type.var_decl)) ->
            Map.set map
              ~key:(QualIdent.from_ident w.var_name)
              ~data:(Expr.from_var_decl v))
      in
      let rename e = Expr.alpha_renaming e subst in
      let key = rename t.key in
      let image = rename t.image in
      let vars =
        Set.of_list
          (module QualIdent)
          (List.map first.vars ~f:(fun (v : Type.var_decl) ->
               QualIdent.from_ident v.var_name))
      in
      Option.some_if
        (Expr.alpha_equal key first.key
        && QuantifiedIndex.same_shape (vars, image) (vars, first.image))
        {
          step with
          transfer =
            {
              t with
              vars = first.vars;
              key;
              image;
              in_image = rename t.in_image;
              chunk = rename t.chunk;
              triggers = List.map t.triggers ~f:(List.map ~f:rename);
            };
        }
  | _ -> None

let entry (step : step) =
  Expr.mk_maplookup ~loc:(loc step) step.transfer.heap step.transfer.key

let heap_utils (step : step) member =
  match step.transfer.validity.stmt_desc with
  | Basic (Spec (_, { spec_form = App (Var valid, _, _); _ })) ->
      HeapScalarization.heap_utils_member valid member
  | _ -> Error.internal_error (loc step) "Expected a heap validity statement"

(* [step]'s validity on its image, given the entries [before] it. *)
let step_validity (step : step) ~before =
  let loc = loc step and t = step.transfer in
  let form =
    Expr.mk_binder ~loc
      ~trigs:([ entry step ] :: t.triggers)
      Forall t.vars
      (Expr.mk_impl ~loc t.in_image
         (Expr.mk_app ~loc ~typ:Type.bool
            (Var (heap_utils step "heapChunkValid"))
            [ Transfer.apply ~loc t before ]))
  in
  match t.validity.stmt_desc with
  | Basic (Spec (kind, spec)) ->
      { t.validity with stmt_desc = Basic (Spec (kind, { spec with spec_form = form })) }
  | _ -> t.validity

let after (step : step) ~before =
  let loc = loc step in
  Expr.mk_ite ~loc step.transfer.in_image
    (Transfer.apply ~loc step.transfer before)
    before

let symbols_of (step : step) value =
  Set.union (Expr.symbols value)
    (Set.of_list (module QualIdent) [ step.heap; step.scratch ])

(* The heap version that ends [run]. *)
let close (run : run) : Stmt.t list =
  let step = run.first in
  let loc = loc step and t = step.transfer in
  let entry' = Expr.mk_maplookup ~loc t.scratch t.key in
  let valid =
    heap_utils step (match run.last with Inhale -> "validInhale" | Exhale -> "valid")
  in
  [
    Stmt.mk_havoc ~loc step.scratch;
    Stmt.mk_assume_expr ~loc ~cmnt:"merged heap updates"
      (Expr.mk_binder ~loc
         ~trigs:([ [ entry' ]; [ entry step ] ] @ run.triggers)
         Forall t.vars
         (Expr.mk_eq ~loc entry' run.value));
    Stmt.mk_assign ~loc [ step.heap ] t.scratch;
    Stmt.mk_assume_expr ~loc (Expr.mk_app ~loc ~typ:Type.bool (Var valid) [ t.heap ]);
  ]

let close_runs state runs =
  let closing = List.concat_map runs ~f:close in
  let closed = List.map runs ~f:(fun run -> run.members) @ state.closed in
  (closing, { state with closed })

let close_all state =
  let closing, state = close_runs state (Map.data state.runs) in
  (closing, { state with runs = Map.empty (module QualIdent) })

(* Closes the runs [stmt] interferes with: those whose heap it mentions, or whose terms
   mention a variable it writes. *)
let close_interfering state (stmt : Stmt.t) =
  let symbols = Stmt.symbols stmt in
  let written =
    Stmt.stmt_local_vars_modified stmt
    |> List.map ~f:QualIdent.from_ident
    |> Set.of_list (module QualIdent)
  in
  let interferes (run : run) =
    Set.mem symbols run.first.heap
    || Set.mem symbols run.first.scratch
    || not (Set.are_disjoint written run.symbols)
  in
  let closing, runs = Map.partition_tf state.runs ~f:interferes in
  close_runs { state with runs } (Map.data closing)

(* Whether [stmt] only checks facts: it ends in [assume false], or does nothing. *)
let only_checks (stmt : Stmt.t) =
  match stmt.stmt_desc with
  | Block { block_body = []; _ } -> true
  | Block { block_body; _ } ->
      begin match List.last_exn block_body with
      | {
       stmt_desc = Basic (Spec (Assume, { spec_form = App (Bool false, _, _); _ }));
       _;
      } ->
          List.for_all block_body ~f:(fun (s : Stmt.t) ->
              match s.stmt_desc with Basic (Spec _) -> true | _ -> false)
      | _ -> false
      end
  | _ -> false

let declares_locals (block : Stmt.block_desc) =
  List.exists block.block_body ~f:(fun (s : Stmt.t) ->
      match s.stmt_desc with Basic (VarDef _) -> true | _ -> false)

(* Opens or extends the run of [step]'s heap, unless [step] is not in [mergeable]. *)
let add_step ~mergeable state (step : step) : Stmt.t list * state =
  let open_run = Map.find state.runs step.heap in
  let joins =
    Option.bind open_run ~f:(fun run ->
        Option.map (conform run step) ~f:(fun step -> (run, step)))
  in
  match joins with
  | Some (run, step) ->
      let value = after step ~before:run.value in
      let extended =
        {
          run with
          value;
          triggers = run.triggers @ step.transfer.triggers;
          last = step.transfer.kind;
          members = step.index :: run.members;
          symbols = Set.union run.symbols (symbols_of step value);
        }
      in
      ( step.transfer.forward @ [ step_validity step ~before:run.value ],
        { state with runs = Map.set state.runs ~key:step.heap ~data:extended } )
  | None ->
      let closing, state =
        close_runs
          { state with runs = Map.remove state.runs step.heap }
          (Option.to_list open_run)
      in
      if mergeable step.index then
        let before = entry step in
        let value = after step ~before in
        let run =
          {
            first = step;
            value;
            triggers = step.transfer.triggers;
            last = step.transfer.kind;
            members = [ step.index ];
            symbols = symbols_of step value;
          }
        in
        ( closing @ step.transfer.forward @ [ step_validity step ~before ],
          { state with runs = Map.set state.runs ~key:step.heap ~data:run } )
      else (closing @ step.original, state)

let rec walk ~mergeable state (stmts : Stmt.t list) acc =
  match match_step state.next stmts with
  | Some (step, rest) ->
      let emitted, state =
        add_step ~mergeable { state with next = state.next + 1 } step
      in
      walk ~mergeable state rest (List.rev_append emitted acc)
  | None ->
      begin match stmts with
      | [] -> (List.rev acc, state)
      | stmt :: rest ->
          let emitted, state = statement ~mergeable state stmt in
          walk ~mergeable state rest (List.rev_append emitted acc)
      end

and statement ~mergeable state (stmt : Stmt.t) : Stmt.t list * state =
  match stmt.stmt_desc with
  | Block ({ block_kind = Isolated; _ } as block) ->
      let closing, state = close_all state in
      let body, state = walk ~mergeable state block.block_body [] in
      let closing_body, state = close_all state in
      ( closing
        @ [
            {
              stmt with
              stmt_desc = Block { block with block_body = body @ closing_body };
            };
          ],
        state )
  | Block block ->
      let body, state = walk ~mergeable state block.block_body [] in
      let body, state =
        if declares_locals block then
          let closing, state = close_all state in
          (body @ closing, state)
        else (body, state)
      in
      ([ { stmt with stmt_desc = Block { block with block_body = body } } ], state)
  | Basic (Spec (Cut _, _)) ->
      (* A cut retires what is known: runs end before it. *)
      let closing, state = close_all state in
      (closing @ [ stmt ], state)
  | Basic _ ->
      let closing, state = close_interfering state stmt in
      (closing @ [ stmt ], state)
  | Cond { cond_then; cond_else; cond_if_assumes_false = true; _ }
    when only_checks cond_then && only_checks cond_else ->
      let closing, state = close_interfering state stmt in
      (closing @ [ stmt ], state)
  | Cond _ | Loop _ | StmtExt _ ->
      let closing, state = close_all state in
      let stmt, state = nested ~mergeable state stmt in
      (closing @ [ stmt ], state)

(* The bodies of a branch or loop, each with runs of its own. *)
and nested ~mergeable state (stmt : Stmt.t) : Stmt.t * state =
  let body state (s : Stmt.t) =
    let stmts, state = walk ~mergeable state [ s ] [] in
    let closing, state = close_all state in
    match stmts @ closing with
    | [ s ] -> (s, state)
    | stmts -> (Stmt.mk_block_stmt ~loc:s.stmt_loc stmts, state)
  in
  match stmt.stmt_desc with
  | Cond cond ->
      let cond_then, state = body state cond.cond_then in
      let cond_else, state = body state cond.cond_else in
      ({ stmt with stmt_desc = Cond { cond with cond_then; cond_else } }, state)
  | Loop loop ->
      let loop_prebody, state = body state loop.loop_prebody in
      let loop_postbody, state = body state loop.loop_postbody in
      ({ stmt with stmt_desc = Loop { loop with loop_prebody; loop_postbody } }, state)
  | Block _ | Basic _ | StmtExt _ -> (stmt, state)

let rewrite ~mergeable body =
  let empty = { runs = Map.empty (module QualIdent); next = 0; closed = [] } in
  let stmts, state = walk ~mergeable empty [ body ] [] in
  let closing, state = close_all state in
  let body =
    match stmts @ closing with
    | [ s ] -> s
    | stmts -> Stmt.mk_block_stmt ~loc:body.Stmt.stmt_loc stmts
  in
  (body, state.closed)

let merge_heap_updates (body : Stmt.t) : Stmt.t Rewriter.t =
  (* A first pass finds the runs; only steps that share one are merged. *)
  let _, runs = rewrite ~mergeable:(fun _ -> true) body in
  let joined =
    List.filter runs ~f:(fun members -> List.length members > 1)
    |> List.concat
    |> Set.of_list (module Int)
  in
  if Set.is_empty joined then Rewriter.return body
  else Rewriter.return (fst (rewrite ~mergeable:(Set.mem joined) body))
