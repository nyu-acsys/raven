(** Fingerprints of proof obligations: digests of everything the check of an obligation
    can use, so that a check whose fingerprint is unchanged would give the same result. *)

open Base
open Ast
module Graph = Dependencies.Graph

let digest text = Stdlib.Digest.(to_hex (string text))

type t = {
  obligation : QualIdent.t;
  fingerprint : string;
  covered : QualIdentSet.t;  (** The other symbols the fingerprint covers. *)
}

(** The obligations among [placed] (as [Dependencies.analyze] places them), each with the
    other symbols its check can use: those the obligation uses by [deps], with the
    operations of the resource algebras and the constructors of the datatypes among them,
    and the auto lemmas in the obligation's solver scope or about a symbol covered by
    [auto] that the check can use, with what they use, until no more are. Since the solver
    instantiates quantifiers only through their triggers, an auto lemma whose
    postconditions are all triggered can be used once all symbols of one of its triggers
    are covered, and another once it mentions a function, predicate or variable covered.
    These are the facts in scope that a proof can use. Of the other procedures and lemmas,
    only the contracts count, since a proof uses no more of them. *)
let coverage ~(reify : QualIdent.t -> Module.symbol) ~(deps : Graph.t) ~(auto : Graph.t)
    (placed : (Ident.t list * QualIdent.t list) list) :
    (QualIdent.t * QualIdentSet.t) list =
  let symbols = Hashtbl.create (module QualIdent) in
  let symbol q = Hashtbl.find_or_add symbols q ~default:(fun () -> reify q) in
  (* What [q] contributes when it is not the obligation. *)
  let used q =
    match symbol q with
    | CallDef ({ call_def = ProcDef _; _ } as c) ->
        Module.CallDef { c with call_def = ProcDef { proc_body = None } }
    | sym -> sym
  in
  (* The operations of the resource algebra that [q] belongs to, which the encoding of
     resources uses without naming them. *)
  let ra_operations q =
    match QualIdent.path q with
    | [] -> Graph.empty_vertex_set
    | _ -> (
        let ra = QualIdent.pop q in
        match symbol ra with
        | ModDef { mod_decl = { mod_decl_is_ra = true; _ }; _ } ->
            Set.of_list
              (module QualIdent)
              [
                ProgUtils.get_ra_id ra;
                ProgUtils.get_ra_valid_fn_qual_ident ra;
                ProgUtils.get_ra_comp_fn_qual_ident ra;
                ProgUtils.get_ra_frame_fn_qual_ident ra;
                ProgUtils.get_ra_fpu_allowed_qual_ident ra;
              ]
        | _ -> Graph.empty_vertex_set)
  in
  (* The constructors of the datatype [q], which the solver declares with it and can
     apply to any term of its sort, as when it relates a term to its destructors. *)
  let constructors q =
    match symbol q with
    | TypeDef { type_def_expr = Some (App (Data (_, variants), _, _)); _ } ->
        Set.of_list
          (module QualIdent)
          (List.map variants ~f:(fun v ->
               QualIdent.make (QualIdent.path q) v.variant_name))
    | _ -> Graph.empty_vertex_set
  in
  let succs q =
    let uses =
      match used q with
      | CallDef ({ call_def = ProcDef _; _ } as c) -> Callable.symbols c
      | _ -> Graph.succs deps q
    in
    Set.union_list (module QualIdent) [ uses; ra_operations q; constructors q ]
  in
  (* [roots] and the symbols they use. *)
  let reachable roots =
    let rec go seen = function
      | [] -> seen
      | q :: todo ->
          let next = Set.diff (succs q) seen in
          go (Set.union seen next) (Set.fold next ~init:todo ~f:(fun todo q -> q :: todo))
    in
    go roots (Set.to_list roots)
  in
  let is_auto_lemma q =
    match symbol q with CallDef c -> Dependencies.is_auto_lemma c | _ -> false
  in
  let not_type q = match symbol q with TypeDef _ -> false | _ -> true in
  let mentions q =
    match used q with
    | CallDef c -> Set.filter (Callable.symbols c) ~f:not_type
    | _ -> Graph.empty_vertex_set
  in
  (* The symbols of each trigger of the auto lemma [l], if all its postconditions are
     triggered quantifiers. *)
  let triggers l =
    let trigger_symbols vars trigger =
      Expr.symbols (Expr.mk_binder Forall vars ~trigs:[ trigger ] (Expr.mk_bool true))
      |> Set.filter ~f:not_type
    in
    let rec conjuncts (e : Expr.t) =
      match e with App (And, es, _) -> List.concat_map es ~f:conjuncts | _ -> [ e ]
    in
    let of_conjunct (e : Expr.t) =
      match e with
      | Binder (Forall, vars, (_ :: _ as trgs), _, _) ->
          Some (List.map trgs ~f:(trigger_symbols vars))
      | _ -> None
    in
    let of_postcond (call_decl : Callable.call_decl) (spec : Stmt.spec) =
      match (spec.spec_trigs, call_decl.call_decl_formals) with
      | _ :: _, formals -> Some (List.map spec.spec_trigs ~f:(trigger_symbols formals))
      | [], [] ->
          Option.all (List.map (conjuncts spec.spec_form) ~f:of_conjunct)
          |> Option.map ~f:List.concat
      | [], _ :: _ -> None
    in
    match used l with
    | CallDef { call_decl; _ } ->
        Option.all (List.map call_decl.call_decl_postcond ~f:(of_postcond call_decl))
        |> Option.map ~f:List.concat
    | _ -> None
  in
  let usable covered l =
    match triggers l with
    | Some trgs -> List.exists trgs ~f:(fun trg -> Set.is_subset trg ~of_:covered)
    | None -> not (Set.are_disjoint (mentions l) covered)
  in
  let placed = List.mapi placed ~f:(fun i (path, scc) -> (i, path, scc)) in
  (* What is declared when the symbols placed [i]th, at [path], are checked: what enclosing
     scopes hold, and what this scope holds up to them. *)
  let in_scope ~i ~path (j, path', _) =
    if List.equal Ident.equal path path' then j <= i
    else List.is_prefix path ~prefix:path' ~equal:Ident.equal
  in
  let rec cover covered lemmas =
    let about =
      Set.fold covered ~init:lemmas ~f:(fun acc q -> Set.union acc (Graph.succs auto q))
    in
    match Set.to_list (Set.filter (Set.diff about covered) ~f:(usable covered)) with
    | [] -> covered
    | used ->
        cover (Set.union covered (reachable (Set.of_list (module QualIdent) used))) lemmas
  in
  let covered ~i ~path q =
    let lemmas =
      List.filter placed ~f:(in_scope ~i ~path)
      |> List.concat_map ~f:(fun (_, _, scc) -> List.filter scc ~f:is_auto_lemma)
      |> Set.of_list (module QualIdent)
    in
    let own = Graph.succs deps q in
    (q, Set.remove (cover (Set.add (reachable own) q) lemmas) q)
  in
  List.concat_map placed ~f:(fun (i, path, scc) ->
      List.filter_map scc ~f:(fun q ->
          match symbol q with
          | CallDef { call_def = ProcDef { proc_body = Some _ }; call_decl }
            when not (is_free call_decl.call_decl_status) ->
              Some (covered ~i ~path q)
          | _ -> None))

(** The fingerprints of the obligations among [placed], digests of what their checks can
    use by [coverage]. Each symbol counts by [symbol_text], so that only its lowered form
    matters, together with [run_key], for what the run fixes. *)
let compute ~(run_key : string) ~(symbol_text : Module.symbol -> string)
    ~(reify : QualIdent.t -> Module.symbol) ~(deps : Graph.t) ~(auto : Graph.t)
    (placed : (Ident.t list * QualIdent.t list) list) : t list =
  let symbols = Hashtbl.create (module QualIdent) in
  let symbol q = Hashtbl.find_or_add symbols q ~default:(fun () -> reify q) in
  let digests = Hashtbl.create (module QualIdent) in
  (* What [q] contributes when it is not the obligation. *)
  let used_digest q =
    Hashtbl.find_or_add digests q ~default:(fun () ->
        match symbol q with
        | CallDef ({ call_def = ProcDef _; _ } as c) ->
            digest
              (symbol_text
                 (Module.CallDef { c with call_def = ProcDef { proc_body = None } }))
        | sym -> digest (symbol_text sym))
  in
  List.map (coverage ~reify:symbol ~deps ~auto placed) ~f:(fun (q, covered) ->
      let fingerprint =
        digest
          (String.concat ~sep:"\n"
             (run_key
             :: digest (symbol_text (symbol q))
                (* By name, as the order of identifiers depends on their numbering. *)
             :: List.sort ~compare:String.compare
                  (List.map (Set.to_list covered) ~f:(fun q ->
                       QualIdent.to_string q ^ " " ^ used_digest q))))
      in
      { obligation = q; fingerprint; covered })
