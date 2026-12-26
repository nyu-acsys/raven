(** Replaces the existentials of an assertion by variables that assumptions define as
    their witnesses. *)

open Base
open Ast
open Ast.Expr
open Ast.Stmt
open Util
open GuardConditions
open WitnessChoices

(** [e] with the existential map [map_var] moved into the one quantifier [forall k] that
    reads it, if it reads it only as [map_var[k]]: [exists m :: A && forall k :: P(m[k])]
    is [A && forall k :: exists v :: P(v)], whose witnesses are those of the entries. *)
let push_map_existential (map_var : var_decl) (e : expr) : expr option =
  let occurs e = Set.mem (Expr.local_vars e) map_var.var_name in
  match WitnessSearch.entry_var map_var with
  | Some entry ->
      let rec under_guards key body =
        match body with
        | Expr.App (Impl, [ c; b ], attr) when not (occurs c) ->
            Expr.App (Impl, [ c; under_guards key b ], attr)
        (* Another map's entries, moved here before: this one's join them. *)
        | Expr.Binder (Exists, entries, trgs, b, attr)
          when not (List.exists (List.concat trgs) ~f:occurs) ->
            let b, _ = WitnessSearch.read_entries ~map_var ~key ~entry b in
            Expr.Binder (Exists, entries @ [ entry ], trgs, b, attr)
        | _ ->
            let body, _ = WitnessSearch.read_entries ~map_var ~key ~entry body in
            Expr.mk_binder ~loc:(Expr.to_loc body) Exists [ entry ] body
      in
      (* Moves the existential into the first quantifier that mentions it. *)
      let rec push moved e =
        match e with
        | _ when moved || not (occurs e) -> (moved, e)
        | Expr.Binder (Forall, [ key ], trgs, body, attr)
          when not (List.exists (List.concat trgs) ~f:occurs) ->
            (true, Binder (Forall, [ key ], trgs, under_guards key.var_name body, attr))
        | App (((And | Impl | Ite) as c), args, attr) ->
            let moved, args = List.fold_map args ~init:moved ~f:push in
            (moved, App (c, args, attr))
        | _ -> (moved, e)
      in
      let moved, e = push false e in
      Option.some_if (moved && not (occurs e)) e
  | None -> None

type witness = {
  value : expr;  (** The variable that stands for the existential. *)
  definition : expr option;  (** Its value, if the candidates determine it. *)
}

type elimination = {
  expr : expr;  (** The expression without its existentials. *)
  definitions : expr list;  (** Assumptions that define the witnesses in it. *)
  notes : Error.t list;
      (** On existentials whose witnesses are unknown or fall back, for the error reported
          if the expression does not hold. *)
  witnesses : witness ident_map;  (** Of the existentials outside universal quantifiers. *)
}

let no_elimination expr =
  { expr; definitions = []; notes = []; witnesses = Map.empty (module Ident) }

(** The eliminations [parts] of the parts of [expr]. *)
let combine_eliminations expr parts =
  {
    expr;
    definitions = List.concat_map parts ~f:(fun part -> part.definitions);
    notes = List.concat_map parts ~f:(fun part -> part.notes);
    witnesses =
      List.fold parts
        ~init:(Map.empty (module Ident))
        ~f:(fun witnesses part ->
          Map.merge_skewed witnesses part.witnesses ~combine:(fun ~key:_ first _ -> first));
  }

(** [expr] with nested existentials, also those in conjunctions, conditionals and
    implications below it, bound at once if it is an existential. *)
let flatten_existentials (expr : expr) : expr =
  let rec flatten expr =
    match expr with
    | Expr.Binder (Exists, vds, trgs, e, _) ->
        let vds', trgs', e = flatten e in
        (vds @ vds', trgs @ trgs', e)
    | App (And, exprs, attr) ->
        let vds, trgs, exprs = List.unzip3 (List.map exprs ~f:flatten) in
        (List.concat vds, List.concat trgs, Expr.mk_and ~loc:attr.expr_loc exprs)
    | App (Impl, [ c; e ], attr) ->
        let vds, trgs, e = flatten e in
        (vds, trgs, Expr.mk_impl ~loc:attr.expr_loc c e)
    | App (Ite, [ c; e1; e2 ], attr) ->
        let vds1, trgs1, e1 = flatten e1 in
        let vds2, trgs2, e2 = flatten e2 in
        (vds1 @ vds2, trgs1 @ trgs2, Expr.mk_ite ~loc:attr.expr_loc c e1 e2)
    | _ -> ([], [], expr)
  in
  match expr with
  | Binder (Exists, _, _, _, attr) ->
      let vds, trgs, e = flatten expr in
      Binder (Exists, vds, trgs, e, attr)
  | _ -> expr

(** [expr] with its existentials replaced by witnesses. [fallbacks] are witnesses of
    existentials outside any universal quantifier, used where none is computed. *)
let rec eliminate_existentials ?(fallbacks = []) (expr : expr) : elimination Rewriter.t =
  eliminate ~fallbacks [] [] expr

(** [eliminate_existentials] below the universally quantified variables [univ_vars] and
    where [conds] hold. *)
and eliminate ?(fallbacks = []) (univ_vars : var_decl list) (conds : conditions)
    (expr : expr) : elimination Rewriter.t =
  let open Rewriter.Syntax in
  if%bind ProgUtils.is_expr_pure expr then Rewriter.return (no_elimination expr)
  else
    match expr with
    | App (Ite, [ c; e1; e2 ], attr) ->
        let* e1 = eliminate ~fallbacks univ_vars (c :: conds) e1 in
        let not_c = Expr.mk_not ~loc:(Expr.to_loc c) c in
        let+ e2 = eliminate ~fallbacks univ_vars (not_c :: conds) e2 in
        combine_eliminations (Expr.App (Ite, [ c; e1.expr; e2.expr ], attr)) [ e1; e2 ]
    | App (Impl, [ c; e ], attr) ->
        let+ e = eliminate ~fallbacks univ_vars (c :: conds) e in
        { e with expr = App (Impl, [ c; e.expr ], attr) }
    | App (And, es, attr) ->
        let+ es = Rewriter.List.map es ~f:(eliminate ~fallbacks univ_vars conds) in
        combine_eliminations
          (Expr.mk_and ~loc:attr.expr_loc (List.map es ~f:(fun e -> e.expr)))
          es
    | Binder (Forall, vds, trgs, e, attr) ->
        let+ e = eliminate (univ_vars @ vds) conds e in
        { e with expr = Binder (Forall, vds, trgs, e.expr, attr) }
    | _ -> eliminate_exists ~fallbacks univ_vars conds expr

and eliminate_exists ~fallbacks (univ_vars : var_decl list) (univ_conds : conditions)
    (expr : expr) : elimination Rewriter.t =
  let fallback (vd : var_decl) =
    List.find fallbacks ~f:(fun f -> Ident.equal f.existential vd.var_name)
  in
  (* Existential maps without fallbacks move into the quantifiers that read them. *)
  let expr =
    match flatten_existentials expr with
    | Binder (Exists, vds, trgs, e, attr) ->
        let vds, e =
          List.fold vds ~init:([], e) ~f:(fun (kept, e) vd ->
              match
                if Option.is_some (fallback vd) then None else push_map_existential vd e
              with
              | Some e -> (kept, e)
              | None -> (vd :: kept, e))
        in
        if List.is_empty vds then e else Binder (Exists, List.rev vds, trgs, e, attr)
    | expr -> expr
  in
  match expr with
  | Binder (Forall, _, _, _, _) | App ((And | Impl | Ite), _, _) ->
      (* All existentials moved into quantifiers *)
      eliminate ~fallbacks univ_vars univ_conds expr
  | Binder (Exists, vds, _, e, attr) ->
      let fallbacks =
        if List.is_empty univ_vars then
          List.filter_map vds ~f:(fun vd ->
              Option.map (fallback vd) ~f:(fun f -> (vd, f)))
        else []
      in
      replace_existentials ~loc:attr.expr_loc ~fallbacks univ_vars univ_conds vds e
  | _ -> Rewriter.return (no_elimination expr)

(** [exists vds :: e] with [vds] replaced by witnesses, falling back to [fallbacks]. *)
and replace_existentials ~loc ~fallbacks univ_vars univ_conds (vds : var_decl list)
    (e : expr) : elimination Rewriter.t =
  let open Rewriter.Syntax in
  let search ~resource_fallback vars =
    WitnessSearch.collect_candidates ~resource_fallback vars [] e
      (Map.empty (module Ident))
  in
  let choices candidates (vd : var_decl) = Map.find_multi candidates vd.var_name in
  let unsolved candidates vd = undetermined (choices candidates vd) in
  let* exact = search ~resource_fallback:false vds in
  let exact = resolve_dependencies vds univ_conds exact in
  (* Set-member choices and available permissions are guesses, unlike exact values, and
     fallbacks rank below both. *)
  let* candidates =
    match List.filter vds ~f:(unsolved exact) with
    | [] -> Rewriter.return exact
    | vars ->
        let+ guesses = search ~resource_fallback:true vars in
        Map.merge_skewed exact guesses ~combine:(fun ~key:_ -> add_lower_ranking ~loc)
  in
  let fallen_back = List.filter fallbacks ~f:(fun (vd, _) -> unsolved candidates vd) in
  let candidates =
    List.fold fallen_back ~init:candidates ~f:(fun candidates (vd, { value; _ }) ->
        Map.set candidates ~key:vd.var_name
          ~data:(add_lower_ranking ~loc (choices candidates vd) [ ([], value) ]))
  in
  let candidates = resolve_dependencies vds univ_conds candidates in
  let selected = Set.of_list (module Ident) (Map.keys candidates) in
  let* () =
    let dependent (conds, value) =
      List.exists (value :: conds) ~f:(fun e ->
          not (Set.are_disjoint selected (Expr.local_vars e)))
    in
    if Map.exists candidates ~f:(List.exists ~f:dependent) then
      Error.internal_error loc "Witness resolution left dependent selected witnesses"
    else Rewriter.return ()
  in
  (* Each existential becomes a variable, or, under quantifiers, an entry of a map. *)
  let* values =
    Rewriter.List.map vds ~f:(fun vd ->
        let name = Ident.fresh loc ("$witness$" ^ Ident.to_string vd.var_name) in
        let var_type, value =
          match univ_vars with
          | [] -> (vd.var_type, Expr.from_var_decl)
          | _ ->
              let key = Expr.mk_tuple (List.map univ_vars ~f:Expr.from_var_decl) in
              let key_type =
                Type.mk_prod loc (List.map univ_vars ~f:(fun vd -> vd.Type.var_type))
              in
              ( Type.mk_map loc key_type vd.var_type,
                fun map -> Expr.mk_maplookup (Expr.from_var_decl map) key )
        in
        let var_decl = { vd with var_name = name; var_type; var_const = true } in
        let+ _ =
          Rewriter.introduce_typecheck_symbol ~loc ~f:Typing.check_symbol
            (Module.VarDef { var_decl; var_init = None; var_is_free = MachineFree })
        in
        value var_decl)
  in
  let substitution =
    List.fold2_exn vds values
      ~init:(Map.empty (module QualIdent))
      ~f:(fun map vd value ->
        Map.set map ~key:(QualIdent.from_ident vd.var_name) ~data:value)
  in
  let substitute expr = Expr.alpha_renaming expr substitution in
  let definitions =
    List.map2_exn vds values ~f:(fun vd default ->
        (* Values can still mention existentials that have no candidates. *)
        choices candidates vd
        |> List.map ~f:(fun (conds, value) ->
            (List.map conds ~f:substitute, substitute value))
        |> choose_value ~loc ~default)
  in
  let notes =
    let occurring = Expr.local_vars e in
    List.filter_map vds ~f:(fun vd ->
        (* The value of an existential that does not occur has no influence. *)
        Option.some_if
          (List.is_empty (choices candidates vd) && Set.mem occurring vd.var_name)
          ( Error.RelatedLoc,
            vd.var_loc,
            Printf.sprintf
              "No witness could be computed for %s, so it was treated as an arbitrary \
               value"
              (Ident.name vd.var_name) ))
    @ List.map fallen_back ~f:(fun (vd, { origin; _ }) ->
        ( Error.RelatedLoc,
          vd.var_loc,
          Printf.sprintf "No witness could be computed for %s, so %s was used"
            (Ident.name vd.var_name) origin ))
  in
  let equations =
    List.filter_map (List.zip_exn values definitions) ~f:(fun (value, definition) ->
        if Expr.alpha_equal value definition then None
        else
          let equation = Expr.mk_eq ~loc value definition in
          Some
            (if List.is_empty univ_vars then equation
             else Expr.mk_binder ~loc Forall univ_vars equation))
  in
  let witnesses =
    if not (List.is_empty univ_vars) then Map.empty (module Ident)
    else
      List.map3_exn vds values definitions ~f:(fun vd value definition ->
          let names_itself =
            not (Set.are_disjoint (Expr.local_vars value) (Expr.local_vars definition))
          in
          ( vd.var_name,
            { value; definition = Option.some_if (not names_itself) definition } ))
      |> Map.of_alist_reduce (module Ident) ~f:(fun first _ -> first)
  in
  let+ rest = eliminate univ_vars univ_conds (substitute e) in
  combine_eliminations rest.expr
    [ { expr = e; definitions = equations; notes; witnesses }; rest ]

(** The statement [spec] of [kind] with its existentials eliminated as [elimination] says,
    after the definitions of their witnesses. Notes on the witnesses are added to the
    errors [spec] reports if it fails, or are warnings if it reports none of its own. *)
let eliminated_stmt ~loc kind (spec : Stmt.spec) (elimination : elimination) :
    Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  let { expr; definitions; notes; _ } = elimination in
  let+ () =
    if List.is_empty spec.spec_error then
      Rewriter.List.iter notes ~f:(fun (_, loc, msg) -> Rewriter.warning loc msg)
    else Rewriter.return ()
  in
  let spec_error =
    match spec.spec_error with
    | [] -> []
    | errors -> errors @ List.map notes ~f:Stmt.mk_const_spec_error
  in
  let definitions =
    List.map definitions
      ~f:
        (Stmt.mk_assume_expr ~loc
           ~cmnt:"Witness binding `assume`, for existentials of the next statement.")
  in
  let stmt =
    {
      Stmt.stmt_desc =
        Basic
          (Spec (kind, { spec with spec_form = expr; spec_error; spec_fallbacks = [] }));
      stmt_loc = loc;
    }
  in
  Stmt.mk_block_stmt ~loc (definitions @ [ stmt ])
