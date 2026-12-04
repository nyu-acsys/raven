(** Annotations for editors: inherited contracts and members. *)

open Base
open Ast
open Util

(** The identifiers in [text]. *)
let identifiers_of (text : string) : string list =
  let is_ident_char c = Char.is_alphanum c || Char.equal c '_' || Char.equal c '\'' in
  String.split_on_chars text
    ~on:(List.filter (String.to_list text) ~f:(fun c -> not (is_ident_char c)))
  |> List.filter ~f:(fun s -> not (String.is_empty s))

(** The text of a clause of [orig_decl] as written at [span] in [content], with the
    parameters in [renaming] renamed by the member's names: at their occurrences in
    [exprs], the clause's formula and triggers. A bound variable whose name is one of the
    member's names gets a fresh one, at its declaration and its uses. If an occurrence's
    text is not as expected, or one of the member's names occurs in the clause otherwise,
    the clause keeps its text and a comment names the renaming. *)
let renamed_clause_text ~(content : string) ~(span_start : int) ~(span_end : int)
    ~(renaming : (var_decl * var_decl) list) (exprs : expr list) : string =
  let text = String.sub content ~pos:span_start ~len:(span_end - span_start) in
  let renaming =
    List.filter renaming ~f:(fun ((o : var_decl), (v : var_decl)) ->
        not (String.equal (Ident.name o.var_name) (Ident.name v.var_name)))
  in
  if List.is_empty renaming then text
  else
    (* Occurrences of variables, and bound variables with their declarations. *)
    let rec walk (occurrences, bound) (e : expr) =
      match e with
      | App (Var qi, [], attr) when List.is_empty (QualIdent.path qi) ->
          ((QualIdent.unqualify qi, attr.expr_loc) :: occurrences, bound)
      | App (_, args, _) -> List.fold args ~init:(occurrences, bound) ~f:walk
      | Binder (_, vars, trigs, body, _) ->
          let found =
            List.fold (List.concat trigs) ~init:(occurrences, vars @ bound) ~f:walk
          in
          walk found body
    in
    let occurrences, bound = List.fold exprs ~init:([], []) ~f:walk in
    let new_names =
      List.map renaming ~f:(fun (_, (v : var_decl)) -> Ident.name v.var_name)
    in
    let taken = new_names @ identifiers_of text in
    let rec fresh name =
      if List.mem taken name ~equal:String.equal then fresh (name ^ "'") else name
    in
    (* The new name of each variable to rename: the parameters, and bound variables
         whose names would be captured. *)
    let renamed : (Ident.t * string) list =
      List.map renaming ~f:(fun ((o : var_decl), (v : var_decl)) ->
          (o.var_name, Ident.name v.var_name))
      @ List.filter_map bound ~f:(fun (b : var_decl) ->
          let name = Ident.name b.var_name in
          if List.mem new_names name ~equal:String.equal then Some (b.var_name, fresh name)
          else None)
    in
    let new_name id = List.Assoc.find renamed id ~equal:Ident.equal in
    let edits =
      List.filter_map occurrences ~f:(fun (id, loc) ->
          Option.map (new_name id) ~f:(fun name ->
              (id, Loc.start_index loc, Loc.end_index loc, name)))
      @ List.filter_map bound ~f:(fun (b : var_decl) ->
          Option.map (new_name b.var_name) ~f:(fun name ->
              let start = Loc.start_index b.var_loc in
              (b.var_name, start, start + String.length (Ident.name b.var_name), name)))
      |> List.dedup_and_sort ~compare:(fun (_, s1, _, _) (_, s2, _, _) ->
          Int.compare s1 s2)
    in
    let at (start, stop) = String.sub content ~pos:start ~len:(stop - start) in
    let consistent =
      List.fold_until edits ~init:span_start
        ~f:(fun previous (id, start, stop, _) ->
          if
            start >= previous && start <= stop && stop <= span_end
            && String.equal (at (start, stop)) (Ident.name id)
          then Continue stop
          else Stop false)
        ~finish:(fun _ -> true)
    in
    (* A member's name that occurs in the clause other than at an edit refers to
         something else, which the renamed clause would capture. Only consistent edits
         lie in order within the span. *)
    let captures () =
      let buf = Buffer.create (String.length text) in
      let pos =
        List.fold edits ~init:span_start ~f:(fun pos (_, start, stop, _) ->
            Buffer.add_string buf (at (pos, start));
            Buffer.add_char buf ' ';
            stop)
      in
      Buffer.add_string buf (at (pos, span_end));
      List.exists
        (identifiers_of (Buffer.contents buf))
        ~f:(List.mem new_names ~equal:String.equal)
    in
    if consistent && not (captures ()) then (
      let buf = Buffer.create (String.length text) in
      let pos =
        List.fold edits ~init:span_start ~f:(fun pos (_, start, stop, name) ->
            Buffer.add_string buf (at (pos, start));
            Buffer.add_string buf name;
            stop)
      in
      Buffer.add_string buf (at (pos, span_end));
      Buffer.contents buf)
    else
      text ^ "  // where "
      ^ String.concat ~sep:", "
          (List.map renaming ~f:(fun ((o : var_decl), (v : var_decl)) ->
               Ident.name o.var_name ^ " is " ^ Ident.name v.var_name))

(** Records for the editor the members that the module or interface [module_ident]
    declared at [module_loc] inherits from the interfaces it implements, rather than
    declaring them itself, each with the interface it originates from. *)
let record_inherited_members ~diagnostics ~(module_ident : qual_ident)
    ~(module_loc : Loc.t) (inherited : (qual_ident * Module.symbol) list) =
  let members =
    List.filter_map inherited ~f:(fun (interface_ident, symbol) ->
        let name = Ident.name (Symbol.to_name symbol) in
        let origin =
          Diagnostics.origin diagnostics
            ~member:(QualIdent.to_string interface_ident ^ "." ^ name)
            ~default:(QualIdent.to_string interface_ident)
        in
        Diagnostics.set_origin diagnostics
          ~member:(QualIdent.to_string module_ident ^ "." ^ name)
          origin;
        Option.map
          (SymbolReference.declaration_text
             ~source_content:(Diagnostics.source_content diagnostics)
             symbol)
          ~f:(fun text ->
            let member_loc =
              match symbol with
              | CallDef { call_decl; _ } -> Ident.to_loc call_decl.call_decl_name
              | symbol -> Symbol.to_loc symbol
            in
            { Diagnostics.Annotations.origin; text; member_loc }))
  in
  if not (List.is_empty members) then
    Diagnostics.record_annotation diagnostics (InheritedMembers { module_loc; members })

(** Records for the editor that [member] inherits the contract of [orig_decl], the member
    of interface [source], with the clauses as written there and the interface's
    parameters renamed to the member's, see [renamed_clause_text]. *)
let record_inherited_contract ~diagnostics ~(member : ident) ~(source : qual_ident)
    ~source_loc ~(renaming : (var_decl * var_decl) list) (orig_decl : Callable.call_decl)
    =
  let clause keyword (spec : Stmt.spec) =
    let form_loc = Expr.to_loc spec.spec_form in
    Option.bind
      (Diagnostics.source_content diagnostics (Loc.file_name form_loc))
      ~f:(fun content ->
        (* A clause with triggers starts at the brace before the first one. *)
        let span_start =
          match spec.spec_trigs with
          | (trigger :: _) :: _ ->
              String.rindex_from content (Loc.start_index (Expr.to_loc trigger)) '{'
          | _ -> Some (Loc.start_index form_loc)
        in
        let span_end = Loc.end_index form_loc in
        Option.bind span_start ~f:(fun span_start ->
            if span_start < 0 || span_end > String.length content || span_start > span_end
            then None
            else
              let text =
                renamed_clause_text ~content ~span_start ~span_end ~renaming
                  (spec.spec_form :: List.concat spec.spec_trigs)
              in
              Some { Diagnostics.Annotations.keyword; text; clause_loc = form_loc }))
  in
  let bound_clause =
    Option.bind (Callable.opens_clause orig_decl) ~f:(fun clause ->
        let clause_loc = clause.bound_loc in
        Option.bind
          (Diagnostics.source_content diagnostics (Loc.file_name clause_loc))
          ~f:(fun content ->
            let span_start = Loc.start_index clause_loc + String.length "opens" in
            let span_end = Loc.end_index clause_loc in
            if span_end > String.length content || span_start > span_end then None
            else
              let exprs = List.concat_map clause.bound_entries ~f:snd in
              let text =
                renamed_clause_text ~content ~span_start ~span_end ~renaming exprs
                |> String.strip
              in
              Some { Diagnostics.Annotations.keyword = "opens"; text; clause_loc }))
  in
  let clauses =
    List.filter_map orig_decl.call_decl_precond ~f:(clause "requires")
    @ List.filter_map orig_decl.call_decl_postcond ~f:(clause "ensures")
    @ Option.to_list bound_clause
  in
  if not (List.is_empty clauses) then
    Diagnostics.record_annotation diagnostics
      (InheritedContract
         {
           member_loc = Ident.to_loc member;
           source =
             Printf.sprintf !"%{QualIdent}.%{Ident}" source orig_decl.call_decl_name;
           source_loc;
           clauses;
         })
