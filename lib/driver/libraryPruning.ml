(** Drops the top-level modules of the standard library that a program cannot use, so that
    they are neither type-checked nor elaborated and lowered: before type checking, by the
    names the program's source spells, and before elaboration, by what the type-checked
    units reference. The checker's dependency analysis still decides what reaches the
    solver. *)

open Base
open Ast

(** The top-level library module that [name] may refer to: its first part, after an
    optional [Library]. *)
let library_key (name : QualIdent.t) =
  match List.map (QualIdent.to_list name) ~f:Ident.name with
  | first :: name :: _ when String.equal first (Ident.name Predefs.lib_ident) -> Some name
  | name :: _ -> Some name
  | [] -> None

let arg_refs acc = function
  | Module.ModArg name -> Set.add acc name
  | TypeArg typ -> Type.symbols ~acc typ

let application_refs acc application =
  List.fold
    (Module.application_args application)
    ~init:(Set.add acc (Module.application_target application))
    ~f:arg_refs

let instance_refs acc (instance : Module.module_inst) =
  let acc = Set.add acc instance.mod_inst_type in
  let acc = Option.fold instance.mod_inst_def ~init:acc ~f:application_refs in
  List.fold instance.mod_inst_shared ~init:acc ~f:(fun acc (generated, shared) ->
      Set.add (Set.add acc generated) shared)

let var_refs acc (var : Type.var_decl) = Type.symbols ~acc var.var_type

(* Every name that [symbol] references, a superset of those it depends on. *)
let rec symbol_refs acc (symbol : Module.symbol) =
  match symbol with
  | ModDef md -> module_refs acc md
  | ModInst instance -> instance_refs acc instance
  | TypeDef typ ->
      Option.fold typ.type_def_expr ~init:acc ~f:(fun acc expr -> Type.symbols ~acc expr)
  | ConstrDef constr ->
      List.fold constr.constr_args
        ~init:(Type.symbols ~acc constr.constr_return_type)
        ~f:var_refs
  | DestrDef destr ->
      Type.symbols ~acc:(Type.symbols ~acc destr.destr_arg) destr.destr_return_type
  | FieldDef field ->
      let acc = Type.symbols ~acc field.field_type in
      let acc = Option.fold field.field_alias ~init:acc ~f:Set.add in
      Option.fold field.field_constraint ~init:acc ~f:Set.add
  | MaskDef mask -> List.fold mask.mask_formals ~init:acc ~f:var_refs
  | VarDef var ->
      let acc = var_refs acc var.var_decl in
      Option.fold var.var_init ~init:acc ~f:(fun acc expr -> Expr.symbols ~acc expr)
  | CallDef callable ->
      let decl = callable.call_decl in
      List.fold
        (decl.call_decl_formals @ decl.call_decl_returns)
        ~init:(Set.union acc (Callable.symbols callable))
        ~f:var_refs

and module_refs acc (md : Module.t) =
  let decl = md.mod_decl in
  let acc = Set.union acc decl.mod_decl_interfaces in
  let acc = Option.fold decl.mod_decl_sealed_target ~init:acc ~f:Set.add in
  let acc = List.fold (Module.formals decl) ~init:acc ~f:instance_refs in
  let acc =
    List.fold decl.mod_decl_returns ~init:acc ~f:(fun acc (parent, args) ->
        List.fold args ~init:(Set.add acc parent) ~f:arg_refs)
  in
  List.fold md.mod_def ~init:acc ~f:instr_refs

(* The prelude's imports are left out: what a program uses of them shows elsewhere. *)
and instr_refs acc = function
  | Module.Import import ->
      if import.import_prelude then acc else Set.add acc import.import_name
  | SymbolDef symbol -> symbol_refs acc symbol

let no_refs = Set.empty (module QualIdent)

type library = {
  modules : (string, Module.symbol list) Hashtbl.t;  (** The top-level modules, by name *)
  imported : (string, string list) Hashtbl.t;
      (** For each name imported at the top level, the modules it is imported from *)
}

let library_of ~modules (library : Module.t) =
  let imported = Hashtbl.create (module String) in
  List.iter library.mod_def ~f:(function
    | Module.Import { import_name; _ } when QualIdent.is_qualified import_name ->
        Option.iter (library_key import_name) ~f:(fun source ->
            Hashtbl.add_multi imported
              ~key:(Ident.name (QualIdent.unqualify import_name))
              ~data:source)
    | _ -> ());
  let modules = Hashtbl.of_alist_multi (module String) modules in
  { modules; imported }

(* The top-level modules that [refs] may refer to. *)
let referenced library refs =
  Set.fold refs ~init:[] ~f:(fun keys name ->
      let keys =
        if QualIdent.is_qualified name then keys
        else Hashtbl.find_multi library.imported (Ident.name name.qual_base) @ keys
      in
      match library_key name with
      | Some key when Hashtbl.mem library.modules key -> key :: keys
      | _ -> keys)

(* The modules reachable from [roots]. *)
let reachable library roots =
  let rec close kept = function
    | [] -> kept
    | name :: todo when Set.mem kept name || not (Hashtbl.mem library.modules name) ->
        close kept todo
    | name :: todo ->
        let refs =
          List.fold (Hashtbl.find_exn library.modules name) ~init:no_refs ~f:symbol_refs
        in
        close (Set.add kept name) (List.rev_append (referenced library refs) todo)
  in
  close (Set.empty (module String)) roots

(* The roots that do not depend on the program: [roots], what [units] reference, and what
   the library's own top-level members other than modules reference. *)
let fixed_roots library ~roots ~units (md : Module.t) =
  let refs =
    List.fold md.mod_def
      ~init:(Set.of_list (module QualIdent) roots)
      ~f:(fun acc -> function
        | Module.SymbolDef (ModDef _ | ModInst _) | Import _ -> acc
        | SymbolDef symbol -> symbol_refs acc symbol)
  in
  referenced library (List.fold units ~init:refs ~f:module_refs)

(* [md] restricted to the top-level modules [kept] says, and the imports from them. *)
let restrict library ~kept (md : Module.t) =
  let keep_module name = (not (Hashtbl.mem library.modules name)) || kept name in
  let keep = function
    | Module.SymbolDef ((ModDef _ | ModInst _) as symbol) ->
        keep_module (Ident.name (Symbol.to_name symbol))
    | Import import -> Option.for_all (library_key import.import_name) ~f:keep_module
    | SymbolDef _ -> true
  in
  { md with mod_def = List.filter md.mod_def ~f:keep }

let log_dropped phase library kept =
  Logs.debug (fun m ->
      m "LibraryPruning: dropped before %s: %s" phase
        (Hashtbl.keys library.modules
        |> List.filter ~f:(fun name -> not (Set.mem kept name))
        |> List.sort ~compare:String.compare
        |> String.concat ~sep:" "))

(** Before type checking: the parsed library unit [md] without the top-level modules that
    the program whose source spells [tokens] cannot reach, and whether a top-level module
    is kept. Reachability starts from the library modules the program names, or whose
    names [prelude] makes usable without naming them, from [roots] and from what [units]
    reference. *)
let prune_parsed ~tokens ~prelude ~roots ~units (md : Module.t) =
  let modules =
    List.filter_map md.mod_def ~f:(function
      | Module.SymbolDef ((ModDef _ | ModInst _) as symbol) ->
          Some (Ident.name (Symbol.to_name symbol), symbol)
      | _ -> None)
  in
  let library = library_of ~modules md in
  let names = Hash_set.create (module String) in
  Hash_set.iter tokens ~f:(fun token ->
      List.iter (String.split token ~on:'.') ~f:(Hash_set.add names));
  let spelled fragment =
    Hash_set.exists tokens ~f:(fun token -> String.is_substring token ~substring:fragment)
  in
  (* A prelude name is usable when the source spells a fragment of it, as `[` of `_[_]`. *)
  let prelude_roots =
    List.filter_map prelude ~f:(function
      | [ source; name ]
        when List.exists (String.split name ~on:'_') ~f:(fun fragment ->
                 (not (String.is_empty fragment)) && spelled fragment) ->
          Some source
      | _ -> None)
  in
  let named = List.filter (Hashtbl.keys library.modules) ~f:(Hash_set.mem names) in
  let kept =
    reachable library (named @ prelude_roots @ fixed_roots library ~roots ~units md)
  in
  log_dropped "type checking" library kept;
  ( restrict library ~kept:(Set.mem kept) md,
    fun name -> (not (Hashtbl.mem library.modules name)) || Set.mem kept name )

(** Before elaboration: the type-checked library unit [md] without the top-level modules
    that neither [units] nor [roots] reach. The library's modules are looked up in [tbl],
    which also holds the instances that type checking generated in the library. *)
let prune_typed ~roots ~units (tbl : SymbolTbl.t) (md : Module.t) =
  let lib_name = Ident.name Predefs.lib_ident in
  let modules =
    Map.to_alist tbl.tbl_symbols
    |> List.filter_map ~f:(fun (name, symbol) ->
        match (List.map (QualIdent.to_list name) ~f:Ident.name, symbol) with
        | [ first; name ], (Module.ModDef _ | ModInst _) when String.equal first lib_name
          ->
            Some (name, symbol)
        | _ -> None)
  in
  let library = library_of ~modules md in
  let kept = reachable library (fixed_roots library ~roots ~units md) in
  log_dropped "elaboration" library kept;
  restrict library ~kept:(Set.mem kept) md
