open Base
open AstDef
open Util

(* Captured before [open Rewriter] below, which brings [Rewriter.Logs] into scope
   unqualified and would otherwise shadow the real logging library here. *)
module Stdlib_logs = Logs
open Rewriter

(* DisambiguationTbl is used in disambiguating local idents in StmtTyping.
   Its definition lives in disambiguationTbl.ml, below Rewriter -- see the comment
   there for why. This re-export keeps ProgUtils.DisambiguationTbl working as before. *)
module DisambiguationTbl = DisambiguationTbl

(** Whether a comprehension body admits array map encoding: Boolean combinations or
    numeric widening of entries at the bound index. *)
let rec is_pointwise_body (x : ident) (body : expr) : bool =
  let mentions_x e = Map.mem (AstDef.Expr.signature e) (QualIdent.from_ident x) in
  let is_x = function
    | AstDef.Expr.App (Var y, [], _) -> QualIdent.equal y (QualIdent.from_ident x)
    | _ -> false
  in
  let is_bool e =
    match AstDef.Expr.to_type e with AstDef.Type.App (Bool, [], _) -> true | _ -> false
  in
  match body with
  | App (ToReal, [ App (MapLookUp, [ m; index ], _) ], _) when is_x index ->
      not (mentions_x m)
  | App ((And | Or | Not | Impl), args, _) ->
      Base.List.for_all args ~f:(is_pointwise_body x)
  | App (MapLookUp, [ m; index ], _) when is_x index -> is_bool body && not (mentions_x m)
  | e -> is_bool e && not (mentions_x e)

(** The map [m] if [e] is its entry [m[x]] at the bound index [x]. *)
let entry_map_at (x : ident) (e : expr) : expr option =
  match e with
  | App (MapLookUp, [ m; App (Var y, [], _) ], _)
    when QualIdent.equal y (QualIdent.from_ident x)
         && not (Map.mem (AstDef.Expr.signature m) (QualIdent.from_ident x)) ->
      Some m
  | _ -> None

let is_entry_at (x : ident) (e : expr) : bool = Base.Option.is_some (entry_map_at x e)

(** Whether a comprehension body applies a function to entries at the bound index [x] and
    to terms without [x], at least one of them an entry: it is encoded by applying the
    function pointwise with an array map combinator. *)
let is_map_application (x : ident) (body : expr) : bool =
  let mentions_x e = Map.mem (AstDef.Expr.signature e) (QualIdent.from_ident x) in
  match body with
  | App (Var _, (_ :: _ as args), _) ->
      Base.List.exists args ~f:(is_entry_at x)
      && Base.List.for_all args ~f:(fun arg -> is_entry_at x arg || not (mentions_x arg))
  | _ -> false

let sealed_impl_suffix = AstDef.Module.sealed_impl_suffix

(** The name of a module as written in the program: [M] for the module [M$Impl] holding
    the definitions of a sealed module [M]. *)
let source_module_name (name : ident) : ident =
  match String.chop_suffix name.ident_name ~suffix:sealed_impl_suffix with
  | Some base -> Ident.with_name name base
  | None -> name

let serialize (s : string) : string =
  let s =
    String.map s ~f:(function
      | '.' -> '_'
      | '[' -> '\''
      | ']' -> '\''
      | '(' -> '*'
      | ')' -> '*'
      | ' ' -> '_'
      (* | '\'' -> '#' *)
      | c -> c)
  in
  s

let frac_field_to_frac_mod_ident ~loc field_name field_tp =
  Ident.make loc (serialize ("Frac$" ^ Ident.to_string field_name)) 0

let frac_field_to_frac_mod_qual_ident ~loc field_name_qi field_tp =
  let frac_mod_ident =
    frac_field_to_frac_mod_ident ~loc (QualIdent.unqualify field_name_qi) field_tp
  in
  let frac_mod_path = QualIdent.from_list (QualIdent.path field_name_qi) in

  QualIdent.append frac_mod_path frac_mod_ident

let is_field_def_real_heap ~(printers : Rewriter.printers) (fld : AstDef.Module.field_def)
    : bool =
  Stdlib_logs.debug (fun m ->
      m "ProgUtils.is_field_def_real_heap: fld.field_type: %a" printers.pr_type
        fld.field_type);

  match fld.field_type with
  | App (Fld, [ App (Var qi, [], _) ], _) ->
      let second_last_qi = QualIdent.unqualify (QualIdent.pop qi) in
      Ident.(
        second_last_qi
        = frac_field_to_frac_mod_ident ~loc:Loc.dummy fld.field_name fld.field_type)
  | _ -> false

let pred_to_ra_mod_ident ~loc pred_ident =
  Ident.make loc (serialize ("PredHeapRA$" ^ Ident.to_string pred_ident)) 0

let au_to_ra_mod_ident ~loc call_ident =
  Ident.make loc (serialize ("AtomicProcHeapRA$" ^ Ident.to_string call_ident)) 0

let callable_au_token_ident ~loc callable_ident =
  Ident.make loc (serialize ("au_token$" ^ Ident.to_string callable_ident)) 0

(** The ghost local of an atomic procedure that holds its implicit parameter [x] as it was
    when the procedure committed. *)
let au_committed_ident ~loc (x : Ident.t) =
  Ident.make loc (serialize (Ident.to_string x ^ "$committed")) 0

(** The implicit parameters of an atomic procedure that its ordinary postconditions see as
    they were when it committed: those they mention that no ordinary precondition does, as
    its private postconditions. *)
let committed_implicits (decl : AstDef.Callable.call_decl) : AstDef.Type.var_decl list =
  let mentioned specs =
    Base.List.fold specs
      ~init:(Set.empty (module Ident))
      ~f:(fun names (spec : AstDef.Stmt.spec) ->
        if spec.spec_atomic then names
        else Set.union names (AstDef.Expr.local_vars spec.spec_form))
  in
  if not (AstDef.Callable.is_atomic decl) then []
  else
    let in_pre = mentioned decl.call_decl_precond in
    let in_post = mentioned decl.call_decl_postcond in
    Base.List.filter decl.call_decl_formals ~f:(fun (formal : AstDef.Type.var_decl) ->
        formal.var_implicit
        && Set.mem in_post formal.var_name
        && not (Set.mem in_pre formal.var_name))

let find_highest_valid_scope_qi loc (qi : qual_ident) : qual_ident t =
  let open Syntax in
  (*Logs.debug (fun m ->
      m "ProgUtils.find_highest_valid_scope_qi: qi = %a"
        AstDef.QualIdent.pr qi);*)
  let rec find_highest_valid_scope_qi' (qi : qual_ident) : qual_ident t =
    (* starting from the current scope, keeps going up till it reaches an abstract scope. Not ideal, since it does not take into account the actual qual_ident `qi` being looked up. *)
    match qi.qual_path with
    | [] -> return (QualIdent.from_ident AstDef.Predefs.prog_ident)
    | _ ->
        let* current_scope = current_scope in
        if current_scope.scope_is_abstract then return current_scope.scope_id
        else find_highest_valid_scope_qi' (QualIdent.pop current_scope.scope_id)
    (* let* tbl = get_table in
       let scope = SymbolTbl.get_scope_exn (QualIdent.pop qi) tbl in

       if scope.scope_is_abstract then
         return (QualIdent.pop qi)
       else
         find_highest_valid_scope_qi' (QualIdent.pop qi) *)
    (* let* symbol = find_and_reify loc (QualIdent.pop qi) in
       match symbol with
       | ModDef m ->
         (* Logs.debug (fun mm -> mm "ProgUtils.find_highest_valid_scope_qi: Found module definition = %a" AstDef.Module.pr m);
         if m.mod_decl.mod_decl_is_interface || not (Base.List.is_empty m.mod_decl.mod_decl_formals) then
           return (QualIdent.pop qi)
         else
           find_highest_valid_scope_qi' (QualIdent.pop qi) *)

         let qual_base_is_a_formal = Base.List.fold m.mod_decl.mod_decl_formals ~init:false ~f:(fun acc formal -> acc || Ident.equal formal.mod_inst_name qi.qual_base) in
         (* replace with List.exists *)

         if qual_base_is_a_formal then
           return (QualIdent.pop qi)
         else
           find_highest_valid_scope_qi' (QualIdent.pop qi)

       | _ -> Error.error loc "Rewriter.find_highest_valid_scope_qi: Expected module definition." *)
  in

  let* highest_valid_scope = find_highest_valid_scope_qi' qi in

  (*Logs.debug (fun m ->
      m "ProgUtils.find_highest_valid_scope_qi: Found scope = %a"
        AstDef.QualIdent.pr highest_valid_scope);*)
  return highest_valid_scope

let find_highest_valid_scope_type_expr loc (tp : type_expr) : qual_ident option t =
  let open Syntax in
  (* Logs.debug (fun m -> m "ProgUtils.find_highest_valid_scope_type_expr: tp = %a" AstDef.Type.pr tp); *)
  let rec find_highest_valid_scope_type_expr' (tp : type_expr) : qual_ident list t =
    match tp with
    | App (constr, tp_expr_list, _) ->
        let* valid_scopes_list =
          List.fold_left tp_expr_list ~init:[] ~f:(fun acc tp_expr ->
              let* scopes = find_highest_valid_scope_type_expr' tp_expr in
              return (scopes @ acc))
        in

        let+ valid_scopes_list =
          match constr with
          | Var qi ->
              let+ qi_scope = find_highest_valid_scope_qi loc qi in
              qi_scope :: valid_scopes_list
          | _ -> return valid_scopes_list
        in

        valid_scopes_list
  in

  let+ valid_scopes_list = find_highest_valid_scope_type_expr' tp in

  (* Logs.debug (fun m -> m "ProgUtils.find_highest_valid_scope_type_expr: valid_scopes_list = %a" (Print.pr_list_comma AstDef.QualIdent.pr) valid_scopes_list); *)
  Base.List.fold valid_scopes_list ~init:(Some AstDef.Predefs.prog_qual_ident)
    ~f:(fun qi scope ->
      let open Util.Option.Syntax in
      let rec compute_longer_qi q1 q2 =
        match (q1, q2) with
        | [], _ -> Some q2
        | _, [] -> Some q1
        | x :: xs, y :: ys ->
            if not (Ident.equal x y) then None
            else
              let+ longer_qi = compute_longer_qi xs ys in
              x :: longer_qi
      in

      let* qi_unwrapped = qi in
      let+ new_qi =
        compute_longer_qi (QualIdent.to_list qi_unwrapped) (QualIdent.to_list scope)
      in

      (* Logs.debug (fun m -> m "ProgUtils.find_highest_valid_scope_type_expr: scope_found = %a" AstDef.QualIdent.pr (QualIdent.from_list new_qi)); *)
      QualIdent.from_list new_qi)

let tp_mod_ident_prefix = "TypeMod$$"

(** [id], named for a module wrapping [tp], shown as [tp], which it stands for as a type
    through its rep type [rep]. *)
let with_type_display ~(rep : ident) (tp : AstDef.type_expr) (id : ident) : ident =
  Ident.with_display ~text:(AstDef.Type.to_string_user tp) ~rep:(Ident.name rep) id

(** Introduces a module implementing Library.ValueConstraint for the field [field_name]
    with values of type [tp] and the constraint [constr]: its `holds(x)` is `constr(x)`.
    ~f is expected to be Typing.check_symbol. *)
let intros_constraint_module ~(loc : location)
    ~(f : AstDef.Module.symbol -> AstDef.Module.symbol t) (field_name : ident)
    (tp : AstDef.type_expr) (constr : qual_ident) : qual_ident t =
  let rep = Predefs.lib_type_rep_type_ident in
  let rep_type = AstDef.Type.mk_var ~loc (QualIdent.from_ident rep) in
  let x = Ident.make loc "x" 0 and ret = Ident.make loc "ret" 0 in
  let var_decl name typ = AstDef.Type.mk_var_decl ~loc name typ in
  let holds =
    let decl =
      AstDef.Callable.mk_call_decl ~kind:Func
        ~name:Predefs.lib_value_constraint_holds_ident ~loc
        ~formals:[ var_decl x rep_type ]
        ~returns:[ var_decl ret AstDef.Type.bool ]
        ~precond:[] ~postcond:[] ~contract_ext:[] ~loc_params:[] ()
    in
    let body =
      AstDef.Expr.mk_app ~loc ~typ:AstDef.Type.bool (Var constr)
        [ AstDef.Expr.mk_var ~typ:rep_type (QualIdent.from_ident x) ]
    in
    { AstDef.Callable.call_decl = decl; call_def = FuncDef { func_body = Some body } }
  in
  let mod_decl =
    {
      AstDef.Module.mod_decl_name =
        Ident.make loc (serialize ("Constraint$" ^ Ident.to_string field_name)) 0;
      mod_decl_parameters = AstDef.Module.Structure;
      mod_decl_sealed_target = None;
      mod_decl_mask_contract = None;
      mod_decl_instance_subst = [];
      mod_decl_returns = [ (Predefs.lib_value_constraint_mod_qual_ident, []) ];
      mod_decl_is_sealed = false;
      mod_decl_interfaces = Set.empty (module QualIdent);
      mod_decl_rep = Some rep;
      mod_decl_is_ra = false;
      mod_decl_is_interface = false;
      mod_decl_status = MachineFree;
      mod_decl_loc = loc;
    }
  in
  let mod_def : AstDef.Module.module_instr list =
    [
      SymbolDef
        (TypeDef
           {
             type_def_name = rep;
             type_def_expr = Some tp;
             type_def_rep = true;
             type_def_loc = loc;
             type_def_is_free = false;
           });
      SymbolDef (CallDef holds);
    ]
  in
  introduce_typecheck_symbol ~loc ~f (AstDef.Module.ModDef { mod_decl; mod_def })

(** Takes a type expression `tp` and introduces a module that implements Library.Type
    whose rep type T is `tp`. ~f here is expected to be Typing.check_symbol, but it's not
    hardcoded to prevent recursive dependencies *)
let intros_type_module ~(loc : location) ?scope
    ~(f : AstDef.Module.symbol -> AstDef.Module.symbol t) (tp : AstDef.type_expr) :
    qual_ident t =
  let open Rewriter.Syntax in
  let mod_decl =
    let mod_name =
      let mod_name_string = tp_mod_ident_prefix ^ AstDef.Type.to_string tp in
      Ident.fresh_shared loc (serialize mod_name_string)
      |> with_type_display ~rep:Predefs.lib_type_rep_type_ident tp
    in

    {
      AstDef.Module.mod_decl_name = mod_name;
      mod_decl_parameters = AstDef.Module.Structure;
      mod_decl_sealed_target = None;
      mod_decl_mask_contract = None;
      mod_decl_instance_subst = [];
      mod_decl_returns = [ (Predefs.lib_type_mod_qual_ident, []) ];
      mod_decl_is_sealed = false;
      mod_decl_interfaces = Set.empty (module QualIdent);
      mod_decl_rep = Some Predefs.lib_type_rep_type_ident;
      mod_decl_is_ra = false;
      mod_decl_is_interface = false;
      mod_decl_status = MachineFree;
      mod_decl_loc = loc;
    }
  in

  let (mod_def : AstDef.Module.module_instr list) =
    [
      SymbolDef
        (TypeDef
           {
             type_def_name = Predefs.lib_type_rep_type_ident;
             type_def_expr = Some tp;
             type_def_rep = true;
             type_def_loc = loc;
             type_def_is_free = false;
           });
    ]
  in

  let symbol = AstDef.Module.ModDef { mod_decl; mod_def } in

  (*Logs.debug (fun m ->
      m "ProgUtils.intros_type_module: symbol = %a" AstDef.Symbol.pr
        symbol);*)
  match scope with
  | None ->
      let+ typ_module_qi = introduce_typecheck_symbol ~loc ~f symbol in
      Stdlib_logs.debug (fun m ->
          m "ProgUtils.intros_type_module: qi = %a" QualIdent.pr typ_module_qi);
      typ_module_qi
  | Some scope_qi ->
      Stdlib_logs.debug (fun m ->
          m "ProgUtils.intros_type_module: scope_qual_iden = %a; symbol = %a" QualIdent.pr
            scope_qi Ident.pr
            (AstDef.Symbol.to_name symbol));
      let+ typ_module_qi = introduce_typecheck_symbol_at_scope' ~loc symbol scope_qi in

      Stdlib_logs.debug (fun m ->
          m "ProgUtils.intros_type_module: qi = %a" QualIdent.pr typ_module_qi);
      typ_module_qi

let is_ra_type (tp : AstDef.type_expr) : bool t =
  let open Syntax in
  let rec does_ident_implement_ra module_qident type_ident =
    let* symbol = find module_qident in
    Symbol.extract symbol ~f:(fun _ subst -> function
      | AstDef.Module.ModDef m ->
          return
            (m.mod_decl.mod_decl_is_ra
            &&
            match m.mod_decl.mod_decl_rep with
            | None -> false
            | Some id -> Ident.(id = type_ident))
      | ModInst mod_inst -> (
          let* is_ra = does_ident_implement_ra mod_inst.mod_inst_type type_ident in
          if is_ra then return true
          else
            match mod_inst.mod_inst_def with
            | None -> return false
            | Some application ->
                does_ident_implement_ra
                  (AstDef.Module.application_target application)
                  type_ident)
      | _ -> return false)
  in
  match tp with
  | App (Var qi, [], _) ->
      does_ident_implement_ra (QualIdent.pop qi) (QualIdent.unqualify qi)
  | _ -> return false

let field_get_ra_qual_iden (field : AstDef.Module.field_def) =
  let field_type =
    match field.field_type with
    | App (Fld, [ tp_expr ], _) -> tp_expr
    | _ -> Error.internal_error field.field_loc "expected a field definition"
  in
  match field_type with
  | App (Var qual_iden, [], _) -> QualIdent.pop qual_iden
  | _ ->
      Error.internal_error field.field_loc
        "expected the field type to be a type identifier"

let pred_get_ra_qual_iden pred_qual_iden =
  let open Syntax in
  let+ pred_fully_qual_iden = resolve pred_qual_iden in

  QualIdent.append
    (QualIdent.pop pred_fully_qual_iden)
    (pred_to_ra_mod_ident
       ~loc:(QualIdent.to_loc pred_qual_iden)
       (QualIdent.unqualify pred_fully_qual_iden))

let au_get_ra_qual_iden call_qual_iden =
  let open Syntax in
  let+ call_fully_qual_iden = resolve call_qual_iden in

  QualIdent.append
    (QualIdent.pop call_fully_qual_iden)
    (au_to_ra_mod_ident
       ~loc:(QualIdent.to_loc call_qual_iden)
       (QualIdent.unqualify call_fully_qual_iden))

let get_ra_rep_type (ra_qual_iden : qual_ident) : type_expr =
  AstDef.Type.mk_var
    (QualIdent.append ra_qual_iden (Ident.make (QualIdent.to_loc ra_qual_iden) "T" 0))

let get_ra_id (ra_qual_iden : qual_ident) : qual_ident =
  QualIdent.append ra_qual_iden (Ident.make (QualIdent.to_loc ra_qual_iden) "id" 0)

let get_ra_valid_fn_qual_ident (ra_qual_iden : qual_ident) : qual_ident =
  QualIdent.append ra_qual_iden (Ident.make (QualIdent.to_loc ra_qual_iden) "valid" 0)

let get_ra_comp_fn_qual_ident (ra_qual_iden : qual_ident) : qual_ident =
  QualIdent.append ra_qual_iden (Ident.make (QualIdent.to_loc ra_qual_iden) "comp" 0)

let get_ra_frame_fn_qual_ident (ra_qual_iden : qual_ident) : qual_ident =
  QualIdent.append ra_qual_iden (Ident.make (QualIdent.to_loc ra_qual_iden) "frame" 0)

let get_ra_fpu_allowed_qual_ident (ra_qual_iden : qual_ident) : qual_ident =
  QualIdent.append ra_qual_iden
    (Ident.make (QualIdent.to_loc ra_qual_iden) "fpuAllowed" 0)

(* ======================== *)

let field_utils_prefix = "FieldUtils$"
let pred_utils_prefix = "PredUtils$"
let au_utils_prefix = "AUUtils$"

let field_utils_module_ident field_ident : ident =
  Ident.make (Ident.to_loc field_ident)
    (serialize (field_utils_prefix ^ Ident.to_string field_ident))
    0

let pred_utils_module_ident pred_ident : ident =
  Ident.make (Ident.to_loc pred_ident)
    (serialize (pred_utils_prefix ^ Ident.to_string pred_ident))
    0

let au_utils_module_ident callable_ident : ident =
  Ident.make (Ident.to_loc callable_ident)
    (serialize (au_utils_prefix ^ Ident.to_string callable_ident))
    0

(** Whether [module_ident] is the chunk utilities module of a field, predicate or atomic
    update heap. *)
let is_heap_utils_module (module_ident : ident) =
  Base.List.exists [ field_utils_prefix; pred_utils_prefix; au_utils_prefix ]
    ~f:(fun prefix -> Base.String.is_prefix (Ident.name module_ident) ~prefix)

(** The ghost snapshot of the heaps that an abortable atomic call frames. *)
let abort_frame_prefix = "$abort_frame"

let is_abort_frame (ident : ident) =
  Base.String.is_prefix (Ident.name ident) ~prefix:abort_frame_prefix

(* ======================== *)

let get_field_utils_module field_name : qual_ident t =
  let open Syntax in
  let+ field_fully_qual_name = resolve field_name in

  QualIdent.make field_fully_qual_name.qual_path
    (field_utils_module_ident field_fully_qual_name.qual_base)

let get_pred_utils_module pred_name : qual_ident t =
  let open Syntax in
  let+ pred_fully_qual_name = resolve pred_name in

  QualIdent.make pred_fully_qual_name.qual_path
    (pred_utils_module_ident pred_fully_qual_name.qual_base)

let get_au_utils_module call_name : qual_ident t =
  let open Syntax in
  let+ call_fully_qual_name = resolve call_name in

  QualIdent.make call_fully_qual_name.qual_path
    (au_utils_module_ident call_fully_qual_name.qual_base)

(* ======================== *)

let heap_utils_rep_type_ident loc = Ident.make loc "T" 0

let get_field_utils_rep_type field_name : qual_ident t =
  let open Syntax in
  let+ field_utils_module = get_field_utils_module field_name in
  QualIdent.append field_utils_module
    (heap_utils_rep_type_ident (QualIdent.to_loc field_name))

let get_pred_utils_rep_type pred_name : qual_ident t =
  let open Syntax in
  let+ pred_utils_module = get_pred_utils_module pred_name in
  QualIdent.append pred_utils_module
    (heap_utils_rep_type_ident (QualIdent.to_loc pred_name))

let get_au_utils_rep_type call_name : qual_ident t =
  let open Syntax in
  let+ call_utils_module = get_au_utils_module call_name in
  QualIdent.append call_utils_module
    (heap_utils_rep_type_ident (QualIdent.to_loc call_name))

(* ======================== *)

let heap_utils_comp_chunk_ident loc = Ident.make loc "heapChunkComp" 0

let get_field_utils_comp field_name : qual_ident t =
  let open Syntax in
  let+ field_utils_module = get_field_utils_module field_name in
  QualIdent.append field_utils_module
    (heap_utils_comp_chunk_ident (QualIdent.to_loc field_name))

let get_pred_utils_comp pred_name : qual_ident t =
  let open Syntax in
  let+ pred_utils_module = get_pred_utils_module pred_name in
  QualIdent.append pred_utils_module
    (heap_utils_comp_chunk_ident (QualIdent.to_loc pred_name))

let get_au_utils_comp loc call_name : qual_ident t =
  let open Syntax in
  let+ call_utils_module = get_au_utils_module call_name in
  QualIdent.append call_utils_module
    (heap_utils_comp_chunk_ident (QualIdent.to_loc call_name))
(* ======================== *)

let heap_utils_frame_chunk_ident loc = Ident.make loc "heapChunkFrame" 0

let get_field_utils_frame field_name : qual_ident t =
  let open Syntax in
  let+ field_utils_module = get_field_utils_module field_name in
  QualIdent.append field_utils_module
    (heap_utils_frame_chunk_ident (QualIdent.to_loc field_name))

let get_pred_utils_frame pred_name : qual_ident t =
  let open Syntax in
  let+ pred_utils_module = get_pred_utils_module pred_name in
  QualIdent.append pred_utils_module
    (heap_utils_frame_chunk_ident (QualIdent.to_loc pred_name))

let get_au_utils_frame call_name : qual_ident t =
  let open Syntax in
  let+ call_utils_module = get_au_utils_module call_name in
  QualIdent.append call_utils_module
    (heap_utils_frame_chunk_ident (QualIdent.to_loc call_name))

(* ======================== *)

let heap_utils_valid_ident loc = Ident.make loc "valid" 0

let get_field_utils_valid field_name : qual_ident t =
  let open Syntax in
  let+ field_utils_module = get_field_utils_module field_name in
  QualIdent.append field_utils_module
    (heap_utils_valid_ident (QualIdent.to_loc field_name))

let get_pred_utils_valid pred_name : qual_ident t =
  let open Syntax in
  let+ pred_utils_module = get_pred_utils_module pred_name in
  QualIdent.append pred_utils_module (heap_utils_valid_ident (QualIdent.to_loc pred_name))

let get_au_utils_valid call_name : qual_ident t =
  let open Syntax in
  let+ call_utils_module = get_au_utils_module call_name in
  QualIdent.append call_utils_module (heap_utils_valid_ident (QualIdent.to_loc call_name))

(* ======================== *)

let heap_utils_valid_inhale_ident loc = Ident.make loc "validInhale" 0

let get_field_utils_valid_inhale field_name : qual_ident t =
  let open Syntax in
  let+ field_utils_module = get_field_utils_module field_name in
  QualIdent.append field_utils_module
    (heap_utils_valid_inhale_ident (QualIdent.to_loc field_name))

let get_pred_utils_valid_inhale loc pred_name : qual_ident t =
  let open Syntax in
  let+ pred_utils_module = get_pred_utils_module pred_name in
  QualIdent.append pred_utils_module
    (heap_utils_valid_inhale_ident (QualIdent.to_loc pred_name))

let get_au_utils_valid_inhale call_name : qual_ident t =
  let open Syntax in
  let+ call_utils_module = get_au_utils_module call_name in
  QualIdent.append call_utils_module
    (heap_utils_valid_inhale_ident (QualIdent.to_loc call_name))

(* ======================== *)

let heap_utils_heapchunk_compare_ident loc = Ident.make loc "heapChunkCompare" 0

let get_field_utils_heapchunk_compare field_name : qual_ident t =
  let open Syntax in
  let+ field_utils_module = get_field_utils_module field_name in
  QualIdent.append field_utils_module
    (heap_utils_heapchunk_compare_ident (QualIdent.to_loc field_name))

let get_pred_utils_heapchunk_compare pred_name : qual_ident t =
  let open Syntax in
  let+ pred_utils_module = get_pred_utils_module pred_name in
  QualIdent.append pred_utils_module
    (heap_utils_heapchunk_compare_ident (QualIdent.to_loc pred_name))

let get_au_utils_heapchunk_compare call_name : qual_ident t =
  let open Syntax in
  let+ call_utils_module = get_au_utils_module call_name in
  QualIdent.append call_utils_module
    (heap_utils_heapchunk_compare_ident (QualIdent.to_loc call_name))

(* ======================== *)

let heap_utils_id_ident loc = Ident.make loc "id" 0

let get_field_utils_id field_name : expr t =
  let open Syntax in
  let loc = QualIdent.to_loc field_name in
  let* field_utils_module = get_field_utils_module field_name in

  let* field = find field_name in
  let* field_elem_type = Symbol.reify_field_type loc field in

  let id_qual_ident = QualIdent.append field_utils_module (heap_utils_id_ident loc) in

  return @@ AstDef.Expr.mk_var id_qual_ident ~typ:field_elem_type

let get_pred_utils_id loc pred_name : expr t =
  let open Syntax in
  let loc = QualIdent.to_loc pred_name in
  let* pred_utils_module = get_pred_utils_module pred_name in

  let pred_elem_type_name =
    QualIdent.append pred_utils_module (heap_utils_rep_type_ident loc)
  in
  let pred_elem_type = AstDef.Type.mk_var pred_elem_type_name in

  let id_qual_ident = QualIdent.append pred_utils_module (heap_utils_id_ident loc) in

  return @@ AstDef.Expr.mk_var id_qual_ident ~typ:pred_elem_type

let get_au_utils_id loc call_name : expr t =
  let open Syntax in
  let loc = QualIdent.to_loc call_name in
  let* call_utils_module = get_au_utils_module call_name in

  let call_elem_type_name =
    QualIdent.append call_utils_module (heap_utils_rep_type_ident loc)
  in
  let call_elem_type = AstDef.Type.mk_var call_elem_type_name in

  let id_qual_ident = QualIdent.append call_utils_module (heap_utils_id_ident loc) in

  return @@ AstDef.Expr.mk_var id_qual_ident ~typ:call_elem_type

(* ======================== *)

let pred_ra_constr_qual_ident loc pred_name =
  let open Syntax in
  let* pred_ra_qual_iden = pred_get_ra_qual_iden pred_name in
  let loc = QualIdent.to_loc pred_name in
  let+ pred = find pred_name in
  match Symbol.orig_symbol pred with
  | AstDef.Module.CallDef c -> (
      match c.call_decl.call_decl_kind with
      | Pred ->
          QualIdent.append pred_ra_qual_iden AstDef.Predefs.lib_countAgreeRA_constr_ident
      | Invariant ->
          QualIdent.append pred_ra_qual_iden AstDef.Predefs.lib_agree_constr_ident
      | _ -> Error.internal_error loc "expected a predicate definition")
  | _ -> Error.internal_error loc "expected a predicate definition"

let au_ra_uncommitted_constr_qual_ident loc call_name =
  let open Syntax in
  let+ call_ra_qual_iden = au_get_ra_qual_iden call_name in

  QualIdent.append call_ra_qual_iden
    AstDef.Predefs.lib_atomic_token_uncommitted_constr_ident

let au_ra_committed_constr_qual_ident loc call_name =
  let open Syntax in
  let+ call_ra_qual_iden = au_get_ra_qual_iden call_name in

  QualIdent.append call_ra_qual_iden
    AstDef.Predefs.lib_atomic_token_committed_constr_ident

let pred_ra_count_destr_qual_ident loc pred_name =
  let open Syntax in
  let+ pred_ra_qual_iden = pred_get_ra_qual_iden pred_name in
  QualIdent.append pred_ra_qual_iden AstDef.Predefs.lib_countAgreeRA_destr1_ident

let pred_ra_val_destr_qual_ident loc pred_name =
  let open Syntax in
  let* pred_ra_qual_iden = pred_get_ra_qual_iden pred_name in
  let loc = QualIdent.to_loc pred_name in
  let+ pred = find pred_name in
  match Symbol.orig_symbol pred with
  | AstDef.Module.CallDef c -> (
      match c.call_decl.call_decl_kind with
      | Pred ->
          QualIdent.append pred_ra_qual_iden AstDef.Predefs.lib_countAgreeRA_destr2_ident
      | Invariant ->
          QualIdent.append pred_ra_qual_iden AstDef.Predefs.lib_agree_destr1_ident
      | _ -> Error.internal_error loc "expected a predicate definition")
  | _ -> Error.internal_error loc "expected a predicate definition"

let pred_param_types pred_name ~returns =
  let open Syntax in
  let* pred = find pred_name in

  match Symbol.orig_symbol pred with
  | AstDef.Module.CallDef c
    when Poly.(
           c.call_decl.call_decl_kind = Pred || c.call_decl.call_decl_kind = Invariant) ->
      let params =
        if returns then c.call_decl.call_decl_returns else c.call_decl.call_decl_formals
      in
      let types = Base.List.map params ~f:(fun var_decl -> var_decl.var_type) in
      if Base.List.is_empty (Symbol.subst pred) then return types
      else
        Symbol.extract pred ~f:(fun _ requalify _ ->
            List.map types ~f:(Type.rewrite_qual_idents ~f:requalify))
  | _ ->
      Error.internal_error
        (AstDef.QualIdent.to_loc pred_name)
        "expected a predicate definition"

let pred_in_types pred_name = pred_param_types pred_name ~returns:false
let pred_out_types pred_name = pred_param_types pred_name ~returns:true

let rec is_expr_pure (expr : expr) : (bool, 'a) t_ext =
  let open Syntax in
  match expr with
  | App (constr, expr_list, _) ->
      let* b1 =
        match constr with
        | Own | AUPred _ | AUPredCommit _ -> return false
        | Var qual_ident -> (
            if AstDef.QualIdent.is_local qual_ident then return true
            else
              let* _, symbol, _ = find qual_ident in
              match symbol with
              | CallDef c -> (
                  match c.call_decl.call_decl_kind with
                  | Func -> return true
                  | _ -> return false)
              | FieldDef _ -> return false
              | VarDef _ | ConstrDef _ | DestrDef _ -> return true
              | _ ->
                  Error.internal_error (AstDef.Expr.to_loc expr)
                    "expected a function or a variable")
        | _ -> return true
      in

      let* expr_list_pure = List.map expr_list ~f:is_expr_pure in
      let b2 = Base.List.fold_left ~init:true expr_list_pure ~f:( && ) in

      return (b1 && b2)
  | Binder (_binder, _var_decls, _trgs, expr, _) -> is_expr_pure expr

let get_data_destrs_from_constr (qual_ident : qual_ident) : qual_ident list t =
  let open Syntax in
  let* symbol = find_and_reify qual_ident in
  match symbol with
  | AstDef.Module.ConstrDef constr_def -> (
      let tp_name =
        match constr_def.constr_return_type with
        | App (Var qi, _, _) -> qi
        | _ ->
            Error.internal_error
              (AstDef.QualIdent.to_loc qual_ident)
              "expected a variable"
      in

      let* symbol = find tp_name in
      match Symbol.orig_symbol symbol with
      | AstDef.Module.TypeDef { type_def_expr = Some tp_expr; _ } -> (
          match tp_expr with
          | App (Data (_, variant_decls), [], _) -> (
              let variant_decl =
                Base.List.find variant_decls ~f:(fun variant_decl ->
                    Ident.equal variant_decl.variant_name qual_ident.qual_base)
              in

              match variant_decl with
              | None ->
                  Error.internal_error
                    (AstDef.QualIdent.to_loc qual_ident)
                    "expected a variant declaration"
              | Some variant_decl ->
                  return
                    (Base.List.map variant_decl.variant_args ~f:(fun var_decl ->
                         QualIdent.append (QualIdent.pop qual_ident) var_decl.var_name)))
          | _ ->
              Error.internal_error
                (AstDef.QualIdent.to_loc qual_ident)
                "expected a data type")
      | _ ->
          Error.internal_error
            (AstDef.QualIdent.to_loc qual_ident)
            "expected a type definition")
  | _ ->
      Error.internal_error
        (AstDef.QualIdent.to_loc qual_ident)
        "expected a constructor definition"

let expr_preds_mentioned (expr : AstDef.Expr.t) : (QualIdent.t list, 'a) t_ext =
  let open Syntax in
  let rec visit bound (expr : AstDef.Expr.t) =
    match expr with
    | App (constr, args, _) ->
        let* own =
          match constr with
          | ResourceView (PredicateResource pred) -> return [ pred ]
          | Var name when not (Set.mem bound name) -> (
              let+ _, (_, symbol, _) = resolve_and_find name in
              match symbol with
              | CallDef { call_decl = { call_decl_kind = Pred | Invariant; _ }; _ } ->
                  [ name ]
              | _ -> [])
          | _ -> return []
        in
        visit_many bound own args
    | Binder (_, vars, triggers, body, _) ->
        let bound =
          Base.List.fold vars ~init:bound ~f:(fun bound vd ->
              Set.add bound (QualIdent.from_ident vd.var_name))
        in
        visit_many bound [] (body :: Base.List.concat triggers)
  and visit_many bound initial exprs =
    List.fold_right exprs ~init:initial ~f:(fun expr acc ->
        let+ preds = visit bound expr in
        preds @ acc)
  in
  visit (Set.empty (module QualIdent)) expr

let stmt_preds_mentioned (s : AstDef.Stmt.t) : (QualIdent.t list, 'a) t_ext =
  let open Syntax in
  let rec stmt_preds_mentioned (s : AstDef.Stmt.t) : QualIdent.t list t =
    match s.stmt_desc with
    | Block b ->
        let* block_preds = List.map b.block_body ~f:stmt_preds_mentioned in

        return (Base.List.concat block_preds)
    | Loop l ->
        let* prebody_preds = stmt_preds_mentioned l.loop_prebody in
        (* let* test_preds = expr_preds_mentioned l.loop_test in *)
        let* postbody_preds = stmt_preds_mentioned l.loop_postbody in

        (* return (prebody_preds @ test_preds @ postbody_preds) *)
        return (prebody_preds @ postbody_preds)
    | Cond c ->
        (* let* test_preds = expr_preds_mentioned c.cond_test in *)
        let* then_preds = stmt_preds_mentioned c.cond_then in
        let* else_preds = stmt_preds_mentioned c.cond_else in

        (* return (test_preds @ then_preds @ else_preds) *)
        return (then_preds @ else_preds)
    | Basic s -> (
        match s with
        | Spec (_, sp) -> expr_preds_mentioned sp.spec_form
        | Use u -> return [ u.use_name ]
        | _ -> return [])
    | StmtExt _ -> return []
  in

  let* preds_list = stmt_preds_mentioned s in
  let preds_list = Base.List.dedup_and_sort preds_list ~compare:QualIdent.compare in

  return preds_list

(** If [interface_qi] resolves to a module/interface with a rep type, return its qualified
    name together with the rep type identifier; else [None]. *)
let resolve_rep_ident (interface_qi : qual_ident) : (qual_ident * ident) option t =
  let open Rewriter.Syntax in
  let+ resolved = Rewriter.resolve_and_find_opt interface_qi in
  match resolved with
  | Some (qi, symbol) -> (
      match Rewriter.Symbol.orig_symbol symbol with
      | AstDef.Module.ModDef m -> (
          match m.mod_decl.mod_decl_rep with
          | Some rep_ident -> Some (qi, rep_ident)
          | None -> None)
      | _ -> None)
  | None -> None

(** An interface's abstract members, as far as implicit instantiation is concerned:
    [FieldMember] is the single field it declares, [ModMember] an abstract module member.
    Any other abstract member makes the interface unusable as a field parameter's
    constraint -- a location argument supplies a field and nothing else. *)
type iface_member =
  | FieldMember of AstDef.Module.field_def
  | ModMember of AstDef.Module.module_inst
  | OtherMember of string * ident

let interface_members (interface_qi : qual_ident) : iface_member list t =
  let open Rewriter.Syntax in
  let+ resolved = Rewriter.resolve_and_find_opt interface_qi in
  match resolved with
  | Some (_, symbol) -> (
      match Rewriter.Symbol.orig_symbol symbol with
      | AstDef.Module.ModDef iface ->
          Base.List.filter_map iface.mod_def ~f:(function
            | AstDef.Module.SymbolDef (FieldDef ({ field_alias = None; _ } as fd)) ->
                Some (FieldMember fd)
            | SymbolDef (ModInst ({ mod_inst_def = None; _ } as mi)) ->
                Some (ModMember mi)
            | SymbolDef (FieldDef _ | ModInst _) -> None
            | SymbolDef symbol -> (
                (* Same notion of "must be supplied by an implementer" as
                   [non_rep_abstract_members]; see its comment. *)
                match AstDef.Symbol.free_status symbol with
                | UserFree -> None
                | NotFree | MachineFree -> (
                    match symbol with
                    | TypeDef { type_def_expr = None; _ }
                    | VarDef { var_decl = { var_const = true; _ }; var_init = None; _ }
                    | CallDef
                        {
                          call_def =
                            ProcDef { proc_body = None } | FuncDef { func_body = None };
                          call_decl =
                            { call_decl_kind = Proc | Func | Pred | Invariant; _ };
                          _;
                        } ->
                        Some
                          (OtherMember
                             (AstDef.Symbol.kind symbol, AstDef.Symbol.to_name symbol))
                    | _ -> None))
            | _ -> None)
      | _ -> [])
  | None -> []

(** If [interface_qi] declares exactly one field and no abstract member other than module
    members, return that field together with those module members -- the shape a location
    argument can solve (the field comes from the argument, the module members from the
    field's value type). [None] otherwise. *)
let resolve_field_interface (interface_qi : qual_ident) :
    (AstDef.Module.field_def * AstDef.Module.module_inst list) option t =
  let open Rewriter.Syntax in
  let+ members = interface_members interface_qi in
  let fields =
    Base.List.filter_map members ~f:(function FieldMember fd -> Some fd | _ -> None)
  in
  let others =
    Base.List.filter_map members ~f:(function
      | OtherMember (kind, id) -> Some (kind, id)
      | _ -> None)
  in
  match (fields, others) with
  | [ field ], [] ->
      Some
        ( field,
          Base.List.filter_map members ~f:(function ModMember mi -> Some mi | _ -> None)
        )
  | _ -> None

(** How a functor formal can be solved during implicit instantiation: from the types of
    the arguments, or from a field named by a location argument. *)
type formal_solver =
  | ByRepType of qual_ident * ident  (** the formal's interface and its rep type *)
  | ByField of qual_ident * AstDef.Module.field_def * AstDef.Module.module_inst list
      (** the formal's interface, its field, and its abstract module members *)

let classify_formal (formal : AstDef.Module.module_inst) : formal_solver option t =
  let open Rewriter.Syntax in
  let* rep = resolve_rep_ident formal.mod_inst_type in
  match rep with
  | Some (interface_qi, rep_ident) -> return (Some (ByRepType (interface_qi, rep_ident)))
  | None ->
      let* resolved = Rewriter.resolve_opt formal.mod_inst_type in
      let interface_qi = Base.Option.value resolved ~default:formal.mod_inst_type in
      let+ field_iface = resolve_field_interface formal.mod_inst_type in
      Base.Option.map field_iface ~f:(fun (field, mod_members) ->
          ByField (interface_qi, field, mod_members))

(** True iff [mod_decl] is a named functor, whose members a use site can instantiate
    implicitly; each call must determine its formals (see [classify_formal]). *)
let is_generic_functor (mod_decl : AstDef.Module.module_decl) : bool t =
  Rewriter.return (AstDef.Module.is_named_functor mod_decl)

(** Resolve [qi] and, if it names an uninstantiated generic functor (see
    [is_generic_functor]), return its fully qualified name together with its module
    definition; [None] otherwise -- including when [qi] fails to resolve, doesn't name a
    module, or names an instantiation of such a functor rather than the functor itself. *)
let resolve_generic_functor (qi : qual_ident) : (qual_ident * AstDef.Module.t) option t =
  let open Rewriter.Syntax in
  let* resolved = Rewriter.resolve_and_find_opt qi in
  match resolved with
  | None -> Rewriter.return None
  | Some (fully_qual_ident, symbol) -> (
      match Rewriter.Symbol.orig_symbol symbol with
      | AstDef.Module.ModDef _ when not (Rewriter.Symbol.is_module_instance symbol) ->
          let* reified = Rewriter.Symbol.reify symbol in
          begin match reified with
          | AstDef.Module.ModDef m ->
              let+ is_generic = is_generic_functor m.mod_decl in
              if is_generic then Some (fully_qual_ident, m) else None
          | _ -> return None
          end
      | _ -> Rewriter.return None)

let inst_mod_ident_prefix = "GenInst$$"

(** Delimiters and escaped characters remain distinct in canonical identity keys. *)
let canonical_module_name prefix components =
  let encode component =
    String.concat_map component ~f:(fun character ->
        if Char.is_alphanum character then String.of_char character
        else Printf.sprintf "_%02X" (Char.to_int character))
  in
  prefix ^ String.concat ~sep:"$$" (Base.List.map components ~f:encode)

let structural_qid_key qi =
  canonical_module_name "Q"
    (Base.List.concat_map (QualIdent.to_list qi) ~f:(fun id ->
         [ Ident.name id; Int.to_string id.Ident.ident_num ]))

let canonical_type_key =
  let _, _, _, _, _, _, _, _, _, to_string =
    AstDef.Type.make_printers_with ~names:AstDef.SourceNames.default
      ~qual_ident_to_string:structural_qid_key
      ~pr_type_ext:AstDef.Type.default_pr_type_ext
      ~type_ext_to_name:AstDef.Type.default_type_ext_to_name
  in
  to_string

(** Deterministic name for the module wrapping [tp] as an implementation of
    [interface_qual_ident]. Folds in the interface identity so the same type wrapped for
    two different interfaces doesn't collide/dedup. *)
let rep_module_name_string ~(interface_qual_ident : qual_ident) (tp : AstDef.type_expr) :
    string =
  canonical_module_name tp_mod_ident_prefix
    [ structural_qid_key interface_qual_ident; canonical_type_key tp ]

(** Like [intros_type_module], generalized to an arbitrary rep-typed interface: wraps [tp]
    in a canonical module implementing [interface_qual_ident] with rep type [tp]. Kept
    separate so [intros_type_module]'s existing [Library.Type]-only callers are
    unaffected. *)
let intros_rep_module ~(loc : location) ?scope
    ~(f : AstDef.Module.symbol -> AstDef.Module.symbol t)
    ~(interface_qual_ident : qual_ident) ~(rep_ident : ident) (tp : AstDef.type_expr) :
    qual_ident t =
  let mod_decl =
    let mod_name =
      Ident.make loc (rep_module_name_string ~interface_qual_ident tp) 0
      |> with_type_display ~rep:rep_ident tp
    in
    {
      AstDef.Module.mod_decl_name = mod_name;
      mod_decl_parameters = AstDef.Module.Structure;
      mod_decl_sealed_target = None;
      mod_decl_mask_contract = None;
      mod_decl_instance_subst = [];
      mod_decl_returns = [ (interface_qual_ident, []) ];
      mod_decl_is_sealed = false;
      mod_decl_interfaces = Set.empty (module QualIdent);
      mod_decl_rep = Some rep_ident;
      mod_decl_is_ra = false;
      mod_decl_is_interface = false;
      mod_decl_status = MachineFree;
      mod_decl_loc = loc;
    }
  in
  let (mod_def : AstDef.Module.module_instr list) =
    [
      SymbolDef
        (TypeDef
           {
             type_def_name = rep_ident;
             type_def_expr = Some tp;
             type_def_rep = true;
             type_def_loc = loc;
             type_def_is_free = false;
           });
    ]
  in
  let symbol = AstDef.Module.ModDef { mod_decl; mod_def } in
  match scope with
  | None -> introduce_typecheck_symbol ~loc ~f symbol
  | Some scope_qi -> introduce_typecheck_symbol_at_scope' ~loc symbol scope_qi

let largest_common_prefix_qi symbols =
  let program_symbols =
    Set.filter symbols ~f:(fun qi -> not (Predefs.is_library_qual_ident qi))
  in
  let symbols = if Set.is_empty program_symbols then symbols else program_symbols in
  begin match Set.count ~f:(fun _ -> true) symbols with
  | 0 -> Predefs.prog_qual_ident
  | 1 -> Set.choose symbols |> Base.Option.value_exn |> QualIdent.pop
  | _ ->
      (* pop the type ident from an arbitrary element; $Prog.M.Typ -> $Prog.M *)
      let initial_qi = QualIdent.pop (Set.choose_exn symbols) in

      let largest_common_prefix_qi =
        Set.fold symbols ~init:initial_qi ~f:(fun accum qi ->
            let rec common_prefix accum (l1 : ident list) (l2 : ident list) =
              match (l1, l2) with
              | [], _ | _, [] -> accum
              | q1 :: l1, q2 :: l2 when Ident.(q1 = q2) ->
                  common_prefix (accum @ [ q1 ]) l1 l2
              | q1 :: l1, q2 :: l2 -> accum
            in
            QualIdent.from_list
              (common_prefix [] (QualIdent.to_list accum) (QualIdent.to_list qi)))
      in

      largest_common_prefix_qi
  end

(** Compute (insertion_scope, reference_scope) for the modules synthesized when
    instantiating a functor whose arguments mention [symbols]: where to introduce them,
    and how to reference them from here. The two differ when [symbols] are reached through
    an abstract parameter. *)
let find_insertion_scope_for_symbols (symbols : (qual_ident, _) Set.t) :
    (qual_ident * qual_ident) t =
  let open Rewriter.Syntax in
  let largest_prefix = largest_common_prefix_qi symbols in
  (* The nearest enclosing scope of [qi] that is a scope of its own rather than an
     instance of a functor. *)
  let rec own_scope (qi : qual_ident) : qual_ident t =
    let* result = Rewriter.resolve_and_find_opt qi in
    match result with
    | Some (_, (declared, _, _)) when QualIdent.equal declared qi -> Rewriter.return qi
    | _ -> own_scope (QualIdent.pop qi)
  in
  (* [qi] may sit behind several nested abstract parameters (e.g. [ForkJoin.R.Result]),
     so keep popping and re-resolving until we land on a concrete scope. *)
  let rec find_concrete_scope (qi : qual_ident) : (qual_ident * qual_ident) t =
    let* result = Rewriter.resolve_and_find_opt qi in
    match result with
    | None ->
        Error.internal_error Loc.dummy
          "could not find a concrete scope for these type arguments"
    | Some (qi, ((name, symbol, _) as resolved)) ->
        let resolves_through_abstract_param =
          match symbol with
          | AstDef.Module.ModDef md ->
              md.mod_decl.mod_decl_is_interface && not (QualIdent.equal name qi)
          | _ -> false
        in
        if resolves_through_abstract_param then find_concrete_scope (QualIdent.pop qi)
          (* A member of a functor instance: synthesized modules belong beside the
             instance, since the functor has already been checked. Likewise for a library
             module used by the program. *)
        else if
          Rewriter.Symbol.is_instance resolved
          || AstDef.Predefs.is_library_qual_ident name
             && not (AstDef.Predefs.is_library_qual_ident qi)
        then
          let+ scope = own_scope qi in
          (scope, scope)
        else Rewriter.return (name, qi)
  in
  (* The arguments can depend on a deeper functor or abstract interface scope. *)
  let rec required_functor_scope qi =
    let* found = Rewriter.resolve_and_find_opt ~read_only:true qi in
    match found with
    | Some (_, symbol)
      when (not (Rewriter.Symbol.is_module_instance symbol))
           &&
           match Rewriter.Symbol.orig_symbol symbol with
           | AstDef.Module.ModDef { mod_decl; _ } ->
               mod_decl.mod_decl_is_interface || AstDef.Module.is_functor mod_decl
           | _ -> false ->
        let+ scope = find_concrete_scope qi in
        Some scope
    | _ when Base.List.is_empty (QualIdent.path qi) -> return None
    | _ -> required_functor_scope (QualIdent.pop qi)
  in
  let encloses outer inner =
    Base.List.is_prefix (QualIdent.to_list inner) ~prefix:(QualIdent.to_list outer)
      ~equal:Ident.equal
  in
  let* required =
    Rewriter.List.fold_left (Set.to_list symbols) ~init:None ~f:(fun required symbol ->
        let+ scope = required_functor_scope (QualIdent.pop symbol) in
        match (required, scope) with
        | None, scope | scope, None -> scope
        | Some (outer, _), Some (inner, _) when encloses outer inner -> scope
        | Some (inner, _), Some (outer, _) when encloses outer inner -> required
        | Some (left, _), Some (right, _) ->
            Error.type_error (QualIdent.to_loc symbol)
              (Printf.sprintf
                 !"Type arguments require incompatible scopes %{QualIdent} and \
                   %{QualIdent}"
                 left right))
  in
  let+ insertion, reference = find_concrete_scope largest_prefix in
  match required with
  | Some ((required_scope, _) as required) when not (encloses required_scope insertion) ->
      required
  | _ -> (insertion, reference)

let type_symbols (tps : AstDef.type_expr list) : (qual_ident, _) Set.t =
  Base.List.fold tps
    ~init:(Set.empty (module QualIdent))
    ~f:(fun acc tp -> Set.union acc (AstDef.Type.scope_symbols tp))

(** [find_insertion_scope_for_symbols] for a functor applied to bare types. *)
let find_insertion_scope_for_types (tps : AstDef.type_expr list) :
    (qual_ident * qual_ident) t =
  find_insertion_scope_for_symbols (type_symbols tps)

(** If [tp] is exactly `<M>.<rep_ident>` for some already-resolved module [M] that is
    fully instantiated and genuinely implements [interface_qual_ident] (not just a bare
    rep type), return [M]'s qualified name. Used by [get_or_intros_rep_module] to reuse an
    existing, fully-implemented module instead of synthesizing a rep-type-only stub for it
    -- synthesizing one would be unsound whenever [interface_qual_ident] requires more
    than a rep type (e.g. a resource algebra's [valid]/[comp]/etc.), since the stub is
    [MachineFree] and leaves every member beyond the rep type completely unconstrained. *)
let existing_module_for_rep_type ~(interface_qual_ident : qual_ident) ~(rep_ident : ident)
    (tp : AstDef.type_expr) : qual_ident option t =
  let open Rewriter.Syntax in
  match tp with
  | App (Var qi, [], _)
    when Ident.equal (QualIdent.unqualify qi) rep_ident
         && not (Base.List.is_empty (QualIdent.path qi)) -> (
      let mod_qi = QualIdent.pop qi in
      let* resolved = Rewriter.resolve_and_find_opt mod_qi in
      match resolved with
      | None -> return None
      | Some (mod_qi, mod_symbol) ->
          let interfaces, mod_is_instance =
            Rewriter.Symbol.extract mod_symbol ~f:(fun _ _subst -> function
              | AstDef.Module.ModDef mod_def ->
                  ( mod_def.mod_decl.mod_decl_interfaces,
                    AstDef.Module.is_structure mod_def.mod_decl
                    || Rewriter.Symbol.is_module_instance mod_symbol )
              | _ -> (Set.empty (module QualIdent), true))
          in
          if
            mod_is_instance
            && (QualIdent.equal mod_qi interface_qual_ident
               || Set.mem interfaces interface_qual_ident)
          then return (Some mod_qi)
          else return None)
  | _ -> return None

let non_rep_abstract_member ~(rep_ident : ident option) (symbol : AstDef.Module.symbol) :
    (string * ident) option =
  match AstDef.Symbol.free_status symbol with
  | UserFree -> None
  | NotFree | MachineFree ->
      let required =
        match symbol with
        | TypeDef { type_def_name; type_def_expr = None; _ } ->
            not
              (Base.Option.value_map rep_ident ~default:false
                 ~f:(Ident.equal type_def_name))
        | ModInst { mod_inst_def = None; _ } -> true
        | VarDef { var_decl = { var_const = true; _ }; var_init = None; _ } -> true
        | CallDef
            {
              call_def = ProcDef { proc_body = None } | FuncDef { func_body = None };
              call_decl = { call_decl_kind = Proc | Func | Pred | Invariant; _ };
              _;
            } ->
            true
        (* An implementation may leave a mask member to its default. *)
        | ModDef _ | ModInst _ | TypeDef _ | ConstrDef _ | DestrDef _ | FieldDef _
        | MaskDef _ | VarDef _ | CallDef _ ->
            false
      in
      Base.Option.some_if required
        (AstDef.Symbol.kind symbol, AstDef.Symbol.to_name symbol)

(** Names (with their symbol kind, e.g. "value"/"function") of [interface_qual_ident]'s
    abstract members other than its rep type [rep_ident] -- the members a bare type
    argument can never supply. Empty for interfaces that consist of nothing but a rep type
    (e.g. [Type]), which is exactly the case [intros_rep_module] is sound for; non-empty
    for interfaces like [ResourceAlgebra] that also require operations
    ([id]/[valid]/[comp]/...). Used to reject [intros_rep_module]'s stub before it is even
    created, rather than letting it fail later, confusingly, when the stub is found to
    still have those members abstract.

    Looks at the interface's members as originally declared (via
    [Rewriter.Symbol.orig_symbol], not [Rewriter.Symbol.reify]): reifying a symbol reached
    through a non-trivial substitution unconditionally marks every [CallDef] it contains
    as machine-free (see [Rewriter.Symbol.reify]), which would hide exactly the operations
    ([comp], [valid], ...) this check exists to find.

    A member counts as "must be supplied" unless its [free_status] is [UserFree] -- i.e.
    unless the source explicitly wrote `free` on it. [NotFree] (never marked free) and
    [MachineFree] both count: the entire standard library is force-marked [MachineFree]
    wholesale so it isn't re-verified per program (see the comment on [un_free_inherited]
    in [ModuleTyping.check]), which is indistinguishable, per member, from genuine
    freeness unless [UserFree] is checked for specifically. [Lemma]-kind callables
    (axioms) are excluded unconditionally: an interface's axioms never need to be supplied
    by an implementer, regardless of how they're marked. *)
let non_rep_abstract_members ~(interface_qual_ident : qual_ident) ~(rep_ident : ident) :
    (string * ident) list t =
  let open Rewriter.Syntax in
  let+ _, symbol = Rewriter.resolve_and_find interface_qual_ident in
  match Rewriter.Symbol.orig_symbol symbol with
  | AstDef.Module.ModDef iface ->
      Base.List.filter_map iface.mod_def ~f:(function
        | AstDef.Module.SymbolDef symbol ->
            non_rep_abstract_member ~rep_ident:(Some rep_ident) symbol
        | _ -> None)
  | _ -> []

(** Reuse a generated type adapter whose owner was rebased after its name was made. *)
let inherited_rep_module ~interface_qual_ident ~rep_ident ~reference_scope tp =
  let open Rewriter.Syntax in
  let* table = Rewriter.get_table in
  let rec contains_extension (AstDef.Type.App (head, args, _)) =
    let nested =
      match head with
      | AstDef.Type.TypeExt _ -> true
      | Data (_, variants) ->
          Base.List.exists variants ~f:(fun variant ->
              Base.List.exists variant.AstDef.Type.variant_args ~f:(fun argument ->
                  contains_extension argument.AstDef.Type.var_type))
      | _ -> false
    in
    nested || Base.List.exists args ~f:contains_extension
  in
  let canonical qi = SymbolTbl.identity ~preserve_abstract_owners:true qi table in
  let rec parents qi =
    if Base.List.is_empty (QualIdent.path qi) then []
    else
      let parent = QualIdent.pop qi in
      parent :: parents parent
  in
  let scopes =
    reference_scope
    :: Base.List.concat_map (Set.to_list (AstDef.Type.scope_symbols tp)) ~f:parents
    |> Base.List.dedup_and_sort ~compare:QualIdent.compare
  in
  let matching_member scope requalify = function
    | AstDef.Module.SymbolDef
        (ModDef
           { mod_decl = { mod_decl_name; mod_decl_rep = Some rep; _ } as decl; mod_def })
      when Ident.equal rep rep_ident
           && String.is_prefix (Ident.name mod_decl_name) ~prefix:tp_mod_ident_prefix
           && AstDef.Module.is_structure decl
           && Set.exists decl.mod_decl_interfaces ~f:(fun interface ->
               QualIdent.equal
                 (canonical (requalify interface))
                 (canonical interface_qual_ident)) ->
        let representation =
          Base.List.find_map mod_def ~f:(function
            | AstDef.Module.SymbolDef
                (TypeDef { type_def_name; type_def_expr = Some representation; _ })
              when Ident.equal type_def_name rep ->
                Some representation
            | _ -> None)
        in
        begin match representation with
        | None -> return None
        | Some representation ->
            let* representation =
              Rewriter.Type.rewrite_qual_idents ~f:requalify representation
            in
            let* representation = !Rewriter.expand_type_expr_ref representation in
            if
              contains_extension representation
              || contains_extension tp
              || not (AstDef.Type.equal representation tp)
            then return None
            else
              let candidate = QualIdent.append scope mod_decl_name in
              return
                (match SymbolTbl.resolve_and_find ~read_only:true candidate table with
                | Some (declared, target, _, _)
                  when (not (SymbolTbl.is_poisoned declared table))
                       && not (SymbolTbl.is_poisoned target table) ->
                    Some candidate
                | _ -> None)
        end
    | _ -> return None
  in
  Rewriter.List.fold_left scopes ~init:None ~f:(fun found scope ->
      match found with
      | Some _ -> return found
      | None ->
          begin match SymbolTbl.resolve_and_find ~read_only:true scope table with
          | Some (declared, _, AstDef.Module.ModDef definition, subst) ->
              let requalify = QualIdent.requalify (SymbolTbl.qid_subst subst) in
              let registered =
                if QualIdent.equal declared scope then
                  let scoped = SymbolTbl.goto_scope scope table in
                  SymbolTbl.get_scope_entries scoped.tbl_curr
                  |> Hashtbl.keys
                  |> Base.List.sort ~compare:Ident.compare
                  |> Base.List.filter_map ~f:(fun name ->
                      Base.Map.find table.tbl_symbols (QualIdent.append scope name)
                      |> Base.Option.map ~f:(fun symbol -> AstDef.Module.SymbolDef symbol))
                else []
              in
              Rewriter.List.fold_left (registered @ definition.mod_def) ~init:None
                ~f:(fun found member ->
                  match found with
                  | Some _ -> return found
                  | None -> matching_member scope requalify member)
          | _ -> return None
          end)

(** Get the module wrapping [tp] as an implementation of [interface_qual_ident] (with rep
    type [rep_ident]): reuses an existing module already implementing
    [interface_qual_ident] if [tp] happens to be exactly its rep type (see
    [existing_module_for_rep_type]), else an existing wrapper at the deterministic name
    (see [rep_module_name_string]) already in scope, else creates one via
    [intros_rep_module]. [insert_scope]/[reference_scope] are as computed by
    [find_insertion_scope_for_types]. *)
let get_or_intros_rep_module ~(loc : location)
    ~(f : AstDef.Module.symbol -> AstDef.Module.symbol t) ~(insert_scope : qual_ident)
    ~(reference_scope : qual_ident) ~(interface_qual_ident : qual_ident)
    ~(rep_ident : ident) (tp : AstDef.type_expr) : qual_ident t =
  let open Rewriter.Syntax in
  let* existing = existing_module_for_rep_type ~interface_qual_ident ~rep_ident tp in
  match existing with
  | Some mod_qi -> return mod_qi
  | None -> (
      let canonical_qi =
        QualIdent.append reference_scope
          (Ident.make loc (rep_module_name_string ~interface_qual_ident tp) 0
          |> with_type_display ~rep:rep_ident tp)
      in
      let* resolve_result = Rewriter.resolve_opt canonical_qi in
      let* existing =
        match resolve_result with
        | Some _ -> return (Some canonical_qi)
        | None ->
            inherited_rep_module ~interface_qual_ident ~rep_ident ~reference_scope tp
      in
      match existing with
      | Some existing -> return existing
      | None ->
          let* missing = non_rep_abstract_members ~interface_qual_ident ~rep_ident in
          let* () =
            match missing with
            | [] -> return ()
            | _ :: _ ->
                let* printers = Rewriter.current_printers in
                let missing_str =
                  Base.List.map missing ~f:(fun (kind, id) ->
                      Printf.sprintf "%s `%s`" kind (Ident.to_string id))
                  |> String.concat ~sep:", "
                in
                Error.type_error loc
                  (Printf.sprintf
                     !"`%s` cannot be used here as a type argument: interface \
                       %{QualIdent} requires more than a representation type -- it also \
                       declares %s, which a bare type does not supply. Pass a module \
                       that implements %{QualIdent} instead of a type here"
                     (Print.string_of_format printers.pr_type tp)
                     interface_qual_ident missing_str interface_qual_ident)
          in
          intros_rep_module ~loc ~scope:insert_scope ~f ~interface_qual_ident ~rep_ident
            tp)

(** Deterministic name for the module standing for [field_qi] as an implementation of
    [interface_qual_ident]. Keyed on (interface, field) rather than on types: two fields
    of the same type are different arguments. *)
let field_module_name_string ~(interface_qual_ident : qual_ident) (field_qi : qual_ident)
    : string =
  canonical_module_name "FieldMod$$"
    [ structural_qid_key interface_qual_ident; structural_qid_key field_qi ]

(** The field counterpart of [get_or_intros_rep_module]: get (or create) a module
    implementing [interface_qual_ident] whose field stands for [field_qi]. The manifest
    field is what makes this sound -- the adapter's field *is* the client's, so it keys on
    the same heap rather than getting one of its own. [mod_bindings] supplies the
    interface's abstract module members, solved by the caller from [field_qi]'s type. *)
let get_or_intros_field_module ~(loc : location) ~(insert_scope : qual_ident)
    ~(reference_scope : qual_ident) ~(interface_qual_ident : qual_ident)
    ~(field : AstDef.Module.field_def) ~(field_qi : qual_ident)
    ~(field_type : AstDef.type_expr) (mod_bindings : (ident * qual_ident) list) :
    qual_ident t =
  let open Rewriter.Syntax in
  let mod_ident =
    Ident.make loc (field_module_name_string ~interface_qual_ident field_qi) 0
    |> Ident.with_display ~text:(QualIdent.to_string_user field_qi)
  in
  let canonical_qi = QualIdent.append reference_scope mod_ident in
  let* resolve_result = Rewriter.resolve_opt canonical_qi in
  match resolve_result with
  | Some _ -> return canonical_qi
  | None ->
      let mod_decl =
        {
          AstDef.Module.mod_decl_name = mod_ident;
          mod_decl_parameters = AstDef.Module.Structure;
          mod_decl_sealed_target = None;
          mod_decl_mask_contract = None;
          mod_decl_instance_subst = [];
          mod_decl_returns = [ (interface_qual_ident, []) ];
          mod_decl_is_sealed = false;
          mod_decl_interfaces = Set.empty (module QualIdent);
          mod_decl_rep = None;
          mod_decl_is_ra = false;
          mod_decl_is_interface = false;
          mod_decl_status = MachineFree;
          mod_decl_loc = loc;
        }
      in
      let mod_defs =
        Base.List.map mod_bindings ~f:(fun (member_ident, target) ->
            AstDef.Module.SymbolDef
              (ModInst
                 (AstDef.Module.mk_mod_inst ~name:member_ident ~typ:target
                    ~def:(target, []) ~loc ())))
        @ [
            AstDef.Module.SymbolDef
              (FieldDef
                 { field with field_type; field_alias = Some field_qi; field_loc = loc });
          ]
      in
      let symbol = AstDef.Module.ModDef { mod_decl; mod_def = mod_defs } in
      let+ _ = Rewriter.introduce_typecheck_symbol_at_scope' ~loc symbol insert_scope in
      canonical_qi

(** An inherited canonical binding retains its synthesized name after substitution. *)
let inherited_canonical_application table ~functor_qual_ident arg_module_qis =
  let canonical qi = SymbolTbl.identity ~preserve_abstract_owners:true qi table in
  let rec parents qi =
    match QualIdent.path qi with
    | [] -> []
    | _ ->
        let parent = QualIdent.pop qi in
        parent :: parents parent
  in
  let scopes =
    Base.List.concat_map (functor_qual_ident :: arg_module_qis) ~f:parents
    |> Base.List.dedup_and_sort ~compare:QualIdent.compare
  in
  let matching_member scope requalify = function
    | AstDef.Module.SymbolDef
        (ModInst
           {
             mod_inst_name;
             mod_inst_def = Some (CanonicalApply (head, args));
             mod_inst_is_sealed = false;
             _;
           }) ->
        let arguments =
          Base.List.map args ~f:(function
            | AstDef.Module.ModArg qi -> Some (canonical (requalify qi))
            | TypeArg _ -> None)
          |> Base.Option.all
        in
        begin match arguments with
        | Some arguments
          when QualIdent.equal (canonical (requalify head)) functor_qual_ident
               && Base.List.equal QualIdent.equal arguments arg_module_qis ->
            let candidate = QualIdent.append scope mod_inst_name in
            begin match SymbolTbl.resolve_and_find ~read_only:true candidate table with
            | Some (declared, target, _, _)
              when (not (SymbolTbl.is_poisoned declared table))
                   && not (SymbolTbl.is_poisoned target table) ->
                Some candidate
            | _ -> None
            end
        | _ -> None
        end
    | _ -> None
  in
  Base.List.find_map scopes ~f:(fun scope ->
      match SymbolTbl.resolve_and_find ~read_only:true scope table with
      | Some (declared, _, AstDef.Module.ModDef md, subst) ->
          let requalify = QualIdent.requalify (SymbolTbl.qid_subst subst) in
          (* Inherited descendants are registered before the module body is complete. *)
          let registered =
            if QualIdent.equal declared scope then
              let scoped = SymbolTbl.goto_scope scope table in
              SymbolTbl.get_scope_entries scoped.tbl_curr
              |> Hashtbl.keys
              |> Base.List.sort ~compare:Ident.compare
              |> Base.List.filter_map ~f:(fun name ->
                  Base.Map.find table.tbl_symbols (QualIdent.append scope name)
                  |> Base.Option.map ~f:(fun symbol -> AstDef.Module.SymbolDef symbol))
            else []
          in
          Base.List.find_map (registered @ md.mod_def)
            ~f:(matching_member scope requalify)
      | _ -> None)

(** The canonical module wrapping the type that the type adapter [qi], a member of another
    module, stands for; [qi] itself if it is no adapter or its type is unknown. *)
let canonical_adapter ~(loc : location) (qi : qual_ident) : qual_ident t =
  let open Rewriter.Syntax in
  if
    (not (QualIdent.is_qualified qi))
    || not
         (String.is_prefix
            (Ident.name (QualIdent.unqualify qi))
            ~prefix:tp_mod_ident_prefix)
  then return qi
  else
    let* found = Rewriter.resolve_and_find_opt qi in
    match found with
    | None -> return qi
    | Some found -> (
        let* symbol = Rewriter.Symbol.reify (snd found) in
        let adapter =
          match symbol with
          | AstDef.Module.ModDef
              {
                mod_decl =
                  {
                    mod_decl_returns = [ (interface_qual_ident, []) ];
                    mod_decl_rep = Some rep;
                    _;
                  };
                mod_def;
              } ->
              Base.List.find_map mod_def ~f:(function
                | SymbolDef (TypeDef { type_def_name; type_def_expr = Some tp; _ })
                  when Ident.equal type_def_name rep ->
                    Some (interface_qual_ident, rep, tp)
                | _ -> None)
          | _ -> None
        in
        match adapter with
        | None -> return qi
        | Some (interface_qual_ident, rep_ident, tp) ->
            let* tp = !Rewriter.expand_type_expr_ref tp in
            let* insert_scope, reference_scope = find_insertion_scope_for_types [ tp ] in
            get_or_intros_rep_module ~loc ~f:!Rewriter.check_symbol_ref ~insert_scope
              ~reference_scope ~interface_qual_ident ~rep_ident tp)

(** Get or create (and typecheck) the instantiation of [functor_qual_ident] at
    [arg_module_qis]. Generated instances are keyed by the functor and the argument
    modules, and placed beside the arguments, so that equal applications share one
    instance wherever they occur. *)
let rec instantiate_functor_at_modules ~(loc : location)
    ~(functor_qual_ident : qual_ident) (arg_module_qis : qual_ident list) : qual_ident t =
  let open Rewriter.Syntax in
  let* table = Rewriter.get_table in
  let canonical name = SymbolTbl.identity ~preserve_abstract_owners:true name table in
  let functor_qual_ident = canonical functor_qual_ident in
  let* arg_module_qis =
    Rewriter.List.map arg_module_qis ~f:(fun name ->
        let+ name = Rewriter.resolve name in
        canonical name)
  in
  let* insert_scope, reference_scope =
    find_insertion_scope_for_symbols
      (Set.of_list (module QualIdent) (functor_qual_ident :: arg_module_qis))
  in
  let* functor_def =
    let* symbol = Rewriter.find functor_qual_ident in
    let+ symbol = Rewriter.Symbol.reify symbol in
    match symbol with AstDef.Module.ModDef m -> Some m | _ -> None
  in
  let functor_rep =
    Base.Option.bind functor_def ~f:(fun m ->
        Base.Option.map m.mod_decl.mod_decl_rep ~f:Ident.name)
  in
  let inst_mod_ident =
    let mod_name_string =
      canonical_module_name inst_mod_ident_prefix
        (structural_qid_key functor_qual_ident
        :: Base.List.map arg_module_qis ~f:structural_qid_key)
    in
    let text =
      QualIdent.to_string_user functor_qual_ident
      ^ "["
      ^ String.concat ~sep:", " (Base.List.map arg_module_qis ~f:QualIdent.to_string_user)
      ^ "]"
    in
    Ident.make loc mod_name_string 0 |> Ident.with_display ~text ?rep:functor_rep
  in
  let inst_qi = QualIdent.append reference_scope inst_mod_ident in
  let* resolve_result = Rewriter.resolve_opt inst_qi in
  let existing =
    match resolve_result with
    | Some _ -> Some inst_qi
    | None -> inherited_canonical_application table ~functor_qual_ident arg_module_qis
  in
  match existing with
  | Some instance -> return instance
  | None ->
      let* mod_inst_shared =
        match functor_def with
        | Some functor_def ->
            shared_instances ~loc ~functor_qual_ident ~functor_def arg_module_qis
        | None -> return []
      in
      let functor_inst =
        AstDef.Module.ModInst
          {
            (AstDef.Module.mk_mod_binding ~name:inst_mod_ident ~typ:functor_qual_ident
               ~definition:
                 (AstDef.Module.CanonicalApply
                    ( functor_qual_ident,
                      Base.List.map arg_module_qis ~f:(fun qi -> AstDef.Module.ModArg qi)
                    ))
               ~loc ())
            with
            mod_inst_shared;
          }
      in
      let+ _ =
        Rewriter.introduce_typecheck_symbol_at_scope' ~loc functor_inst insert_scope
      in
      inst_qi

(** The instances generated inside the functor [functor_def] and inside the interfaces it
    implements that an instance at [arg_qis] shares with the rest of the program (see
    [shared_body_instances]); the interfaces' ones are those of its sealed views. *)
and shared_instances ~loc ~(functor_qual_ident : qual_ident)
    ~(functor_def : AstDef.Module.t) (arg_qis : qual_ident list) :
    (qual_ident * qual_ident) list t =
  let open Rewriter.Syntax in
  let* functor_shared =
    shared_body_instances ~loc ~functor_qual_ident ~functor_def arg_qis
  in
  let formals_subst =
    Base.List.map2_exn (AstDef.Module.formals functor_def.mod_decl) arg_qis
      ~f:(fun formal arg ->
        (QualIdent.append functor_qual_ident formal.mod_inst_name, QualIdent.to_list arg))
  in
  let+ iface_shared =
    Rewriter.List.map functor_def.mod_decl.mod_decl_returns ~f:(fun (iface, iface_args) ->
        let* iface_qual_ident, iface_symbol = Rewriter.resolve_and_find iface in
        let* iface_def =
          if Rewriter.Symbol.is_module_instance iface_symbol then return None
          else
            let+ iface = Rewriter.Symbol.reify iface_symbol in
            match iface with
            | AstDef.Module.ModDef iface_def -> Some iface_def
            | _ -> None
        in
        let iface_arg_qis =
          Base.List.filter_map iface_args ~f:(function
            | AstDef.Module.ModArg qi -> Some (QualIdent.requalify formals_subst qi)
            | TypeArg _ -> None)
        in
        match iface_def with
        | Some iface_def
          when Base.List.length iface_arg_qis
               = Base.List.length (AstDef.Module.formals iface_def.mod_decl)
               && not (Base.List.is_empty iface_arg_qis) ->
            shared_body_instances ~loc ~functor_qual_ident:iface_qual_ident
              ~functor_def:iface_def iface_arg_qis
        | _ -> Rewriter.return [])
  in
  functor_shared @ Base.List.concat iface_shared

(** For an instance of [functor_qual_ident] at [arg_module_qis], the instances generated
    inside the functor that it shares with the rest of the program: each one whose
    arguments mention the functor's formals, paired with the instance at the substituted
    arguments. One whose substituted arguments are still local to the functor is not
    shared, since each instance of the functor has its own. *)
and shared_body_instances ~(loc : location) ~(functor_qual_ident : qual_ident)
    ~(functor_def : AstDef.Module.t) (arg_module_qis : qual_ident list) :
    (qual_ident * qual_ident) list t =
  let open Rewriter.Syntax in
  let formals_subst =
    Base.List.map2_exn (AstDef.Module.formals functor_def.mod_decl) arg_module_qis
      ~f:(fun formal arg ->
        (QualIdent.append functor_qual_ident formal.mod_inst_name, QualIdent.to_list arg))
  in
  let is_local qi =
    Base.List.is_prefix (QualIdent.to_list qi)
      ~prefix:(QualIdent.to_list functor_qual_ident)
      ~equal:Ident.equal
  in
  let share (subst, shared) (instr : AstDef.Module.module_instr) =
    match instr with
    | SymbolDef
        (ModInst
           {
             mod_inst_name;
             mod_inst_def = Some (CanonicalApply (generated_functor, args));
             mod_inst_is_interface = false;
             _;
           }) ->
        let args =
          Base.List.filter_map args ~f:(function
            | AstDef.Module.ModArg qi -> Some qi
            | TypeArg _ -> None)
        in
        let substituted_head = QualIdent.requalify subst generated_functor in
        let substituted = Base.List.map args ~f:(QualIdent.requalify subst) in
        if
          QualIdent.equal substituted_head generated_functor
          && Base.List.equal QualIdent.equal substituted args
          || is_local substituted_head
          || Base.List.exists substituted ~f:is_local
        then return (subst, shared)
        else
          (* An adapter inherited from an argument, as one of an interface's members,
             stands for the canonical one of its type. *)
          let* substituted =
            Rewriter.List.map2_exn args substituted ~f:(fun arg substituted ->
                if QualIdent.equal arg substituted then return substituted
                else canonical_adapter ~loc substituted)
          in
          let+ inst =
            instantiate_functor_at_modules ~loc ~functor_qual_ident:substituted_head
              substituted
          in
          let generated = QualIdent.append functor_qual_ident mod_inst_name in
          (subst @ [ (generated, QualIdent.to_list inst) ], (generated, inst) :: shared)
    (* A module wrapping a type as an argument, as `Box[E]` in `Box[Box[E]]`, stands for
       the one wrapping the substituted type. *)
    | SymbolDef
        (ModDef
           {
             mod_decl =
               {
                 mod_decl_name;
                 mod_decl_returns = [ (interface_qual_ident, []) ];
                 mod_decl_rep = Some rep_ident;
                 _;
               };
             mod_def;
           })
      when String.is_prefix (Ident.name mod_decl_name) ~prefix:tp_mod_ident_prefix -> (
        let rep_type =
          Base.List.find_map mod_def ~f:(function
            | SymbolDef (TypeDef { type_def_name; type_def_expr = Some tp; _ })
              when Ident.equal type_def_name rep_ident ->
                Some tp
            | _ -> None)
        in
        match rep_type with
        | None -> return (subst, shared)
        | Some tp ->
            let* substituted =
              Rewriter.Type.rewrite_qual_idents ~f:(QualIdent.requalify subst) tp
            in
            if
              AstDef.Type.equal substituted tp
              || Set.exists (AstDef.Type.scope_symbols substituted) ~f:is_local
            then return (subst, shared)
            else
              let* substituted = !Rewriter.expand_type_expr_ref substituted in
              let* insert_scope, reference_scope =
                find_insertion_scope_for_types [ substituted ]
              in
              let+ wrapper =
                get_or_intros_rep_module ~loc ~f:!Rewriter.check_symbol_ref ~insert_scope
                  ~reference_scope ~interface_qual_ident ~rep_ident substituted
              in
              let generated = QualIdent.append functor_qual_ident mod_decl_name in
              (subst @ [ (generated, QualIdent.to_list wrapper) ], shared))
    | _ -> return (subst, shared)
  in
  let+ _, shared =
    Rewriter.List.fold_left functor_def.mod_def ~init:(formals_subst, []) ~f:share
  in
  Base.List.rev shared

(** Get or create (and typecheck) the instantiation [functor_qual_ident][arg_types...] --
    the generalized, functor-agnostic primitive behind any surface syntax that
    instantiates a generic module (explicit `module M = F[args]`, `M[args]` written
    directly in type position, or an extension building an instantiation of its own, e.g.
    `ProphecyExt`'s `Library.List[T]`; see its doc comment). Every formal of
    [functor_mod_decl] must be constrained by a rep-typed module/interface. Each argument
    type is wrapped via [intros_rep_module] (deduplicated), then handed to
    [instantiate_functor_at_modules]. Returns the instantiation's qualified name. *)
let instantiate_type_functor ~(loc : location)
    ~(f : AstDef.Module.symbol -> AstDef.Module.symbol t)
    ~(functor_qual_ident : qual_ident) ~(functor_mod_decl : AstDef.Module.module_decl)
    (arg_types : AstDef.type_expr list) : qual_ident t =
  let open Rewriter.Syntax in
  if
    Base.List.length arg_types
    <> Base.List.length (AstDef.Module.formals functor_mod_decl)
  then
    Error.internal_error loc
      "wrong number of type arguments for this functor instantiation"
  else
    (* An argument naming a module's type, as in `Seq[M]`, stands for that module.
       Any other type is expanded first, so that an alias and its expansion, e.g. a
       type inferred from a call's argument, stand for the same module. *)
    let* arg_module_qis =
      Rewriter.List.map2_exn (AstDef.Module.formals functor_mod_decl) arg_types
        ~f:(fun formal tp ->
          let* rep = resolve_rep_ident formal.mod_inst_type in
          match rep with
          | None ->
              Error.internal_error loc
                (Printf.sprintf
                   !"formal %{Ident}'s constraint %{QualIdent} has no rep type"
                   formal.mod_inst_name formal.mod_inst_type)
          | Some (interface_qual_ident, rep_ident) -> (
              let* named =
                existing_module_for_rep_type ~interface_qual_ident ~rep_ident tp
              in
              match named with
              | Some mod_qi -> return mod_qi
              | None ->
                  let* tp = !Rewriter.expand_type_expr_ref tp in
                  let* insert_scope, reference_scope =
                    find_insertion_scope_for_types [ tp ]
                  in
                  get_or_intros_rep_module ~loc ~f ~insert_scope ~reference_scope
                    ~interface_qual_ident ~rep_ident tp))
    in
    instantiate_functor_at_modules ~loc ~functor_qual_ident arg_module_qis

(** The converse of [instantiate_type_functor] for a single-type-argument functor:
    recognizes whether [tp] is the rep type of a module instantiated from
    [functor_qual_ident] -- i.e. [tp] has the shape [M.T] where [M] is `module M =
    functor_qual_ident[_]`, however [M] is named or wherever it was introduced (by a user,
    or by [instantiate_type_functor] itself) -- and if so returns that instantiation's own
    argument type. Checked structurally, off the instantiation's own recorded
    [mod_inst_def], rather than by any naming convention, so it recognizes any such module
    uniformly. Only handles a functor with exactly one `[T: Type]`-shaped argument; extend
    the return type to a full [module_inst_arg list] if a multi-argument caller ever needs
    this.

    Type-checking-time use only: [find]/[Symbol.extract] hand back a [ModInst] with
    [mod_inst_def] intact only while the declaration is still live as such. By the rewrite
    phase, name resolution on an instantiation's own qual_ident answers with the [ModDef]
    it was elaborated into instead (needed for ordinary member access, but no longer
    carrying which functor produced it) -- so a rewrite-time caller trying to recover a
    not-yet-known argument type this way will always get [None], silently. Recover it from
    wherever it was already computed and thread it through instead of trying to re-derive
    it at rewrite time in the first place; see ProphecyExt.ProphResource's own doc comment
    for a worked example of exactly this trap, and why. *)
let instantiation_arg (functor_qual_ident : qual_ident) (tp : AstDef.type_expr) :
    AstDef.type_expr option t =
  let open Rewriter.Syntax in
  match tp with
  | AstDef.Type.App (Var rep_type_qi, [], _) ->
      let mod_qi = QualIdent.pop rep_type_qi in
      (* [find], not [find_and_reify]/[find_and_reify_module]: those reify a
         [ModInst] into the [ModDef] it expands to, which is what's wanted almost
         everywhere else but loses exactly the [mod_inst_def] provenance this
         needs. [Symbol.extract] is the primitive that hands back the raw,
         unreified symbol -- the same one [DecreasesExt.does_module_implement_wf_order]
         uses to walk a [ModInst] chain for the same reason. *)
      let* symbol = Rewriter.find mod_qi in
      Rewriter.Symbol.extract symbol ~f:(fun _ _ sym ->
          match sym with
          | AstDef.Module.ModInst
              {
                mod_inst_def =
                  Some (CanonicalApply (f_qi, [ AstDef.Module.ModArg arg_qi ]));
                _;
              }
            when QualIdent.(f_qi = functor_qual_ident) ->
              return
                (Some
                   (AstDef.Type.mk_var
                      ~loc:(QualIdent.to_loc rep_type_qi)
                      (QualIdent.append arg_qi AstDef.Predefs.lib_type_rep_type_ident)))
          | _ -> return None)
  | _ -> return None
