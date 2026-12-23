open Base
open Ast
open Smt
open SmtLibAst
module Session = SmtSolver.SmtSession

let declare_tuple_sort (arity : int) : command =
  let tuple_sort_name =
    QualIdent.from_ident (Ident.make Util.Loc.dummy ("$tuple_" ^ Int.to_string arity) 0)
  in

  let params =
    Base.List.init arity ~f:(fun i ->
        QualIdent.from_ident (Ident.make Util.Loc.dummy ("X" ^ Int.to_string i) 0))
  in

  let constr = tuple_sort_name in
  let destrs =
    Base.List.init arity ~f:(fun i ->
        QualIdent.from_ident
          (Ident.make Util.Loc.dummy
             ("$tuple_" ^ Int.to_string arity ^ "_" ^ Int.to_string i)
             0))
  in

  let destrs_sorts =
    Base.List.map2_exn destrs params ~f:(fun destr param ->
        (destr, Ast.Type.mk_var param))
  in

  mk_declare_datatype (tuple_sort_name, params, [ (constr, destrs_sorts) ])

let rec mentions_bitvec (tp : Type.t) =
  match tp with
  | App (BitVec _, _, _) -> true
  | App (Data (_, variants), ts, _) ->
      List.exists ts ~f:mentions_bitvec
      || List.exists variants ~f:(fun variant ->
          List.exists variant.Type.variant_args ~f:(fun arg ->
              mentions_bitvec arg.Type.var_type))
  | App (_, ts, _) -> List.exists ts ~f:mentions_bitvec

(** Whether one of [symbols] declares something of a type with bit vectors. *)
let declares_bitvectors (symbols : Module.symbol list) =
  let var_decls =
    List.exists ~f:(fun (v : Type.var_decl) -> mentions_bitvec v.var_type)
  in
  List.exists symbols ~f:(function
    | Module.ModDef _ | ModInst _ | MaskDef _ -> false
    | TypeDef td -> Option.exists td.type_def_expr ~f:mentions_bitvec
    | ConstrDef cd -> var_decls cd.constr_args || mentions_bitvec cd.constr_return_type
    | DestrDef dd -> mentions_bitvec dd.destr_arg || mentions_bitvec dd.destr_return_type
    | FieldDef fd -> mentions_bitvec fd.field_type
    | VarDef vd -> mentions_bitvec vd.var_decl.var_type
    | CallDef c ->
        var_decls
          (c.call_decl.call_decl_formals @ c.call_decl.call_decl_returns
         @ c.call_decl.call_decl_locals))

(** Starts [session]; [bitvectors] if the program has bit vectors. *)
let initialize ?(bitvectors = false) session ~diagnostics =
  let open Session in
  let open PreambleConsts in
  let options_list =
    [
      SetOption (":auto-config", "false", None);
      SetOption (":smt.mbqi", "false", None);
      (* Relevancy-based case splits keep the bit-blasted solver from wrap-around
         arithmetic that it otherwise decides at once. *)
      SetOption (":smt.case_split", (if bitvectors then "1" else "3"), None);
      SetOption (":smt.candidate_models", "true", None);
      (* Call nlsat on the non-linear part of a query only after many final checks:
         most proofs do not need it, and early calls make the search slower and its
         time more variable. *)
      SetOption (":smt.arith.nl.delay", "200", None);
    ]
    @ if diagnostics then [ SetOption (":smt.qi.profile", "true", None) ] else []
  in

  let list_of_cmds =
    [
      mk_declare_sort loc_ident 0;
      mk_declare_const
        (QualIdent.from_ident (Ident.make Util.Loc.dummy "null" 0))
        Type.ref;
      mk_declare_sort atomic_token_ident 0;
    ]
  in

  Base.List.iter options_list ~f:(write session);
  Base.List.iter list_of_cmds ~f:(write session);

  write_comment session "End of Preamble";
  write_comment session "";
  write_comment session ""

(** Declares the tuple sorts used by the fully lowered program. *)
let declare_tuple_sorts (session : SmtSolver.session) (arities : int list) : unit =
  let open Session in
  match arities with
  | [] -> ()
  | _ ->
      write_comment session "Tuple sorts used by this program";
      Base.List.iter arities ~f:(fun arity -> write session (declare_tuple_sort arity));
      write_comment session ""
