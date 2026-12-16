(** Crash points: the checks that a procedure's crash condition holds wherever a crash can
    be observed. A crash happens between physical steps; ghost code is a sequence of
    updates, so it suffices to check the condition at the end of each ghost segment,
    before the next physical step that may change resources, and at exit. A check is
    skipped while nothing the condition names has changed since the last one. *)

open Base
open Ast
open Util

type Stmt.contract_ext += Crashes of Stmt.spec

(** A procedure that runs after a crash. *)
type Callable.call_modifier += Recovery

(** [durable pred]: a predicate whose body names only durable state, or, without a body,
    is assumed to. *)
type Callable.call_modifier += DurablePred

let is_durable_pred (decl : Callable.call_decl) =
  List.exists decl.call_decl_modifiers ~f:(function DurablePred -> true | _ -> false)

(** [crash with { proof }]: ghost code that runs at the next crash point, before its
    check. *)
type Stmt.stmt_ext += CrashWith of Stmt.t

(** [crashes with { proof }] on a procedure: the proof of each crash point that has none
    of its own. *)
type Stmt.contract_ext += CrashProof of Stmt.t

(** An invariant's crash part, [crashes part with token]: the durable part of its body,
    which the holder of the exclusive [token], a ghost field location, has at a crash. A
    token of type [Library.DisjSet[K]] is keyed: the part is then [forall k :: D(k)], and
    the holder of the fragment [set({k})] has [D(k)]; the body need not entail [D(k)] at
    the keys whose fragments it holds. With [lent flag], a ghost [Bool] field location,
    the part may be lent: the body entails it only while [flag] is [false], and a loan's
    holder covers it otherwise. A flag of type [Map[K, Bool]] lends the part key by key:
    the part is then [forall k :: D(k)], and the body entails [D(k)] while [flag[k]] is
    [false]. A [proof] is ghost code that shows the body entails the part. *)
type Stmt.contract_ext +=
  | CrashPart of {
      part : Stmt.spec;
      token : expr;
      lent : expr option;
      proof : Stmt.t option;
    }

type loan_ref = { instance : expr; key : expr option }
(** The crash part of [instance], an invariant's application, or with a [key] its part at
    [key]. *)

(** [lends I(args)] and [repays I(args)], or [I(args)[k]]: a procedure returns holding a
    loan of a crash part, or takes one. *)
type Stmt.contract_ext += Lends of loan_ref | Repays of loan_ref

(** [lend I(args);] and [repay I(args);], or [I(args)[k]]: lend a crash part of an
    invariant whose body is open, or take a loan back. *)
type Stmt.stmt_ext += Lend of loan_ref | Repay of loan_ref

let map_loan_ref ~f { instance; key } = { instance = f instance; key = Option.map key ~f }

(** [e] split into a loan reference: [I(args)[k]] parses as the mixfix [_[_]]. *)
let loan_ref_of_expr (e : expr) : loan_ref =
  match e with
  | App (Var qi, [ instance; key ], _)
    when QualIdent.is_local qi
         && String.equal (Ident.name (QualIdent.unqualify qi)) "_[_]" ->
      { instance; key = Some key }
  | _ -> { instance = e; key = None }

(** [crash from A]: in a crash proof, trades the tokens of the crash parts of the
    invariants in the assertion [A] for the parts. *)
type Stmt.stmt_ext += CrashFrom of expr

(** [I(args)[k]] in a [crash from], operands [I(args)] and [k]: the invariant's keyed
    crash part at [k]. *)
type Expr.expr_ext += CrashKey

let crash_part (decl : Callable.call_decl) : (Stmt.spec * expr) option =
  List.find_map decl.call_decl_contract_ext ~f:(function
    | CrashPart { part; token; _ } -> Some (part, token)
    | _ -> None)

(** The lent flag of an invariant's crash part, if it may be lent. *)
let lent_flag (decl : Callable.call_decl) : expr option =
  List.find_map decl.call_decl_contract_ext ~f:(function
    | CrashPart { lent; _ } -> lent
    | _ -> None)

(** The loans a procedure returns holding and those it takes. *)
let default_proof (decl : Callable.call_decl) : Stmt.t option =
  List.find_map decl.call_decl_contract_ext ~f:(function
    | CrashProof proof -> Some proof
    | _ -> None)

let lends (decl : Callable.call_decl) =
  List.filter_map decl.call_decl_contract_ext ~f:(function
    | Lends e -> Some e
    | _ -> None)

let repays (decl : Callable.call_decl) =
  List.filter_map decl.call_decl_contract_ext ~f:(function
    | Repays e -> Some e
    | _ -> None)

let crash_from_msg = "crash from is allowed only in a crash proof"
let crash_key_msg = "A crash part at a key, I(args)[k], is allowed only in crash from"

(** A field whose state survives a crash. *)
type Module.field_ext += Durable

let is_durable (field : Module.field_def) =
  List.exists field.field_ext ~f:(function Durable -> true | _ -> false)

let crash_specs (decl : Callable.call_decl) : Stmt.spec list =
  List.filter_map decl.call_decl_contract_ext ~f:(function
    | Crashes spec -> Some spec
    | _ -> None)

(** A callable's crash condition, with inline predicates expanded, if it has one. *)
let condition (decl : Callable.call_decl) : expr option Rewriter.t =
  let open Rewriter.Syntax in
  match crash_specs decl with
  | [] -> Rewriter.return None
  | spec :: _ as specs ->
      let+ e =
        Elaboration.rewrite_inline_preds_expr
          (Set.empty (module QualIdent))
          (Expr.mk_and ~loc:(Expr.to_loc spec.spec_form)
             (List.map specs ~f:(fun spec -> spec.Stmt.spec_form)))
      in
      Some e

let error_kind =
  Error.Verification (Error.Extension { extension = "crash"; name = "crash-condition" })

(** The callable a call or a predicate use names, if it is one. *)
let find_callable (qi : qual_ident) : Callable.t option Rewriter.t =
  let open Rewriter.Syntax in
  let* resolved = Rewriter.resolve_and_find_opt ~read_only:true qi in
  match resolved with
  | None -> Rewriter.return None
  | Some (_, symbol) -> (
      let+ symbol = Rewriter.Symbol.reify symbol in
      match symbol with Module.CallDef callable -> Some callable | _ -> None)

(** The family of the abstract predicates: a lemma may turn one into any resources. *)
let abstract_family = QualIdent.from_ident (Ident.make Loc.dummy "$abstract" 0)

(** The resource families an assertion depends on: its fields, predicates and invariants,
    and those of the bodies of its predicates, which a proof may fold or unfold; with
    [abstract_family] for a predicate without a body. *)
let families (e : expr) : QualIdentSet.t Rewriter.t =
  let open Rewriter.Syntax in
  let rec names acc (e : expr) =
    match e with
    | App (Var qi, args, _) -> List.fold args ~init:(Set.add acc qi) ~f:names
    | App (_, args, _) -> List.fold args ~init:acc ~f:names
    | Binder (_, _, _, body, _) -> names acc body
  in
  let rec collect fams e =
    let candidates = Set.to_list (names (Set.empty (module QualIdent)) e) in
    Rewriter.List.fold_left candidates ~init:fams ~f:(fun fams qi ->
        let* resolved = Rewriter.resolve_and_find_opt ~read_only:true qi in
        match resolved with
        | Some (name, _) when Set.mem fams name -> Rewriter.return fams
        | None -> Rewriter.return fams
        | Some (name, symbol) -> (
            let* symbol = Rewriter.Symbol.reify symbol in
            match symbol with
            | Module.FieldDef _ -> Rewriter.return (Set.add fams name)
            | Module.CallDef
                {
                  call_decl = { call_decl_kind = Pred; _ };
                  call_def = FuncDef { func_body = Some body };
                } ->
                collect (Set.add fams name) body
            | Module.CallDef
                { call_decl = { call_decl_kind = Pred | Invariant; _ }; call_def } ->
                let fams = Set.add fams name in
                begin match call_def with
                | FuncDef { func_body = None } ->
                    Rewriter.return (Set.add fams abstract_family)
                | _ -> Rewriter.return fams
                end
            | _ -> Rewriter.return fams))
  in
  collect (Set.empty (module QualIdent)) e

let specs_families (specs : Stmt.spec list) : QualIdentSet.t Rewriter.t =
  let open Rewriter.Syntax in
  let+ sets = Rewriter.List.map specs ~f:(fun spec -> families spec.Stmt.spec_form) in
  Set.union_list (module QualIdent) sets

let is_atomic_spec (decl : Callable.call_decl) =
  List.exists (decl.call_decl_precond @ decl.call_decl_postcond) ~f:(fun spec ->
      spec.Stmt.spec_atomic)

let non_atomic specs = List.filter specs ~f:(fun spec -> not spec.Stmt.spec_atomic)

type context = {
  condition : expr;
  source_condition : expr;  (** As written, for comparisons with callees'. *)
  condition_loc : location;
  condition_families : QualIdentSet.t;
  decl : Callable.call_decl;  (** The procedure's declaration. *)
  default_proof : Stmt.t option;  (** The proof of points without one of their own. *)
}
(** The procedure being checked: its crash condition and the families it names. *)

(** The default proof at the crash point at [loc]: its statements there, and its
    assertions related to it. *)
let default_point loc =
  Stmt.mk_const_spec_error
    (Error.RelatedLoc, loc, "The default crash proof runs at this crash point")

let rec default_at ~loc (stmt : Stmt.t) : Stmt.t Rewriter.t =
  let stmt = { stmt with stmt_loc = loc } in
  match stmt.stmt_desc with
  | Basic (Spec (kind, spec)) ->
      let spec = { spec with spec_error = spec.spec_error @ [ default_point loc ] } in
      Rewriter.return { stmt with stmt_desc = Basic (Spec (kind, spec)) }
  | _ -> Rewriter.Stmt.descend ~f:(default_at ~loc) stmt

type proof = { proof_stmt : Stmt.t; default_at : location option }
(** The proof of a crash point, and for the default the point. *)

(** The proof of the crash point at [loc]: its own, or the default. *)
let proof_at ctx ~loc (proof : Stmt.t option) : proof option =
  match (proof, ctx.default_proof) with
  | Some proof_stmt, _ -> Some { proof_stmt; default_at = None }
  | None, Some proof_stmt -> Some { proof_stmt; default_at = Some loc }
  | None, None -> None

(** Whether [proof] is the default proof. *)
let is_default (proof : proof option) =
  match proof with Some { default_at = Some _; _ } -> true | _ -> false

type state = {
  dirty : bool;
      (** Whether a family of the condition may have changed since the check. *)
  region : int;  (** Open invariants and atomic updates: no crash is observed inside. *)
  proof : Stmt.t option;  (** The proof of [crash with] for the next crash point. *)
  committed_proof : Stmt.t option;
      (** The proof of a [crash with] right after a call, for the check after a logically
          atomic callee commits. *)
  loans : loan list option;  (** The loans outstanding; [None] after a return. *)
  guard_vars : Type.var_decl list;  (** The variables generated for guards. *)
  default_used : bool;  (** Whether a crash point has used the default proof. *)
}

and loan = {
  inv : qual_ident;
  args : expr list;
  key : expr option;
  part : expr;
  guard : expr option;
  loan_loc : location;
}
(** A loan of the crash part of [inv(args)], which its holder covers at every crash; with
    a [guard], only if that holds. *)

let initial =
  {
    dirty = true;
    region = 0;
    proof = None;
    committed_proof = None;
    loans = Some [];
    guard_vars = [];
    default_used = false;
  }

(** Whether resources of the families [fams] may bear on the condition: a shared family,
    or an abstract predicate on either side. *)
let touches ctx fams =
  let abstract s = Set.mem s abstract_family in
  (not (Set.is_empty (Set.inter fams ctx.condition_families)))
  || (not (Set.is_empty fams))
     && (not (Set.is_empty ctx.condition_families))
     && (abstract fams || abstract ctx.condition_families)

let current_loans state = Option.value state.loans ~default:[]

(** Whether a step may change what the checks need: with loans outstanding, any step. *)
let dirties state touched = touched || not (List.is_empty (current_loans state))

let is_true (e : expr) = match e with App (Bool true, [], _) -> true | _ -> false

(** Whether a check is trivial: no condition and no loans. *)
let trivial ctx loans = is_true ctx.condition && List.is_empty loans

let check_errors ctx ~loc msg =
  Stmt.mk_const_spec_error (error_kind, loc, msg)
  ::
  (if is_true ctx.condition then []
   else
     [
       Stmt.mk_const_spec_error
         (Error.RelatedLoc, ctx.condition_loc, "This crash condition may not hold");
     ])

(** The check of the condition and of the crash parts of the [loans]. *)
let check ctx ~loans ?settled ~loc msg =
  let errors =
    check_errors ctx ~loc msg
    @ List.map loans ~f:(fun loan ->
        Stmt.mk_const_spec_error
          (Error.RelatedLoc, loan.loan_loc, "The crash part of this loan may not hold"))
  in
  let owed loan settled =
    let unless cond part = Expr.mk_ite ~loc cond (Expr.mk_bool ~loc true) part in
    let part =
      match loan.guard with
      | None -> loan.part
      | Some guard -> unless (Expr.mk_not ~loc guard) loan.part
    in
    Option.value_map settled ~default:part ~f:(fun settled -> unless settled part)
  in
  let owed =
    match settled with
    | None -> List.map loans ~f:(fun loan -> owed loan None)
    | Some settled ->
        List.map2_exn loans settled ~f:(fun loan settled -> owed loan (Some settled))
  in
  let condition =
    match owed with
    | [] -> ctx.condition
    | owed when is_true ctx.condition -> Expr.mk_and ~loc owed
    | owed -> Expr.mk_and ~loc (ctx.condition :: owed)
  in
  Stmt.mk_assert_expr ~loc ~spec_error:errors condition

let point_msg = "A crash here may violate the crash condition"
let exit_msg = "A crash on return may violate the crash condition"

(** Declares a lemma that gives up [requires] and grants [ensures], with the formals
    [formals], for a check that runs it in a discarded branch. *)
let check_lemma ~loc ~(callee : Callable.call_decl) ~formals ~requires ~ensures :
    qual_ident Rewriter.t =
  let name = Ident.fresh_member loc (callee.call_decl_name.ident_name ^ "$crash") in
  let decl =
    Callable.mk_call_decl ~kind:Lemma ~name ~loc ~formals
      ~precond:(List.map requires ~f:(fun spec -> { spec with Stmt.spec_atomic = false }))
      ~postcond:(List.map ensures ~f:(fun spec -> { spec with Stmt.spec_atomic = false }))
      ~status:UserFree ()
  in
  Rewriter.introduce_typecheck_symbol' ~loc
    (Module.CallDef { call_decl = decl; call_def = ProcDef { proc_body = None } })

let disj_set = QualIdent.from_list [ Predefs.lib_ident; Ident.make Loc.dummy "DisjSet" 0 ]

(** For a keyed [token], of a type of an instance of [Library.DisjSet]: the constructor
    [set] of the instance, and the key type. *)
let keyed_token (token : expr) : (qual_ident * type_expr) option Rewriter.t =
  let open Rewriter.Syntax in
  let loc = Expr.to_loc token in
  let reified qi =
    let* resolved = Rewriter.resolve_and_find_opt ~read_only:true qi in
    Rewriter.Option.map resolved ~f:(fun (qi, symbol) ->
        let+ reified = Rewriter.Symbol.reify symbol in
        (qi, symbol, reified))
  in
  match Expr.to_type token |> Type.set_ghost false with
  | App (Var qi, [], _) when not (List.is_empty (QualIdent.path qi)) -> (
      let* inst = reified (QualIdent.pop qi) in
      match inst with
      | Some (_, symbol, _)
        when QualIdent.equal (Rewriter.Symbol.orig_qid symbol) disj_set -> (
          let* constr =
            reified (QualIdent.append (QualIdent.pop qi) (Ident.make loc "set" 0))
          in
          match constr with
          | Some (constr, _, Module.ConstrDef { constr_args = [ arg ]; _ }) -> (
              let+ arg_type = !Rewriter.expand_type_expr_ref arg.var_type in
              match Type.set_ghost false arg_type with
              | App (Map, [ key_type; _ ], _) -> Some (constr, key_type)
              | _ -> None)
          | _ -> Rewriter.return None)
      | _ -> Rewriter.return None)
  | _ -> Rewriter.return None

(** The fragment [set({key})] of the keyed [token] with the constructor [constr]. *)
let token_at ~loc (token : expr) (constr, key_type) (key : expr) : expr =
  let k = Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc "$key") key_type in
  let singleton =
    Expr.mk_binder ~loc
      ~typ:(Type.mk_set loc key_type |> Type.set_ghost true)
      Compr [ k ]
      (Expr.mk_eq ~loc (Expr.from_var_decl k) key)
  in
  Expr.mk_app ~loc ~typ:Type.perm Own
    [
      token; Expr.mk_app ~loc ~typ:(Expr.to_type token) (DataConstr constr) [ singleton ];
    ]

(** The full ownership of [token], a field location. *)
let token_assertion ~loc (token : expr) : expr =
  let value =
    Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc "$token") (Expr.to_type token)
  in
  Expr.mk_binder ~loc ~typ:Type.perm Exists [ value ]
    (Expr.mk_app ~loc ~typ:Type.perm Own [ token; Expr.from_var_decl value ])

type crash_from = {
  given : expr;
  granted : expr;
  opened : Callable.mask_entry list;
  settles : (int * expr) list;
}
(** [crash from A] split: [A] with the token of each invariant's crash part added to it,
    [A] with each invariant replaced by its crash part, the invariants it opens, and the
    conditions under which it settles each loan, by its index among the loans. *)

type crash_from_path = { guards : expr list; vars : Type.var_decl list; certain : bool }
(** Where an instance occurs in a [crash from]: the conditions and quantified variables
    around it, and whether giving up the assertion gives up the instance. *)

(** The declaration of [qi] if it is an invariant with a crash part. *)
let crash_invariant (qi : qual_ident) : Callable.call_decl option Rewriter.t =
  let open Rewriter.Syntax in
  let+ callee = find_callable qi in
  match callee with
  | Some { call_decl = { call_decl_kind = Invariant; _ } as decl; _ }
    when Option.is_some (crash_part decl) ->
      Some decl
  | _ -> None

let rec conjuncts (e : expr) =
  match e with Expr.App (And, es, _) -> List.concat_map es ~f:conjuncts | e -> [ e ]

(** The term [e] that a conjunct [x == e] or [e == x] of [conjs] fixes [x] to, if [e]
    mentions none of [outer]. *)
let fixed_by conjs ~(outer : QualIdentSet.t) (x : qual_ident) : expr option =
  let is_x = function Expr.App (Var qi, [], _) -> QualIdent.equal qi x | _ -> false in
  let free e = Set.is_empty (Set.inter (Expr.symbols e) outer) in
  List.find_map conjs ~f:(function
    | Expr.App (Eq, [ l; r ], _) when is_x l && free r -> Some r
    | App (Eq, [ l; r ], _) when is_x r && free l -> Some l
    | _ -> None)

let guarded (body : expr) =
  match body with
  | Expr.App (Impl, [ guard; inner ], _) -> (Some guard, inner)
  | inner -> (None, inner)

(** Whether [body] is a resource quantifier, maybe under a guard. *)
let nested_resources (body : expr) =
  match guarded body with
  | _, (Binder (Forall, _, _, _, _) as inner) ->
      Type.equal
        (Type.set_ghost false (Expr.to_type inner))
        (Type.set_ghost false Type.perm)
  | _ -> false

(** [forall outer :: g ==> forall inner :: h ==> P] as one quantifier over [inner], if [h]
    fixes each of [outer] by an equation. It may drop instances of [P] that the nested
    form has more than once. *)
let flatten ~loc (outer : Type.var_decl list) (body : expr) : expr option =
  let guard, inner = guarded body in
  match inner with
  | Expr.Binder (Forall, vars, trigs, App (Impl, [ h; p ], attr), battr) ->
      let outer_ids =
        Set.of_list
          (module QualIdent)
          (List.map outer ~f:(fun var -> QualIdent.from_ident var.Type.var_name))
      in
      let conjs = conjuncts h in
      let open Option.Let_syntax in
      let%map subst =
        List.fold outer
          ~init:(Some (Map.empty (module QualIdent)))
          ~f:(fun acc var ->
            let%bind acc = acc in
            let x = QualIdent.from_ident var.Type.var_name in
            let%map e = fixed_by conjs ~outer:outer_ids x in
            Map.set acc ~key:x ~data:e)
      in
      let cond = Expr.mk_and ~loc (Option.to_list guard @ [ h ]) in
      let cond = Expr.alpha_renaming cond subst in
      let p = Expr.alpha_renaming p subst in
      Expr.Binder (Forall, vars, trigs, App (Impl, [ cond; p ], attr), battr)
  | _ -> None

(** [D(key)] of the keyed crash part [forall k :: D(k)]. *)
let part_at ~loc (part : expr) (key : expr) : expr =
  match part with
  | Binder (Forall, [ vd ], _, body, _) ->
      Expr.alpha_renaming body
        (Map.singleton (module QualIdent) (QualIdent.from_ident vd.var_name) key)
  | _ -> Error.internal_error loc "A keyed crash part is no quantifier over the key"

(** The crash part of an instance [qi(args)], or with [at] its part at that key, that the
    code holds the [loans] of, which their holder has: the part away from the lent keys,
    and the conditions under which the instance is the loans'. *)
let unlent_part ~loc ~(path : crash_from_path) ?(at : expr option) (loans : loan list)
    (qi : qual_ident) (args : expr list) (part : expr) : expr * (int * expr) list =
  let matching =
    List.filter_mapi loans ~f:(fun i (loan : loan) ->
        if QualIdent.equal loan.inv qi then
          let same =
            Expr.mk_and ~loc
              (Option.to_list loan.guard
              @ List.map2_exn args loan.args ~f:(fun arg larg -> Expr.mk_eq ~loc arg larg)
              )
          in
          Some (i, loan, same)
        else None)
  in
  let unless cond part = Expr.mk_ite ~loc cond (Expr.mk_bool ~loc true) part in
  let keyed, whole =
    List.partition_tf matching ~f:(fun (_, loan, _) -> Option.is_some loan.key)
  in
  let part =
    match (keyed, part) with
    | [], part -> part
    | keyed, Binder (Forall, [ vd ], trgs, body, attr) ->
        (* A fresh key, which the loans' keys cannot capture. *)
        let fresh = { vd with var_name = Ident.fresh loc (Ident.name vd.var_name) } in
        let k = Expr.from_var_decl fresh in
        let rename e =
          Expr.alpha_renaming e
            (Map.singleton (module QualIdent) (QualIdent.from_ident vd.var_name) k)
        in
        let body = rename body in
        let trgs = List.map trgs ~f:(List.map ~f:rename) in
        let lent =
          Expr.mk_or ~loc
            (List.map keyed ~f:(fun (_, loan, same) ->
                 Expr.mk_and ~loc [ same; Expr.mk_eq ~loc k (Option.value_exn loan.key) ]))
        in
        let body =
          match body with
          | App (Impl, [ guard; body ], battr) ->
              Expr.App (Impl, [ guard; unless lent body ], battr)
          | body -> unless lent body
        in
        Binder (Forall, [ fresh ], trgs, body, attr)
    | _ ->
        Error.internal_error loc "A crash part lent by key is no quantifier over the key"
  in
  let part = Option.value_map at ~default:part ~f:(part_at ~loc part) in
  let part =
    match whole with
    | [] -> part
    | whole ->
        unless (Expr.mk_or ~loc (List.map whole ~f:(fun (_, _, same) -> same))) part
  in
  (* At a key, only a loan at that key is settled. *)
  let matching =
    match at with
    | None -> matching
    | Some at ->
        List.filter_map matching ~f:(fun (i, (loan : loan), same) ->
            Option.map loan.key ~f:(fun key ->
                (i, loan, Expr.mk_and ~loc [ same; Expr.mk_eq ~loc key at ])))
  in
  let settles =
    if not path.certain then []
    else
      List.map matching ~f:(fun (i, _, same) ->
          let cond = Expr.mk_and ~loc (List.rev path.guards @ [ same ]) in
          match path.vars with
          | [] -> (i, cond)
          | vars -> (i, Expr.mk_binder ~loc Exists vars cond))
  in
  (part, settles)

(** [crash from] of the instance [inst], [qi(args)], of the invariant [decl], or with
    [key] of its keyed part at [key]. *)
let instance_parts ~loc ~loans ~path ?key decl qi args (inst : expr) :
    crash_from Rewriter.t =
  let open Rewriter.Syntax in
  let part, token = Option.value_exn (crash_part decl) in
  let subst =
    List.fold2_exn decl.call_decl_formals args
      ~init:(Map.empty (module QualIdent))
      ~f:(fun map formal arg ->
        Map.set map ~key:(QualIdent.from_ident formal.Type.var_name) ~data:arg)
  in
  let token = Expr.alpha_renaming token subst in
  let* keyed = keyed_token token in
  let token =
    match (keyed, key) with
    | None, None -> token_assertion ~loc token
    | Some keyed, Some key -> token_at ~loc token keyed key
    | Some _, None ->
        Error.type_error loc
          "crash from of an invariant whose crash part is keyed needs the key: I(args)[k]"
    | None, Some _ -> Error.internal_error loc "A crash key of a part that is not keyed"
  in
  let bound =
    List.map path.vars ~f:(fun var -> var.Type.var_name) |> Set.of_list (module Ident)
  in
  let mentions_bound arg =
    Set.exists (Expr.symbols arg) ~f:(fun qi ->
        QualIdent.is_local qi && Set.mem bound (QualIdent.unqualify qi))
  in
  (* An instance that depends on a bound variable opens every instance. *)
  let prefix = if List.exists args ~f:mentions_bound then [] else args in
  let granted, settles =
    unlent_part ~loc ~path ?at:key loans qi args
      (Expr.alpha_renaming part.spec_form subst)
  in
  Rewriter.return
    {
      given = Expr.mk_and ~loc [ inst; token ];
      granted;
      opened = [ Callable.invariant_mask_entry qi prefix ];
      settles;
    }

(** Splits the assertion [e] of a [crash from] in code that holds the [loans]. Its
    invariants occur positively: a condition is pure. A loan of an instance it gives up is
    settled: the loan's part, which the code holds, is the instance's at the lent key,
    which the crash part it grants leaves out. *)
let rec split_crash_from ~(loans : loan list) ~(path : crash_from_path) (e : expr) :
    crash_from Rewriter.t =
  let open Rewriter.Syntax in
  let loc = Expr.to_loc e in
  let split ?(path = path) e = split_crash_from ~loans ~path e in
  let leaf = { given = e; granted = e; opened = []; settles = [] } in
  let both p1 p2 =
    {
      given = p1.given;
      granted = p1.granted;
      opened = p1.opened @ p2.opened;
      settles = p1.settles @ p2.settles;
    }
  in
  let* invariant =
    match e with
    | App (Var qi, _, _) | App (ExprExt CrashKey, [ App (Var qi, _, _); _ ], _) ->
        crash_invariant qi
    | _ -> Rewriter.return None
  in
  match (invariant, e) with
  | Some decl, App (Var qi, args, _) -> instance_parts ~loc ~loans ~path decl qi args e
  | Some decl, App (ExprExt CrashKey, [ (App (Var qi, args, _) as inst); key ], _) ->
      instance_parts ~loc ~loans ~path ~key decl qi args inst
  | _, App (((And | Or) as op), es, attr) ->
      let path = { path with certain = (path.certain && Poly.(op = And)) } in
      let+ parts = Rewriter.List.map es ~f:(split ~path) in
      {
        given = App (op, List.map parts ~f:(fun p -> p.given), attr);
        granted = App (op, List.map parts ~f:(fun p -> p.granted), attr);
        opened = List.concat_map parts ~f:(fun p -> p.opened);
        settles = List.concat_map parts ~f:(fun p -> p.settles);
      }
  | _, App (Impl, [ guard; body ], attr) ->
      let+ body = split ~path:{ path with guards = guard :: path.guards } body in
      {
        body with
        given = App (Impl, [ guard; body.given ], attr);
        granted = App (Impl, [ guard; body.granted ], attr);
      }
  | _, App (Ite, [ cond; e1; e2 ], attr) ->
      let+ p1 = split ~path:{ path with guards = cond :: path.guards } e1
      and+ p2 =
        split ~path:{ path with guards = Expr.mk_not ~loc cond :: path.guards } e2
      in
      {
        (both p1 p2) with
        given = App (Ite, [ cond; p1.given; p2.given ], attr);
        granted = App (Ite, [ cond; p1.granted; p2.granted ], attr);
      }
  | _, Binder (((Forall | Exists) as kind), vars, trigs, body, attr) ->
      let path =
        match kind with
        | Forall -> { path with vars = path.vars @ vars }
        | _ -> { path with vars = path.vars @ vars; certain = false }
      in
      let+ body = split ~path body in
      let flat = match kind with Forall -> flatten ~loc vars body.granted | _ -> None in
      let granted =
        match flat with
        | Some granted -> granted
        | None when nested_resources body.granted ->
            Error.type_error loc
              "crash from cannot merge this quantifier into the one of the crash part, \
               whose guard must fix each variable of this one by an equation"
        | None -> Binder (kind, vars, trigs, body.granted, attr)
      in
      { body with given = Binder (kind, vars, trigs, body.given, attr); granted }
  | _ -> Rewriter.return leaf

(** [split_crash_from] at the top: the assertion must name an invariant. *)
let crash_from_parts ?(loans = []) (e : expr) : crash_from Rewriter.t =
  let open Rewriter.Syntax in
  let path = { guards = []; vars = []; certain = true } in
  let* parts = split_crash_from ~loans ~path e in
  if List.is_empty parts.opened then
    Error.type_error (Expr.to_loc e) "crash from needs an invariant with a crash part"
  else Rewriter.return parts

(** The free local variables of [e], with their types. *)
let free_locals (e : expr) : Type.var_decl list =
  let free = Set.filter (Expr.symbols e) ~f:QualIdent.is_local in
  let rec collect acc = function
    | Expr.App (Var qi, [], attr) when Set.mem free qi && not (Map.mem acc qi) ->
        Map.set acc ~key:qi ~data:attr.Expr.expr_type
    | App (_, es, _) -> List.fold es ~init:acc ~f:collect
    | Binder (_, _, _, body, _) -> collect acc body
  in
  collect (Map.empty (module QualIdent)) e
  |> Map.to_alist
  |> List.map ~f:(fun (qi, typ) ->
      Type.mk_var_decl ~loc:(Expr.to_loc e) (QualIdent.unqualify qi) typ)

(** A lemma that opens the invariants of [crash from e], gives up them and the tokens of
    their crash parts, and grants the parts. As an opening, its calls are checked against
    the mask: the code, or a caller, cannot have the invariants open. *)
let crash_from_lemma ~loc ~loans ?point (e : expr) :
    (qual_ident * expr list * (int * expr) list) Rewriter.t =
  let open Rewriter.Syntax in
  let* { given; granted; opened; settles } = crash_from_parts ~loans e in
  let formals = free_locals (Expr.mk_and ~loc [ given; granted ]) in
  let error msg =
    Stmt.mk_const_spec_error (error_kind, loc, msg)
    :: Option.value_map point ~default:[] ~f:(fun point -> [ default_point point ])
  in
  let requires =
    [
      Stmt.mk_spec
        ~spec_error:
          (error "An invariant here, or the token of its crash part, may not be held")
        given;
    ]
  in
  let bound = Callable.{ bound_kind = Opens; bound_entries = opened; bound_loc = loc } in
  let first = Callable.mask_head_name (fst (List.hd_exn opened)) in
  let name =
    Ident.fresh_member loc (Ident.name (QualIdent.unqualify first) ^ "$crash_from")
  in
  let lemma =
    Callable.mk_call_decl ~kind:Lemma ~name ~loc ~formals ~precond:requires
      ~postcond:[ Stmt.mk_spec granted ]
      ~status:UserFree ~bound ()
  in
  let+ lemma =
    Rewriter.introduce_typecheck_symbol' ~loc
      (Module.CallDef { call_decl = lemma; call_def = ProcDef { proc_body = None } })
  in
  (lemma, List.map formals ~f:Expr.from_var_decl, settles)

(** Replaces each [crash from] in a crash proof by a call of its lemma, and records the
    loans it settles in the variables [settled], one for each of the [loans]. *)
let rec lower_crash_from ~loans ~(settled : Type.var_decl list) ?point (stmt : Stmt.t) :
    Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  let lower_crash_from = lower_crash_from ~loans ~settled ?point in
  let loc = stmt.stmt_loc in
  match stmt.stmt_desc with
  | StmtExt (CrashFrom e) ->
      let+ lemma, args, settles = crash_from_lemma ~loc ~loans ?point e in
      let settle (i, cond) =
        let var = List.nth_exn settled i in
        Stmt.mk_assign ~loc
          [ QualIdent.from_ident var.Type.var_name ]
          (Expr.mk_or ~loc [ Expr.from_var_decl var; cond ])
      in
      Stmt.mk_block_stmt ~loc
        (Stmt.mk_call ~loc lemma args ~is_spawn:false :: List.map settles ~f:settle)
  | Block block ->
      let+ block_body = Rewriter.List.map block.block_body ~f:lower_crash_from in
      { stmt with stmt_desc = Block { block with block_body } }
  | Cond cond ->
      let+ cond_then = lower_crash_from cond.cond_then
      and+ cond_else = lower_crash_from cond.cond_else in
      { stmt with stmt_desc = Cond { cond with cond_then; cond_else } }
  | _ -> Rewriter.return stmt

(** Checks the caller's crash condition in a branch that runs [stmts] and then ends. *)
let discarded ctx ~loans ~loc ?(proof : proof option) (stmts : Stmt.t list) msg :
    Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  let fresh_bool name =
    let var = Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc name) Type.bool in
    let+ () =
      Rewriter.introduce_symbol
        (Module.VarDef { var_decl = var; var_init = None; var_is_free = NotFree })
    in
    var
  in
  let* settled = Rewriter.List.map loans ~f:(fun _ -> fresh_bool "$settled") in
  (* A proof's assertions get their errors here: the pass that gives them to the body's
     does not reach into a [crash with]. A default proof's are related to the point. *)
  let lower ?point stmt =
    let* stmt = lower_crash_from ~loans ~settled ?point stmt in
    Elaboration.rewrite_stmt_error_msg ctx.decl.call_decl_name stmt
  in
  let* stmts = Rewriter.List.map stmts ~f:lower in
  let* proof =
    Rewriter.Option.map proof ~f:(fun { proof_stmt; default_at = at } ->
        let* proof_stmt = lower ?point:at proof_stmt in
        match at with
        | None -> Rewriter.return proof_stmt
        | Some loc -> default_at ~loc proof_stmt)
  in
  let stmts = stmts @ Option.to_list proof in
  let+ nondet = fresh_bool "$crash" in
  let unsettled =
    List.map settled ~f:(fun var ->
        Stmt.mk_assign ~loc ~is_init:true
          [ QualIdent.from_ident var.Type.var_name ]
          (Expr.mk_bool ~loc false))
  in
  let settled = List.map settled ~f:Expr.from_var_decl in
  Stmt.mk_block_stmt ~loc ~kind:Ghost
    [
      Stmt.mk_havoc ~loc ~is_init:true (QualIdent.from_ident nondet.var_name);
      Stmt.mk_cond ~loc
        (Some (Expr.from_var_decl nondet))
        (Stmt.mk_block_stmt ~loc
           (unsettled @ stmts
           @ [
               check ctx ~loans ~settled ~loc msg;
               Stmt.mk_assume_expr ~loc (Expr.mk_bool ~loc false);
             ]))
        (Stmt.mk_block_stmt ~loc []);
    ]

(** [F ∗ C' ⊢ C]: the frame of a call together with the callee's crash condition entails
    the caller's, checked in a branch that runs [lemma], which gives up the callee's
    precondition and grants its crash condition. *)
let frame_check ctx ~loans ~loc (lemma : qual_ident) (call : Stmt.call_desc) ~args
    ~implicit ~proof msg : Stmt.t Rewriter.t =
  let call_stmt : Stmt.t =
    {
      stmt_desc =
        Basic
          (Call
             {
               call with
               call_name = lemma;
               call_args = args;
               call_lhs = [];
               call_implicit_args = implicit;
               call_is_spawn = false;
               call_is_init = false;
             });
      stmt_loc = loc;
    }
  in
  discarded ctx ~loans ~loc ?proof [ call_stmt ] msg

(** A crash point: the check, after the pending proof if there is one. *)
let point ctx state ~loc msg : (Stmt.t * state) Rewriter.t =
  let open Rewriter.Syntax in
  let loans = current_loans state in
  match state.proof with
  | Some proof when trivial ctx loans ->
      Error.type_error proof.stmt_loc
        "A crash proof needs a procedure with a crash condition or a loan"
  | None when trivial ctx loans -> Rewriter.return (Stmt.mk_block_stmt ~loc [], state)
  | proof -> (
      match proof_at ctx ~loc proof with
      | None -> Rewriter.return (check ctx ~loans ~loc msg, state)
      | proof ->
          let+ stmt = discarded ctx ~loans ~loc ?proof [] msg in
          ( stmt,
            {
              state with
              proof = None;
              default_used = state.default_used || is_default proof;
            } ))

let unconsumed_proof (proof : Stmt.t) =
  Error.type_error proof.stmt_loc "No crash point follows this proof"

(** Whether the callee's crash condition, instantiated with the call's arguments, is the
    caller's: then the call-site check holds trivially. *)
let same_condition ctx (callee : Callable.call_decl) (call : Stmt.call_desc) =
  let formals = callee.call_decl_formals in
  List.is_empty (Stmt.given_implicit_args call)
  && List.length formals = List.length call.call_args
  &&
  let subst =
    List.fold2_exn formals call.call_args
      ~init:(Map.empty (module QualIdent))
      ~f:(fun map formal arg ->
        Map.set map ~key:(QualIdent.from_ident formal.Type.var_name) ~data:arg)
  in
  match crash_specs callee with
  | [] -> false
  | specs ->
      let callee_condition =
        Expr.mk_and
          (List.map specs ~f:(fun spec -> Expr.alpha_renaming spec.Stmt.spec_form subst))
      in
      Expr.alpha_equal callee_condition ctx.source_condition

let call_msg = "A crash while this call runs may violate the crash condition"
let loop_msg = "A crash while this loop runs may violate the crash condition"
let call_committed_msg = "A crash after this call commits may violate the crash condition"

let unsupported_region_call loc =
  Error.unsupported_error loc
    "A call to a procedure whose crash behavior matters is not supported yet while an \
     invariant or atomic update is open"

(** Whether the lent flag [flag] lends key by key. *)
let keyed_flag (flag : expr) =
  match Expr.to_type flag |> Type.set_ghost false with
  | App (Map, _, _) -> true
  | _ -> false

(** The invariant [inv(args)] of a loan, with its declaration. *)
let loan_invariant ~loc (e : expr) :
    (qual_ident * expr list * Callable.call_decl) Rewriter.t =
  let open Rewriter.Syntax in
  match e with
  | App (Var inv, args, _) -> (
      let+ callee = find_callable inv in
      match callee with
      | Some { call_decl; _ } when Option.is_some (lent_flag call_decl) ->
          (inv, args, call_decl)
      | _ -> Error.internal_error loc "A loan names no invariant whose crash part is lent"
      )
  | _ -> Error.internal_error loc "A loan names no invariant whose crash part is lent"

let formals_map (decl : Callable.call_decl) args =
  List.fold2_exn decl.call_decl_formals args
    ~init:(Map.empty (module QualIdent))
    ~f:(fun map formal arg ->
      Map.set map ~key:(QualIdent.from_ident formal.Type.var_name) ~data:arg)

(** The crash part [part] at [key]: the body of its quantifier for the key. *)
let part_at ~loc (part : expr) (key : expr) : expr =
  match part with
  | Binder (Forall, [ vd ], _, body, _) ->
      Expr.alpha_renaming body
        (Map.singleton (module QualIdent) (QualIdent.from_ident vd.var_name) key)
  | _ -> Error.internal_error loc "A crash part lent by key is no quantifier over the key"

let make_loan ~loc (r : loan_ref) : loan Rewriter.t =
  let open Rewriter.Syntax in
  let* inv, args, decl = loan_invariant ~loc r.instance in
  let part, _ = Option.value_exn (crash_part decl) in
  let part = Expr.alpha_renaming part.spec_form (formals_map decl args) in
  let part = Option.value_map r.key ~default:part ~f:(part_at ~loc part) in
  let+ part = Elaboration.rewrite_inline_preds_expr (Set.empty (module QualIdent)) part in
  { inv; args; key = r.key; part; guard = None; loan_loc = loc }

let same_loan (l1 : loan) (l2 : loan) =
  QualIdent.equal l1.inv l2.inv
  && List.equal Expr.alpha_equal l1.args l2.args
  && Option.equal Expr.alpha_equal l1.key l2.key

let loan_error ~loc msg = [ Stmt.mk_const_spec_error (error_kind, loc, msg) ]

(** Adds [loan] to [loans]. A guarded loan of the same instance is not outstanding: a
    crash part is lent at most once. *)
let add_loan ~loc (loans : loan list) (loan : loan) : loan list =
  match List.find loans ~f:(same_loan loan) with
  | Some { guard = None; _ } ->
      Error.type_error loc
        (Printf.sprintf
           !"A loan of %{QualIdent#user} is outstanding here already"
           loan.inv)
  | _ -> loan :: List.filter loans ~f:(fun other -> not (same_loan loan other))

(** Takes the loan [e] from [loans]: one of the same invariant, which assertions show is
    of the same instance unless its arguments are syntactically the same. *)
let take_loan ~loc (loans : loan list) (r : loan_ref) :
    (Stmt.t list * loan list) Rewriter.t =
  let open Rewriter.Syntax in
  let* wanted = make_loan ~loc r in
  let candidates =
    List.filter loans ~f:(fun loan -> QualIdent.equal loan.inv wanted.inv)
  in
  let taken =
    match List.find candidates ~f:(same_loan wanted) with
    | Some loan -> loan
    | None -> (
        match candidates with
        | [ loan ] -> loan
        | [] ->
            Error.type_error loc
              (Printf.sprintf
                 !"No loan of %{QualIdent#user} is outstanding here"
                 wanted.inv)
        | _ ->
            Error.type_error loc
              (Printf.sprintf
                 !"Several loans of %{QualIdent#user} are outstanding here: their \
                   arguments must be the same as written"
                 wanted.inv))
  in
  let outstanding =
    Option.map taken.guard ~f:(fun guard ->
        Stmt.mk_assert_expr ~loc
          ~spec_error:(loan_error ~loc "This loan may not be outstanding here")
          guard)
  in
  let asserts =
    Option.to_list outstanding
    @ List.filter_map
        (List.zip_exn
           (Option.to_list taken.key @ taken.args)
           (Option.to_list wanted.key @ wanted.args))
        ~f:(fun (a, b) ->
          if Expr.alpha_equal a b then None
          else
            Some
              (Stmt.mk_assert_expr ~loc
                 ~spec_error:
                   [
                     Stmt.mk_const_spec_error
                       ( error_kind,
                         loc,
                         "The loan taken here may be of another instance or key" );
                   ]
                 (Expr.mk_eq ~loc a b)))
  in
  Rewriter.return (asserts, List.filter loans ~f:(fun loan -> not (phys_equal loan taken)))

(** The lowering of [lend] or [repay]: the lent flag of the invariant of [r], open here,
    is set or cleared, at the key of [r] if it has one; and the variables the lowering
    needs. Lending needs the flag clear; repaying, a loan, which only the flag's being set
    allows. *)
let flip_flag ~loc (r : loan_ref) ~from : (Stmt.t * Type.var_decl list) Rewriter.t =
  let open Rewriter.Syntax in
  let+ _, args, decl = loan_invariant ~loc r.instance in
  let flag =
    Expr.alpha_renaming (Option.value_exn (lent_flag decl)) (formals_map decl args)
  in
  let lent_already =
    loan_error ~loc "The crash part of this invariant may be lent already"
  in
  match (flag, r.key) with
  | App (Read, [ target; App (Var field, [], _) ], _), Some key ->
      let typ = Expr.to_type flag |> Type.set_ghost true in
      let value = Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc "$lent") typ in
      let current = Expr.from_var_decl value in
      let read =
        Stmt.mk_field_read ~loc (QualIdent.from_ident value.var_name) field target
      in
      let clear =
        Stmt.mk_assert_expr ~loc ~spec_error:lent_already
          (Expr.mk_not ~loc (Expr.mk_maplookup ~loc current key))
      in
      let write =
        Stmt.mk_field_write ~loc target field
          (Expr.mk_mapupdate ~loc current key (Expr.mk_bool ~loc (not from)))
      in
      ( Stmt.mk_block_stmt ~loc ~kind:Ghost
          (if from then [ read; write ] else [ read; clear; write ]),
        [ value ] )
  | App (Read, [ target; (App (Var field, [], _) as field_expr) ], _), None ->
      let clear =
        Stmt.mk_assert_expr ~loc ~spec_error:lent_already
          (Expr.mk_app ~loc ~typ:Type.perm Own
             [ target; field_expr; Expr.mk_bool ~loc false; Expr.mk_real ~loc 1.0 ])
      in
      let write = Stmt.mk_field_write ~loc target field (Expr.mk_bool ~loc (not from)) in
      ( Stmt.mk_block_stmt ~loc ~kind:Ghost (if from then [ write ] else [ clear; write ]),
        [] )
  | _ -> Error.internal_error loc "A lent flag is not a field location"

(** The explicit formals of [callee] replaced by the arguments of [call] in [e]. *)
let subst_call_args ~loc (callee : Callable.call_decl) (call : Stmt.call_desc) e =
  let explicit, implicit =
    List.partition_tf callee.call_decl_formals ~f:(fun formal ->
        not formal.Type.var_implicit)
  in
  let vars = Expr.local_vars e in
  if List.exists implicit ~f:(fun formal -> Set.mem vars formal.var_name) then
    Error.unsupported_error loc "A loan over an implicit parameter is not supported yet"
  else
    match List.zip explicit call.call_args with
    | Unequal_lengths -> Error.internal_error loc "A call's arguments do not match"
    | Ok pairs ->
        Expr.alpha_renaming e
          (List.fold pairs
             ~init:(Map.empty (module QualIdent))
             ~f:(fun map (formal, arg) ->
               Map.set map ~key:(QualIdent.from_ident formal.Type.var_name) ~data:arg))

(** A physical step: the check before it, and whether the condition's families are dirty
    after it. *)
let step ctx state ~loc ~touched : (Stmt.t list * state) Rewriter.t =
  let open Rewriter.Syntax in
  let touched = dirties state touched in
  if state.dirty && state.region = 0 then
    let+ check, state = point ctx state ~loc point_msg in
    ([ check ], { state with dirty = touched })
  else Rewriter.return ([], { state with dirty = state.dirty || touched })

(** The checks of a call to a procedure: before it, the frame with the callee's crash
    condition; for a logically atomic callee also after it, when the frame holds the
    atomic postcondition. Afterwards the condition holds again. A spawned thread's crash
    condition is [true]: what it takes is lost at a crash. The callee covers the loans it
    takes and those it returns; the frame, the caller's others. *)
let rewrite_call ctx state ~loc (call : Stmt.call_desc) (callee : Callable.call_decl) :
    (Stmt.t list * Stmt.t list * state) Rewriter.t =
  let open Rewriter.Syntax in
  let* taken, kept =
    Rewriter.List.fold_left (repays callee)
      ~init:([], current_loans state)
      ~f:(fun (asserts, loans) e ->
        let+ more, loans =
          take_loan ~loc loans (map_loan_ref e ~f:(subst_call_args ~loc callee call))
        in
        (asserts @ more, loans))
  in
  let* given =
    match lends callee with
    | _ :: _ when call.call_is_spawn ->
        Error.type_error loc "A spawned call cannot return a loan"
    | es ->
        Rewriter.List.map es ~f:(fun e ->
            make_loan ~loc (map_loan_ref e ~f:(subst_call_args ~loc callee call)))
  in
  let loan_call = not (List.is_empty (repays callee) && List.is_empty given) in
  let finish state =
    {
      state with
      loans =
        Option.map state.loans ~f:(fun _ -> List.fold given ~init:kept ~f:(add_loan ~loc));
    }
  in
  (* As written: its inline predicates are expanded with the lemma it goes into, where its
     formals are in scope. *)
  let callee_condition =
    if call.call_is_spawn then []
    else
      List.map (crash_specs callee) ~f:(fun spec ->
          { spec with Stmt.spec_atomic = false; spec_error = [] })
  in
  let* spec_fams =
    specs_families
      (if call.call_is_spawn then callee.call_decl_precond
       else callee.call_decl_precond @ callee.call_decl_postcond)
  in
  let relevant =
    (not (List.is_empty callee_condition))
    || touches ctx spec_fams || loan_call
    || not (List.is_empty kept)
  in
  if Callable.is_physical_atomic callee then
    if loan_call then
      Error.unsupported_error loc "A physically atomic procedure cannot lend or repay"
    else
      let+ before, state = step ctx state ~loc ~touched:(touches ctx spec_fams) in
      (taken @ before, [], finish state)
  else if state.region > 0 then
    if relevant then unsupported_region_call loc
    else Rewriter.return (taken, [], finish state)
  else if not relevant then
    let+ before, state = step ctx state ~loc ~touched:false in
    (taken @ before, [], finish state)
  else if trivial ctx kept then
    let+ () =
      match state.proof with
      | Some proof -> unconsumed_proof proof
      | None -> Rewriter.return ()
    in
    (taken, [], finish { state with dirty = false })
  else if
    (not call.call_is_spawn) && List.is_empty kept && (not loan_call)
    && same_condition ctx callee call
  then Rewriter.return ([], [], { state with dirty = false })
  else
    let ensures = callee_condition in
    let* pre_lemma =
      check_lemma ~loc ~callee ~formals:callee.call_decl_formals
        ~requires:(non_atomic callee.call_decl_precond)
        ~ensures
    in
    let proof = proof_at ctx ~loc state.proof in
    let* before =
      frame_check ctx ~loans:kept ~loc pre_lemma call ~args:call.call_args
        ~implicit:call.call_implicit_args ~proof call_msg
    in
    let state =
      finish
        {
          state with
          dirty = false;
          proof = None;
          default_used = state.default_used || is_default proof;
        }
    in
    if (not (is_atomic_spec callee)) || call.call_is_spawn then
      Rewriter.return (taken @ [ before ], [], state)
    else if List.length call.call_lhs <> List.length callee.call_decl_returns then
      Error.unsupported_error loc
        "A crash check after this call needs all of its results assigned"
    else
      let returns =
        List.map callee.call_decl_returns ~f:(fun (ret : Type.var_decl) ->
            { ret with var_implicit = false })
      in
      let* post_lemma =
        check_lemma ~loc ~callee
          ~formals:(callee.call_decl_formals @ returns)
          ~requires:(non_atomic callee.call_decl_postcond)
          ~ensures
      in
      let* lhs =
        Rewriter.List.map call.call_lhs ~f:(fun qi ->
            let* symbol = Rewriter.find qi in
            let+ var_decl = Rewriter.Symbol.reify_var_decl symbol in
            Expr.from_var_decl var_decl)
      in
      let proof = proof_at ctx ~loc state.committed_proof in
      let* after =
        frame_check ctx ~loans:kept ~loc post_lemma call ~args:(call.call_args @ lhs)
          ~implicit:call.call_implicit_args ~proof call_committed_msg
      in
      Rewriter.return
        ( taken @ [ before ],
          [ after ],
          {
            state with
            committed_proof = None;
            default_used = state.default_used || is_default proof;
          } )

(** Whether [stmt] contains a physical step: a crash point inside an open region is its
    opening. *)
let rec contains_step (stmt : Stmt.t) : bool Rewriter.t =
  let open Rewriter.Syntax in
  match stmt.stmt_desc with
  | Block { block_kind = Atomic; _ } -> Rewriter.return true
  | Block { block_body; _ } -> Rewriter.List.exists block_body ~f:contains_step
  | Cond { cond_then; cond_else; _ } ->
      let* t = contains_step cond_then in
      if t then Rewriter.return true else contains_step cond_else
  | Loop _ -> Rewriter.return true
  | StmtExt (CrashWith _) -> Rewriter.return false
  | StmtExt _ -> Rewriter.return true
  | Basic (Call { call_name; _ }) -> (
      let+ callee = find_callable call_name in
      match callee with
      | Some { call_decl = { call_decl_kind = Proc; _ }; _ } -> true
      | _ -> false)
  | Basic (FieldWrite { field_write_field; _ }) -> (
      let+ field = Rewriter.resolve_and_find_opt ~read_only:true field_write_field in
      match field with
      | Some (_, symbol) -> (
          match Rewriter.Symbol.orig_symbol symbol with
          | Module.FieldDef { field_is_ghost; _ } -> not field_is_ghost
          | _ -> true)
      | None -> true)
  | Basic (New _) | Basic (BasicStmtExt _) -> Rewriter.return true
  | Basic _ -> Rewriter.return false

(** Opens (+1) or closes (-1) an invariant or atomic update. *)
let region_change (stmt : Stmt.t) : int Rewriter.t =
  let open Rewriter.Syntax in
  match stmt.stmt_desc with
  | Basic (AUAction { auaction_kind = OpenAU _ }) -> Rewriter.return 1
  | Basic (AUAction { auaction_kind = CommitAU _ | AbortAU _ }) -> Rewriter.return (-1)
  | Basic (Use { use_kind; use_name; _ }) -> (
      let+ callee = find_callable use_name in
      match callee with
      | Some { call_decl = { call_decl_kind = Invariant; _ }; _ } -> (
          match use_kind with Unfold -> 1 | Fold -> -1)
      | _ -> 0)
  | _ -> Rewriter.return 0

let is_ghost_field qi =
  let open Rewriter.Syntax in
  let+ field = Rewriter.resolve_and_find_opt ~read_only:true qi in
  match field with
  | Some (_, symbol) -> (
      match Rewriter.Symbol.orig_symbol symbol with
      | Module.FieldDef { field_is_ghost; _ } -> field_is_ghost
      | _ -> false)
  | None -> false

(** Whether a ghost step may change the chunks of the condition's families. *)
let ghost_step_touches ctx (stmt : Stmt.t) : bool Rewriter.t =
  let open Rewriter.Syntax in
  let names qi = Set.singleton (module QualIdent) qi in
  match stmt.stmt_desc with
  | Basic (Spec (Exhale, spec)) ->
      let+ fams = families spec.spec_form in
      touches ctx fams
  | Basic (Fpu { fpu_field; _ }) ->
      let+ fams =
        families (Expr.mk_app ~loc:stmt.stmt_loc ~typ:Type.bool (Var fpu_field) [])
      in
      touches ctx (Set.union fams (names fpu_field))
  | Basic (FieldWrite { field_write_field; _ }) ->
      Rewriter.return (touches ctx (names field_write_field))
  | Basic (Use { use_name; _ }) -> (
      let* callee = find_callable use_name in
      match callee with
      | Some { call_def = FuncDef { func_body = Some body }; _ } ->
          let+ fams = families body in
          touches ctx (Set.add fams use_name)
      | _ -> Rewriter.return true)
  | Basic (Call { call_name; _ }) -> (
      let* callee = find_callable call_name in
      match callee with
      | Some { call_decl; _ } ->
          let+ fams = specs_families call_decl.call_decl_precond in
          touches ctx fams
      | None -> Rewriter.return true)
  | Basic (AUAction { auaction_kind = CommitAU _ | AbortAU _ }) -> Rewriter.return true
  | Basic (BasicStmtExt _) | StmtExt _ -> Rewriter.return true
  | _ -> Rewriter.return false

let physical_step ctx state (stmt : Stmt.t) ~touched =
  let open Rewriter.Syntax in
  let loc = stmt.stmt_loc in
  let+ before, state = step ctx state ~loc ~touched in
  match before with
  | [] -> (stmt, state)
  | before -> (Stmt.mk_block_stmt ~loc (before @ [ stmt ]), state)

(** The first [crash with] in [stmt]. *)
let rec find_crash_with (stmt : Stmt.t) : Stmt.t option =
  match stmt.stmt_desc with
  | StmtExt (CrashWith proof) -> Some proof
  | Block { block_body; _ } -> List.find_map block_body ~f:find_crash_with
  | Cond { cond_then; cond_else; _ } ->
      Option.first_some (find_crash_with cond_then) (find_crash_with cond_else)
  | Loop { loop_prebody; loop_postbody; _ } ->
      Option.first_some (find_crash_with loop_prebody) (find_crash_with loop_postbody)
  | _ -> None

(** The first [crash from] in [stmt] outside crash proofs. *)
let rec find_crash_from (stmt : Stmt.t) : location option =
  match stmt.stmt_desc with
  | StmtExt (CrashFrom _) -> Some stmt.stmt_loc
  | Block { block_body; _ } -> List.find_map block_body ~f:find_crash_from
  | Cond { cond_then; cond_else; _ } ->
      Option.first_some (find_crash_from cond_then) (find_crash_from cond_else)
  | Loop { loop_prebody; loop_postbody; _ } ->
      Option.first_some (find_crash_from loop_prebody) (find_crash_from loop_postbody)
  | _ -> None

let modified_vars (stmt : Stmt.t) : IdentSet.t Rewriter.t =
  let open Rewriter.Syntax in
  let+ ext_hooks = Rewriter.current_ext_hooks in
  Stmt.make_stmt_local_vars_modified
    ~basic_stmt_ext_local_vars_modified:ext_hooks.basic_stmt_ext_local_vars_modified
    ~stmt_ext_local_vars_modified:ext_hooks.stmt_ext_local_vars_modified stmt
  |> Set.of_list (module Ident)

(** The context of crash conditions [specs], with [stmt] the code they hold throughout,
    which must not assign their variables. *)
let make_context ~(scope : string) ~decl ~default_proof (specs : Stmt.spec list)
    (stmt : Stmt.t) : context Rewriter.t =
  let open Rewriter.Syntax in
  let spec = List.hd_exn specs in
  let source_condition =
    Expr.mk_and (List.map specs ~f:(fun spec -> spec.Stmt.spec_form))
  in
  let* condition =
    Elaboration.rewrite_inline_preds_expr (Set.empty (module QualIdent)) source_condition
  in
  let* condition_families = families condition in
  let* modified = modified_vars stmt in
  match Set.choose (Set.inter modified (Expr.local_vars source_condition)) with
  | Some var ->
      Error.type_error (Expr.to_loc spec.spec_form)
        (Printf.sprintf
           !"The crash condition mentions %{Ident#user}, which the %s assigns"
           var scope)
  | None ->
      Rewriter.return
        {
          condition;
          source_condition;
          condition_loc = Expr.to_loc spec.spec_form;
          condition_families;
          decl;
          default_proof;
        }

(** A loop's crash condition: its own, whose frame check is at its entry, or the enclosing
    one. *)
let loop_context ctx state ~loc (loop : Stmt.loop_desc) :
    (context * Stmt.t list * bool) Rewriter.t =
  let open Rewriter.Syntax in
  match
    List.filter_map loop.loop_contract_ext ~f:(function
      | Crashes spec -> Some spec
      | _ -> None)
  with
  | [] -> (
      match state.proof with
      | Some proof -> unconsumed_proof proof
      | None -> Rewriter.return (ctx, [], false))
  | specs ->
      let body = Stmt.mk_block_stmt ~loc [ loop.loop_prebody; loop.loop_postbody ] in
      let* inner =
        make_context ~scope:"loop" ~decl:ctx.decl ~default_proof:None specs body
      in
      let same = Expr.alpha_equal inner.source_condition ctx.source_condition in
      (* The default proof proves the procedure's condition. *)
      let inner =
        if same then { inner with default_proof = ctx.default_proof } else inner
      in
      if same && Option.is_none state.proof then Rewriter.return (inner, [], false)
      else
        let give_up =
          List.map loop.loop_contract ~f:(fun spec ->
              Stmt.mk_exhale_spec ~loc { spec with Stmt.spec_atomic = false })
        in
        let grant = Stmt.mk_inhale_expr ~loc inner.condition in
        let proof = proof_at ctx ~loc state.proof in
        let+ entry = discarded ctx ~loans:[] ~loc ?proof (give_up @ [ grant ]) loop_msg in
        (inner, [ entry ], is_default proof)

(** Whether [stmt] lends, repays or calls a procedure that does. *)
let rec uses_loans (stmt : Stmt.t) : bool Rewriter.t =
  let open Rewriter.Syntax in
  match stmt.stmt_desc with
  | StmtExt (Lend _ | Repay _) -> Rewriter.return true
  | Block { block_body; _ } -> Rewriter.List.exists block_body ~f:uses_loans
  | Cond { cond_then; cond_else; _ } ->
      let* t = uses_loans cond_then in
      if t then Rewriter.return true else uses_loans cond_else
  | Loop { loop_prebody; loop_postbody; _ } ->
      let* t = uses_loans loop_prebody in
      if t then Rewriter.return true else uses_loans loop_postbody
  | Basic (Call { call_name; _ }) -> (
      let+ callee = find_callable call_name in
      match callee with
      | Some { call_decl; _ } ->
          not (List.is_empty (lends call_decl) && List.is_empty (repays call_decl))
      | None -> false)
  | _ -> Rewriter.return false

let same_guard g1 g2 = Option.equal Expr.alpha_equal g1 g2

let same_loans l1 l2 =
  List.length l1 = List.length l2
  && List.for_all l1 ~f:(fun loan ->
      List.exists l2 ~f:(fun other ->
          same_loan loan other && same_guard loan.guard other.guard))

(** The one loan of [loan]'s invariant in [loans] other than those [matched] already. *)
let sole_other (loans : loan list) ~(matched : loan list) (loan : loan) =
  match
    List.filter loans ~f:(fun other ->
        QualIdent.equal other.inv loan.inv
        && not (List.exists matched ~f:(same_loan other)))
  with
  | [ other ] -> Some other
  | _ -> None

(** Loans of an invariant that each branch holds one of, named differently: their
    arguments become fresh variables that the branches set, so that they are one loan
    after the conditional. Returns the assignments of each branch, the branches' loans,
    and the variables. *)
let unify_loans ~loc (l1 : loan list) (l2 : loan list) :
    (Stmt.t list * Stmt.t list * loan list * loan list * Type.var_decl list) Rewriter.t =
  let open Rewriter.Syntax in
  let pairs =
    List.filter_map l1 ~f:(fun loan ->
        if List.exists l2 ~f:(same_loan loan) then None
        else
          match (sole_other l2 ~matched:l1 loan, sole_other l1 ~matched:l2 loan) with
          | Some other, Some self
            when phys_equal self loan
                 && same_guard loan.guard other.guard
                 && Bool.equal (Option.is_some loan.key) (Option.is_some other.key) ->
              Some (loan, other)
          | _ -> None)
  in
  Rewriter.List.fold_left pairs ~init:([], [], l1, l2, [])
    ~f:(fun (set_then, set_else, l1, l2, vars) (left, right) ->
      let fresh (e : expr) =
        Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc "$loan")
          (Expr.to_type e |> Type.set_ghost true)
      in
      let named l = Option.to_list l.key @ l.args in
      let new_vars = List.map (named left) ~f:fresh in
      let set (l : loan) =
        List.map2_exn new_vars (named l) ~f:(fun v e ->
            Stmt.mk_assign ~loc [ QualIdent.from_ident v.Type.var_name ] e)
      in
      let exprs = List.map new_vars ~f:Expr.from_var_decl in
      let key, args =
        match (left.key, exprs) with
        | Some _, key :: args -> (Some key, args)
        | _ -> (None, exprs)
      in
      let instance = Expr.mk_app ~loc ~typ:Type.perm (Var left.inv) args in
      let* () =
        Rewriter.List.iter new_vars ~f:(fun var_decl ->
            Rewriter.introduce_symbol
              (Module.VarDef { Stmt.var_decl; var_init = None; var_is_free = NotFree }))
      in
      let+ merged = make_loan ~loc:left.loan_loc { instance; key } in
      let merged = { merged with guard = left.guard } in
      let replace loans old =
        merged :: List.filter loans ~f:(fun l -> not (phys_equal l old))
      in
      ( set left @ set_then,
        set right @ set_else,
        replace l1 left,
        replace l2 right,
        new_vars @ vars ))

(** The loans after a conditional, and the assignments that end its branches: a loan the
    branches disagree on is guarded by a fresh variable that they set. *)
let merge_loans ~loc (state_then : state) (state_else : state) :
    (Stmt.t list * Stmt.t list * loan list option * Type.var_decl list) Rewriter.t =
  let open Rewriter.Syntax in
  match (state_then.loans, state_else.loans) with
  | None, loans | loans, None -> Rewriter.return ([], [], loans, state_else.guard_vars)
  | Some l1, Some l2 ->
      let+ unify_then, unify_else, l1, l2, unify_vars = unify_loans ~loc l1 l2 in
      let only_in loans others =
        List.filter loans ~f:(fun loan -> not (List.exists others ~f:(same_loan loan)))
      in
      let pairs =
        List.map l1 ~f:(fun loan -> (Some loan, List.find l2 ~f:(same_loan loan)))
        @ List.map (only_in l2 l1) ~f:(fun loan -> (None, Some loan))
      in
      let guard_of = function
        | None -> Expr.mk_bool ~loc false
        | Some { guard = None; _ } -> Expr.mk_bool ~loc true
        | Some { guard = Some guard; _ } -> guard
      in
      List.fold pairs
        ~init:(unify_then, unify_else, Some [], unify_vars @ state_else.guard_vars)
        ~f:(fun (set_then, set_else, loans, vars) (in_then, in_else) ->
          let loan = Option.value_exn (Option.first_some in_then in_else) in
          let loans = Option.value_exn loans in
          match (in_then, in_else) with
          | Some l, Some r when same_guard l.guard r.guard ->
              (set_then, set_else, Some (l :: loans), vars)
          | _ ->
              let var =
                Type.mk_var_decl ~ghost:true ~loc (Ident.fresh loc "$lent") Type.bool
              in
              let set guard =
                Stmt.mk_assign ~loc [ QualIdent.from_ident var.var_name ] (guard_of guard)
              in
              ( set in_then :: set_then,
                set in_else :: set_else,
                Some ({ loan with guard = Some (Expr.from_var_decl var) } :: loans),
                var :: vars ))

(** At a return, the loans outstanding must be those the procedure declares it returns. *)
let exit_loans ctx ~loc (decl : Callable.call_decl) state : Stmt.t list Rewriter.t =
  let open Rewriter.Syntax in
  match state.loans with
  | None -> Rewriter.return []
  | Some loans ->
      let* asserts, rest =
        Rewriter.List.fold_left (lends decl) ~init:([], loans)
          ~f:(fun (asserts, loans) e ->
            let+ more, loans = take_loan ~loc loans e in
            (asserts @ more, loans))
      in
      let returned loan =
        match loan.guard with
        | Some guard ->
            Stmt.mk_assert_expr ~loc
              ~spec_error:
                (loan_error ~loc:loan.loan_loc
                   "This loan may be outstanding on return, which the procedure does not \
                    declare with lends")
              (Expr.mk_app ~loc ~typ:Type.bool Not [ guard ])
        | None ->
            Error.type_error loan.loan_loc
              (Printf.sprintf
                 !"This loan of %{QualIdent#user} is outstanding when %{Ident#user} \
                   returns, which does not declare it with lends"
                 loan.inv ctx.decl.call_decl_name)
      in
      Rewriter.return (asserts @ List.map rest ~f:returned)

let rec rewrite_stmt ctx state (stmt : Stmt.t) : (Stmt.t * state) Rewriter.t =
  let open Rewriter.Syntax in
  let loc = stmt.stmt_loc in
  match stmt.stmt_desc with
  | Block ({ block_kind = Atomic; _ } as block) ->
      let* lending = uses_loans stmt in
      if not lending then physical_step ctx state stmt ~touched:true
      else
        let* before, state = step ctx state ~loc ~touched:true in
        let+ body, inner =
          rewrite_stmts ctx { state with region = state.region + 1 } block.block_body
        in
        ( Stmt.mk_block_stmt ~loc
            (before @ [ { stmt with stmt_desc = Block { block with block_body = body } } ]),
          { inner with region = state.region; dirty = true } )
  | Block block ->
      let+ body, state = rewrite_stmts ctx state block.block_body in
      ({ stmt with stmt_desc = Block { block with block_body = body } }, state)
  | Cond cond ->
      let* cond_then, state_then = rewrite_stmt ctx state cond.cond_then in
      let* cond_else, state_else =
        rewrite_stmt ctx { state with guard_vars = state_then.guard_vars } cond.cond_else
      in
      let* set_then, set_else, loans, guard_vars =
        merge_loans ~loc state_then state_else
      in
      let extend (branch : Stmt.t) = function
        | [] -> branch
        | sets ->
            Stmt.mk_block_stmt ~loc:branch.stmt_loc
              [ branch; Stmt.mk_block_stmt ~loc ~kind:Ghost sets ]
      in
      let cond_then = extend cond_then set_then in
      let cond_else = extend cond_else set_else in
      (* A branch consumes its own proofs; one from before stays pending unless both
         branches consume it. *)
      let branch_proof (branch : state) =
        match branch.proof with
        | Some proof when not (Option.equal phys_equal branch.proof state.proof) ->
            unconsumed_proof proof
        | proof -> Rewriter.return proof
      in
      let* proof_then = branch_proof state_then in
      let+ proof_else = branch_proof state_else in
      ( { stmt with stmt_desc = Cond { cond with cond_then; cond_else } },
        {
          dirty = state_then.dirty || state_else.dirty;
          region = Int.max state_then.region state_else.region;
          proof = Option.first_some proof_then proof_else;
          committed_proof = None;
          loans;
          guard_vars;
          default_used = state_then.default_used || state_else.default_used;
        } )
  | Loop loop ->
      (* An iteration may start in any state its invariant allows. *)
      if List.exists (current_loans state) ~f:(fun loan -> Option.is_some loan.guard) then
        Error.unsupported_error loc
          "A loop where a loan may be outstanding or not is not supported yet";
      let* inner, entry, entry_default = loop_context ctx state ~loc loop in
      let* loop_prebody, iteration =
        rewrite_stmt inner
          {
            initial with
            region = state.region;
            loans = state.loans;
            guard_vars = state.guard_vars;
          }
          loop.loop_prebody
      in
      let* loop_postbody, last = rewrite_stmt inner iteration loop.loop_postbody in
      let+ () =
        match last.proof with
        | Some proof -> unconsumed_proof proof
        | None -> Rewriter.return ()
      in
      begin match (state.loans, last.loans) with
      | Some before, Some after when not (same_loans before after) ->
          Error.type_error loc "This loop changes the loans outstanding"
      | _ -> ()
      end;
      let stmt =
        { stmt with stmt_desc = Loop { loop with loop_prebody; loop_postbody } }
      in
      ( (if List.is_empty entry then stmt else Stmt.mk_block_stmt ~loc (entry @ [ stmt ])),
        {
          state with
          dirty = true;
          proof = None;
          guard_vars = last.guard_vars;
          default_used = state.default_used || entry_default || last.default_used;
        } )
  | StmtExt (CrashWith proof) -> (
      match state.proof with
      | Some _ ->
          Error.type_error proof.stmt_loc "The next crash point already has a proof"
      | None ->
          Rewriter.return
            (Stmt.mk_block_stmt ~loc [], { state with dirty = true; proof = Some proof }))
  | StmtExt (CrashFrom _) -> Error.type_error loc crash_from_msg
  | StmtExt (Lend r) ->
      let* loan = make_loan ~loc r in
      let+ lowered, vars = flip_flag ~loc r ~from:false in
      ( lowered,
        {
          state with
          dirty = true;
          loans = Option.map state.loans ~f:(fun loans -> add_loan ~loc loans loan);
          guard_vars = vars @ state.guard_vars;
        } )
  | StmtExt (Repay r) ->
      let* asserts, loans = take_loan ~loc (current_loans state) r in
      let+ lowered, vars = flip_flag ~loc r ~from:true in
      ( Stmt.mk_block_stmt ~loc (asserts @ [ lowered ]),
        {
          state with
          dirty = true;
          loans = Option.map state.loans ~f:(fun _ -> loans);
          guard_vars = vars @ state.guard_vars;
        } )
  | StmtExt _ ->
      Error.unsupported_error loc
        "This statement is not supported yet in a procedure with a crash condition"
  | Basic (BasicStmtExt _) -> physical_step ctx state stmt ~touched:true
  | Basic (Return _) ->
      let* before, state =
        if state.dirty && state.region = 0 then
          let+ check, state = point ctx state ~loc exit_msg in
          ([ check ], state)
        else Rewriter.return ([], state)
      in
      let+ asserts = exit_loans ctx ~loc ctx.decl state in
      ( Stmt.mk_block_stmt ~loc (before @ asserts @ [ stmt ]),
        { state with dirty = false; loans = None } )
  | Basic (Call call) -> (
      let* callee = find_callable call.call_name in
      match callee with
      | Some { call_decl = { call_decl_kind = Proc; _ } as callee; _ } ->
          let+ before, after, state = rewrite_call ctx state ~loc call callee in
          if List.is_empty before && List.is_empty after then (stmt, state)
          else (Stmt.mk_block_stmt ~loc (before @ [ stmt ] @ after), state)
      | _ ->
          let+ dirty = ghost_step_touches ctx stmt in
          (stmt, { state with dirty = state.dirty || dirties state dirty }))
  | Basic (FieldWrite { field_write_field; _ }) ->
      let* ghost = is_ghost_field field_write_field in
      let* touched = ghost_step_touches ctx stmt in
      if ghost then
        Rewriter.return (stmt, { state with dirty = state.dirty || dirties state touched })
      else physical_step ctx state stmt ~touched
  | Basic (New _) -> physical_step ctx state stmt ~touched:false
  | Basic _ ->
      let+ dirty = ghost_step_touches ctx stmt in
      (stmt, { state with dirty = state.dirty || dirties state dirty })

and rewrite_stmts ctx state (stmts : Stmt.t list) : (Stmt.t list * state) Rewriter.t =
  let open Rewriter.Syntax in
  let rec go acc state = function
    | [] -> Rewriter.return (List.rev acc, state)
    | stmt :: rest ->
        let* change = region_change stmt in
        let* opening_check =
          if change > 0 && state.region = 0 && state.dirty then
            let* step = Rewriter.List.exists rest ~f:contains_step in
            if step then
              let+ check, state = point ctx state ~loc:stmt.stmt_loc point_msg in
              ([ check ], { state with dirty = false })
            else Rewriter.return ([], state)
          else Rewriter.return ([], state)
        in
        let opening_check, state = opening_check in
        (* A proof right after a call is offered to the check after its commit first. *)
        let committed_proof, rest' =
          match (stmt.stmt_desc, rest) with
          | Basic (Call _), { stmt_desc = StmtExt (CrashWith proof); _ } :: rest' ->
              (Some proof, rest')
          | _ -> (None, rest)
        in
        let* stmt, state = rewrite_stmt ctx { state with committed_proof } stmt in
        let state = { state with region = Int.max 0 (state.region + change) } in
        let rest =
          match state.committed_proof with
          | Some proof ->
              Stmt.{ stmt_desc = StmtExt (CrashWith proof); stmt_loc = proof.stmt_loc }
              :: rest'
          | None -> rest'
        in
        go
          ((stmt :: List.rev opening_check) @ acc)
          { state with committed_proof = None }
          rest
  in
  go [] state stmts

(** Whether the field [qi] is the lent flag of an invariant, which is declared in the
    field's module. *)
let is_lent_flag (qi : qual_ident) : bool Rewriter.t =
  let open Rewriter.Syntax in
  match QualIdent.path qi with
  | [] -> Rewriter.return false
  | _ ->
      let+ m = Rewriter.find_and_reify_module (QualIdent.pop qi) in
      List.exists m.mod_def ~f:(function
        | Module.SymbolDef (CallDef { call_decl; _ }) -> (
            match lent_flag call_decl with
            | Some (App (Read, [ _; App (Var field, [], _) ], _)) ->
                QualIdent.equal field qi
            | _ -> false)
        | _ -> false)

(** Only [lend] and [repay] change a lent flag, which is allocated [false], or [false] at
    every key. *)
let rec check_flag_writes (stmt : Stmt.t) : unit Rewriter.t =
  let open Rewriter.Syntax in
  let loc = stmt.stmt_loc in
  match stmt.stmt_desc with
  | Block { block_body; _ } -> Rewriter.List.iter block_body ~f:check_flag_writes
  | Cond { cond_then; cond_else; _ } ->
      let* () = check_flag_writes cond_then in
      check_flag_writes cond_else
  | Loop { loop_prebody; loop_postbody; _ } ->
      let* () = check_flag_writes loop_prebody in
      check_flag_writes loop_postbody
  | Basic (FieldWrite { field_write_field; _ }) ->
      let+ lent = is_lent_flag field_write_field in
      if lent then Error.type_error loc "A lent flag changes only by lend and repay"
  | Basic (New { new_args; _ }) ->
      Rewriter.List.iter new_args ~f:(fun (field, init) ->
          let+ lent = is_lent_flag field in
          match init with
          | Some (App (Bool false, [], _))
          | Some (Binder (Compr, _, _, App (Bool false, [], _), _)) ->
              ()
          | _ when lent -> Error.type_error loc "A lent flag is allocated false"
          | _ -> ())
  | _ -> Rewriter.return ()

(** The context of a procedure without a crash condition that uses loans. *)
let loan_context ~decl ~loc =
  let condition = Expr.mk_bool ~loc true in
  {
    condition;
    source_condition = condition;
    condition_loc = loc;
    condition_families = Set.empty (module QualIdent);
    decl;
    default_proof = default_proof decl;
  }

(** Walks the body of a procedure, which starts with the loans it takes. *)
let rewrite_body ctx (body : Stmt.t) : Stmt.t Rewriter.t =
  let open Rewriter.Syntax in
  let decl = ctx.decl in
  let loc = body.stmt_loc in
  let* entry_loans = Rewriter.List.map (repays decl) ~f:(make_loan ~loc) in
  let* body, state = rewrite_stmt ctx { initial with loans = Some entry_loans } body in
  let* exit, state =
    if state.dirty then
      let+ exit, state = point ctx state ~loc exit_msg in
      ([ exit ], state)
    else
      match state.proof with
      | Some proof -> unconsumed_proof proof
      | None -> Rewriter.return ([], state)
  in
  let* () =
    match ctx.default_proof with
    | Some proof when not state.default_used ->
        Error.type_error proof.stmt_loc
          "Every crash point has a proof of its own, so this default proof is unused"
    | _ -> Rewriter.return ()
  in
  let* asserts = exit_loans ctx ~loc decl state in
  let+ decls =
    Rewriter.List.map (List.rev state.guard_vars) ~f:(fun var_decl ->
        let var_def = { Stmt.var_decl; var_init = None; var_is_free = NotFree } in
        let havoc_var = QualIdent.from_ident var_decl.var_name in
        (* A join's loan variables are in scope already. *)
        let* known = Rewriter.resolve_and_find_opt ~read_only:true havoc_var in
        let+ () =
          if Option.is_some known then Rewriter.return ()
          else Rewriter.introduce_symbol (Module.VarDef var_def)
        in
        Stmt.
          {
            stmt_desc = Basic (Havoc { havoc_var; havoc_is_init = true });
            stmt_loc = loc;
          })
  in
  match (decls, exit @ asserts) with
  | [], [] -> body
  | decls, after -> Stmt.mk_block_stmt ~loc (decls @ (body :: after))

(** Inserts the crash points of a procedure with a crash condition or loans. *)
let rewrite_callable (callable : Callable.t) : Callable.t Rewriter.t =
  let open Rewriter.Syntax in
  let decl = callable.call_decl in
  let no_crash_with body msg =
    match (find_crash_with body, find_crash_from body) with
    | _ when Option.is_some (default_proof decl) ->
        Error.type_error (Option.value_exn (default_proof decl)).stmt_loc msg
    | Some proof, _ -> Error.type_error proof.stmt_loc msg
    | None, Some loc -> Error.type_error loc crash_from_msg
    | None, None -> Rewriter.return callable
  in
  let with_body body = { callable with call_def = ProcDef { proc_body = Some body } } in
  match (decl.call_decl_kind, callable.call_def) with
  | Proc, ProcDef { proc_body = Some body } ->
      let* () = check_flag_writes body in
      let* body_loans = uses_loans body in
      let loans = body_loans || not (List.is_empty (lends decl @ repays decl)) in
      begin match crash_specs decl with
      | _ :: _ when Callable.is_physical_atomic decl ->
          let* _ =
            no_crash_with body "A physically atomic procedure has no inner crash points"
          in
          if loans then
            Error.unsupported_error decl.call_decl_loc
              "A physically atomic procedure cannot lend or repay"
          else
            let+ ctx =
              make_context ~scope:"procedure" ~decl ~default_proof:None (crash_specs decl)
                body
            in
            (* One step: its crash points are its entry and exit. *)
            let loc = body.stmt_loc in
            with_body
              (Stmt.mk_block_stmt ~loc
                 [
                   check ctx ~loans:[] ~loc point_msg;
                   body;
                   check ctx ~loans:[] ~loc exit_msg;
                 ])
      | _ :: _ as specs ->
          let* ctx =
            make_context ~scope:"procedure" ~decl ~default_proof:(default_proof decl)
              specs body
          in
          let+ body = rewrite_body ctx body in
          with_body body
      | [] when loans ->
          let+ body = rewrite_body (loan_context ~decl ~loc:decl.call_decl_loc) body in
          with_body body
      | [] ->
          no_crash_with body
            "A crash proof needs a procedure with a crash condition or a loan"
      end
  | _, ProcDef { proc_body = Some body } ->
      let* () = check_flag_writes body in
      no_crash_with body
        "A crash proof needs a procedure with a crash condition or a loan"
  | _ -> Rewriter.return callable
