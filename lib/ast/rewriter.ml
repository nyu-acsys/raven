(** AST Rewriter *)

open Base
open AstDef
open Util

module NewSymbolsTree = struct
  type node = {
    ident : ident;
    symbols : Module.symbol list;
    is_ghost : bool;
    children : t IdentMap.t;
  }

  and t = Node of node

  let new_node ?(is_ghost = false) ident =
    { ident; is_ghost; symbols = []; children = Map.empty (module Ident) }

  let new_symbol_tree root_ident = Node (new_node root_ident)

  let rec pr ppf symbols_tree =
    let open Stdlib.Format in
    match symbols_tree with
    | Node node ->
        fprintf ppf "@[ {ident = %a; is_ghost = %b; symbols = %a children = %a@]" Ident.pr
          node.ident node.is_ghost
          (Util.Print.pr_list_comma Module.pr_symbol)
          node.symbols
          (Util.Print.pr_map ~key:Ident.pr ~value:pr)
          node.children

  let to_string = Print.string_of_format pr

  let find_node qual_ident symbols_tree =
    let idents_list = QualIdent.to_list qual_ident in

    let rec scope_node_rec idents_list symbols_tree =
      match (idents_list, symbols_tree) with
      | [], _ -> Some symbols_tree
      | iden :: idents, Node node -> (
          match Map.find node.children iden with
          | Some symbol_tree -> scope_node_rec idents symbol_tree
          | None -> None)
    in

    scope_node_rec idents_list symbols_tree

  let scope_symbols idents_list symbols_tree =
    match find_node idents_list symbols_tree with
    | Some (Node node) -> Some node.symbols
    | None -> None

  let scope_symbols_exn idents_list symbols_tree =
    match scope_symbols idents_list symbols_tree with
    | Some symbols -> symbols
    | None ->
        Error.internal_error Loc.dummy
          "Rewriter.scope_symbols_exn: Scope symbol not found"

  let scope_is_ghost idents_list symbols_tree =
    match find_node idents_list symbols_tree with
    | Some (Node node) -> Some node.is_ghost
    | None -> None

  let scope_is_ghost_exn idents_list symbols_tree =
    match scope_is_ghost idents_list symbols_tree with
    | Some is_ghost -> is_ghost
    | None ->
        Error.internal_error Loc.dummy
          "Rewriter.scope_is_ghost_exn: Scope symbol not found"

  let create_node ?(is_ghost = false) qual_iden symbols_tree =
    let idents_list = QualIdent.to_list qual_iden in

    let rec create_path_nodes idents_list symbols_tree =
      match (idents_list, symbols_tree) with
      | [], Node node -> symbols_tree
      | iden :: idents, Node node ->
          begin match Map.find node.children iden with
          | Some child ->
              let child = create_path_nodes idents child in

              let children = Map.set node.children ~key:iden ~data:child in
              Node { node with children }
          | None ->
              let fresh_node = new_node ~is_ghost iden in
              let fresh_node = create_path_nodes idents (Node fresh_node) in
              let children = Map.set node.children ~key:iden ~data:fresh_node in
              Node { node with children }
          end
    in

    create_path_nodes idents_list symbols_tree

  let clear_node qual_iden symbols_tree =
    let idents_list = QualIdent.to_list qual_iden in

    let rec clear_node_rec idents_list symbols_tree =
      match (idents_list, symbols_tree) with
      | [], Node node ->
          Node { node with symbols = []; children = Map.empty (module Ident) }
      | [ iden ], Node node ->
          begin match Map.find node.children iden with
          | None -> symbols_tree
          | Some (Node child) ->
              let children = Map.remove node.children iden in
              Node { node with children }
          end
      | iden :: idents, Node node -> (
          match Map.find node.children iden with
          | None -> symbols_tree
          | Some child ->
              let child = clear_node_rec idents child in
              let children = Map.set node.children ~key:iden ~data:child in

              Node { node with children })
    in

    clear_node_rec idents_list symbols_tree

  let scope_is_ghost qual_ident symbols_tree =
    match find_node qual_ident symbols_tree with
    | Some (Node node) -> Some node.is_ghost
    | None -> None

  let scope_add_symbols qual_ident symbols_list symbols_tree =
    let ident_list = QualIdent.to_list qual_ident in

    let rec scope_add_symbols_rec ident_list symbols_list symbols_tree =
      match (ident_list, symbols_tree) with
      | [], Node node -> Node { node with symbols = symbols_list @ node.symbols }
      | ident :: idents, Node node -> (
          match Map.find node.children ident with
          | None ->
              Error.internal_error Loc.dummy "Rewriter.scope_add_symbols: Scope not found"
          | Some child ->
              let child = scope_add_symbols_rec idents symbols_list child in
              let children = Map.set node.children ~key:ident ~data:child in
              Node { node with children })
    in

    let symbols_tree = create_node qual_ident symbols_tree in

    scope_add_symbols_rec ident_list symbols_list symbols_tree
end

(* Key for [state_isc_cache]: (declaration, clause index, conjunct index within that
   clause) identifying one source-level iterated separating conjunction (ISC). See
   [heapsExplicitTrnsl.ml]'s [get_or_generate_inv_function]. *)
module IscCacheKey = struct
  type t = QualIdent.t * int * int [@@deriving compare, hash, sexp]
end

(* Cached compiled ISC: the already-minted inverse function, plus the template
   -- the first occurrence's own [(universal_quants, conds, inv_expr)], flattened into
   plain fields since [lib/ast] can't depend on [heapsExplicitTrnsl.ml]'s (in
   [lib/frontend/elaboration]) named [universal_quants]/[conditions] types -- that later
   occurrences of the same [IscCacheKey.t] get matched against (via [match_up_expr]) to
   recover their own substitution, plus the env formals ([isc_env_var_decls]) the
   function was actually parameterized over. *)
type isc_template = {
  isc_inv_fn_qual_ident : QualIdent.t;
  isc_univ_vars : (ident * var_decl) list;
  isc_conds : expr list;
  isc_inv_expr : expr;
  isc_env_var_decls : var_decl list;
  isc_inj_fn_qual_ident : QualIdent.t option;
      (** The injectivity of the key in the env, which the inverse's axioms assume; none
          for keys injective regardless. *)
}

module IscCacheTbl = Hashtbl.M (IscCacheKey)

(* Every cached ISC by the shape of its inverted expression, so that ISCs inverting the
   same expression under the same guard share one inverse function. *)
module IscShapeTbl = Hashtbl.M (String)

(* [ext_hooks] bundles every function an active language extension contributes to the
   core pipeline (see docs/ext/README.md). It has to be defined mutually with [state]/[t]
   because several of its fields return [_ t]. A value of this type is installed once,
   by [eval] below, and threaded through the rest of the pipeline as ordinary monadic
   state -- there is no global mutable reference standing in for "the active extension". *)
type printers = {
  pr_type : Stdlib.Format.formatter -> type_expr -> unit;
  type_to_string_user : type_expr -> string;
  pr_type_var_decl : Stdlib.Format.formatter -> var_decl -> unit;
  pr_type_var_decl_list : Stdlib.Format.formatter -> var_decl list -> unit;
  pr_expr : Stdlib.Format.formatter -> expr -> unit;
  pr_expr_list : Stdlib.Format.formatter -> expr list -> unit;
  pr_stmt : Stdlib.Format.formatter -> Stmt.t -> unit;
  pr_stmt_basic : Stdlib.Format.formatter -> Stmt.basic_stmt_desc -> unit;
  pr_stmt_spec_list : string -> Stdlib.Format.formatter -> Stmt.spec list -> unit;
  pr_callable : Stdlib.Format.formatter -> Callable.t -> unit;
  pr_module : Stdlib.Format.formatter -> Module.t -> unit;
  pr_module_instrs : Stdlib.Format.formatter -> Module.module_instr list -> unit;
  pr_symbol : Stdlib.Format.formatter -> Module.symbol -> unit;
  symbol_to_string : Module.symbol -> string;
}

type 'a state = {
  state_table : SymbolTbl.t;
  state_update_table : bool;
  state_new_symbols_tree : NewSymbolsTree.t;
  state_ghost_scope : bool list;
  (* Stack mirroring [state_ghost_scope]: true inside a [MachineFree] (not [UserFree])
     scope. See [resolve_and_find_opt]'s fallback, the only consumer. *)
  state_relaxed_lookup : bool list;
  state_user_data : 'a;
  state_ext_hooks : ext_hooks;
  state_printers : printers Lazy.t;  (** Those of [state_ext_hooks]. *)
  state_cli_config : cli_config;
  (* Cache of already-compiled ISCs, keyed by [IscCacheKey.t]. A single [Hashtbl.t]
     instance threaded (not rebuilt) through every state copy for the run -- mutated in
     place via [Hashtbl.add]/[Hashtbl.find] at the handful of call sites in
     [heapsExplicitTrnsl.ml], never exposed outside this module as a global/mutable
     reference. *)
  state_isc_cache : isc_template IscCacheTbl.t;
  state_isc_shapes : isc_template list IscShapeTbl.t;
  (* The run's errors recorded at recovery points (see [recover]), warnings and editor
     annotations. *)
  state_diagnostics : Diagnostics.t;
  (* Whether the names that are resolved are recorded for the editor: while type-checking
     a module, unless speculatively. *)
  state_record_references : bool;
}

(* CLI flags the pipeline needs deep inside rewrite/check passes (e.g. [--strict]).
   Read-only for the whole run, so -- like [ext_hooks] -- it's just re-supplied to each
   [eval] call rather than threaded back out. *)
and cli_config = { cli_strict : bool }
and ('a, 'b) t_ext = 'b state -> 'b state * 'a
and 'a t = ('a, unit) t_ext

and type_check_type_expr_functs = { check_type_expr : type_expr -> type_expr t }
(** Callback bundle the type checker hands to [ext_hooks.type_check_type_expr] so an
    extension can recursively process sub-type-expressions using the core type-checker. *)

and type_check_expr_functs = {
  set_checked_type : expr -> type_expr -> type_expr -> type_expr -> expr t;
  check_expr : expr -> type_expr -> expr t;
  type_mismatch_error : 'a. location -> type_expr -> type_expr -> 'a;
  expand_type_expr : type_expr -> (type_expr, unit) t_ext;
}
(** Callback bundle the type checker hands to [ext_hooks.type_check_expr]. *)

and disambiguate_expr_functs = {
  disambiguate_expr : expr -> DisambiguationTbl.t -> expr t;
}
(** Callback bundle the type checker hands to [ext_hooks.disambiguate_expr_ext], so an
    extension can recurse into its own sub-expressions -- under whichever
    [DisambiguationTbl.t] it chooses, which is the whole point of the hook. *)

and type_check_stmt_functs = {
  get_assign_lhs :
    is_init:bool ->
    ?is_ghost_cmd:bool ->
    qual_ident ->
    unit state ->
    unit state * (qual_ident * var_decl);
  expand_type_expr : type_expr -> (type_expr, unit) t_ext;
  disambiguate_and_check_expr : expr -> type_expr -> DisambiguationTbl.t -> expr t;
  type_mismatch_error : 'a. location -> type_expr -> type_expr -> 'a;
  disam_tbl_add_var_decl :
    var_decl -> DisambiguationTbl.t -> var_decl * DisambiguationTbl.t;
  check_symbol : Module.symbol -> Module.symbol t;
      (** Recursively type-checks a nested statement (e.g. a proof block carried by a
          top-level [Stmt.StmtExt] node) in its own fresh scope, the same way
          [StmtTyping.check] type-checks an ordinary callable body statement. Needed
          because [type_check_stmt_ext] -- unlike the generic tree-walking hooks -- has no
          other way to recurse: [Stmt.stmt_ext] is an opaque, extension-owned value, so
          only the type checker itself can drive type-checking of whatever [Stmt.t] an
          extension embeds in it. *)
  check_stmt :
    Callable.call_decl ->
    Stmt.t ->
    DisambiguationTbl.t ->
    (Stmt.t * DisambiguationTbl.t) t;
}
(** Callback bundle the type checker hands to
    [ext_hooks.type_check_basic_stmt]/[type_check_stmt_ext]. *)

and ext_hooks = {
  type_ext_to_name : Type.type_ext -> string;
  pr_type_ext : Type.pr_type_ext;
  expr_ext_to_string : Expr.expr_ext -> string;
  pr_expr_ext : Expr.pr_expr_ext;
  expr_ext_is_literal : Expr.expr_ext -> bool;
  expr_ext_literal_accepts_type : Expr.expr_ext -> Type.t -> bool t;
  pr_basic_stmt_ext :
    Stmt.ext_printers -> Stdlib.Format.formatter -> Stmt.stmt_ext -> expr list -> unit;
  pr_contract_ext :
    Stmt.ext_printers -> Stdlib.Format.formatter -> Stmt.contract_ext -> unit;
  field_ext_to_string : Module.field_ext -> string;
  call_modifier_to_string : Callable.call_modifier -> string;
  call_modifier_is_recognized : Callable.call_modifier -> bool;
  type_check_call_modifier :
    Callable.call_decl -> Callable.call_modifier -> Callable.call_modifier t;
      (** Checks a modifier of a callable; the base of the chain accepts [atomic] and
          rejects every other. *)
  field_ext_is_recognized : Module.field_ext -> bool;
  type_check_field_ext : Module.field_def -> Module.field_ext -> Module.field_ext t;
      (** Checks a modifier of a field; the base of the chain rejects every one. *)
  basic_stmt_ext_symbols : Stmt.stmt_ext -> QualIdentSet.t;
  basic_stmt_ext_local_vars_modified : Stmt.stmt_ext -> expr list -> ident list;
  basic_stmt_ext_fields_accessed : Stmt.stmt_ext -> expr list -> qual_ident list;
      (** The [stmt_desc]-level sibling of the [pr_basic_stmt_ext]/[basic_stmt_ext_*]
          family above, for [Stmt.StmtExt] (a self-contained [stmt_ext] value, like
          [contract_ext], used by extension statements that need a nested [Stmt.t] of
          their own -- see [Stmt.basic_stmt_desc.BasicStmtExt]'s doc comment for why the
          two extension points are split). *)
  pr_stmt_ext : Stmt.ext_printers -> Stdlib.Format.formatter -> Stmt.stmt_ext -> unit;
  stmt_ext_symbols : Stmt.stmt_ext -> QualIdentSet.t;
  stmt_ext_local_vars_modified : Stmt.stmt_ext -> ident list;
  stmt_ext_fields_accessed : Stmt.stmt_ext -> qual_ident list;
      (** What one extension statement costs the atomicity analysis -- see
          [Stmt.stmt_atomicity]. Covers both extension points, since the analysis meets a
          [BasicStmtExt] and a [StmtExt] alike as an opaque tag. *)
  stmt_ext_atomicity : Stmt.stmt_ext -> Stmt.stmt_atomicity;
      (** Best-effort "did you mean" lookup: given a [*_ext] tag the *active* extension
          chain didn't recognize, checks whether some *other* known [--extension] choice
          would have, and if so returns that flag's name. [None] means no known extension
          anywhere recognizes the construct -- a genuine internal error, not a wrong-flag
          situation. Independent of which chain is currently active (computed once, up
          front, from every entry in [lib/ext/ext.ml]'s [ext_map]); used only to turn the
          [DefaultExt] "no active extension recognizes this ..." fallback into an
          actionable message. *)
  suggest_extension_for_type_ext : Type.type_ext -> string option;
  suggest_extension_for_expr_ext : Expr.expr_ext -> string option;
  suggest_extension_for_stmt_ext : Stmt.stmt_ext -> string option;
  suggest_extension_for_contract_ext : Stmt.contract_ext -> string option;
  suggest_extension_for_field_ext : Module.field_ext -> string option;
  suggest_extension_for_call_modifier : Callable.call_modifier -> string option;
  stmt_ext_contents : Stmt.stmt_ext -> Stmt.spec list * Stmt.t list;
      (** The specifications and statements an extension statement contains. *)
  expr_ext_rewrite_types :
    f:(type_expr -> type_expr t) -> Expr.expr_ext -> Expr.expr_ext t;
  basic_stmt_ext_rewrite_types :
    f:(type_expr -> type_expr t) -> Stmt.stmt_ext -> Stmt.stmt_ext t;
      (** Generic substitution for the top-level [Stmt.StmtExt] extension point, applying
          [f] to every expression and [c] to every nested [Stmt.t] a [stmt_ext] value
          carries -- used uniformly by
          [Rewriter.Stmt.rewrite_expressions]/[rewrite_types]/ [rewrite_qual_idents] (via
          [f]) and by [Rewriter.Stmt.descend] (via [c] alone, [f] the identity), so an
          extension recurses into its own embedded statements the same way [Cond]/[Loop]
          do, without core code needing to know [stmt_ext]'s shape. *)
  stmt_ext_rewrite :
    f:(expr -> expr t) -> c:(Stmt.t -> Stmt.t t) -> Stmt.stmt_ext -> Stmt.stmt_ext t;
      (** Applies [f] to every expression a [contract_ext] value carries (e.g. each
          measure's [spec_form] for [decreases]), for the same reason
          [basic_stmt_ext_rewrite_types] exists: generic substitution during things like
          module instantiation, where core code needs to rewrite every expression in a
          callable's contract uniformly without knowing what a given [contract_ext] means.
      *)
  contract_ext_rewrite_exprs :
    f:(expr -> expr t) -> Stmt.contract_ext -> Stmt.contract_ext t;
      (** Called for every [Expr.ExprExt] node met by [StmtTyping]'s disambiguation pass,
          which alpha-renames a callable body's local variables to fresh names and rejects
          unbound ones -- and which runs *before* any type-checking, so [type_check_expr]
          is far too late to influence it. An extension construct that binds variables of
          its own (e.g. a `match` arm's pattern variables) must implement this to push a
          [DisambiguationTbl] scope and recurse into the sub-expressions those variables
          scope over; returning the renamed binders in its own tag, so the names it later
          sees in [type_check_expr] are the same ones the body now refers to. The
          overwhelmingly common case is an extension construct that binds nothing, for
          which [DefaultExt]'s structural default -- recurse into every sub-expression
          under the unchanged table -- is already right; unlike the other [DefaultExt]
          cases, that default is a real implementation, not an "unrecognized construct"
          error. *)
  disambiguate_expr_ext :
    Expr.expr_ext ->
    expr list ->
    Expr.expr_attr ->
    DisambiguationTbl.t ->
    disambiguate_expr_functs ->
    (Expr.expr_ext * expr list) t;
      (** Offered an indexing expression whose container has a type other than a map.
          Constructors include native lookups/updates and calls to [_[_]]/[_[_:=_]]. The
          operands the core needed to reject the node are already type-checked; the others
          are as parsed. An extension that takes responsibility for the node returns a
          constructor of its own together with its operands, which are then type-checked
          by its [type_check_expr], so that any further error comes from the extension.
          [None] leaves the node to ordinary overload resolution or the native core rule.
      *)
  claim_expr :
    Expr.constr -> expr list -> Expr.expr_attr -> (Expr.expr_ext * expr list) option t;
      (** Offered an expression that the core finds where it expects a field location
          [x.f] -- the location argument of [own] or of a procedure's location parameter
          -- but that is not of that form, currently a map lookup whose map operand is not
          of map type. The operands the core needed to reject the expression are already
          type-checked. An extension that takes responsibility returns the reference and
          the field of the location the expression denotes, and the core continues as for
          that location. [None] leaves the expression to the core. *)
  claim_location : expr -> (expr * qual_ident) option t;
      (** The statement-level counterpart of [claim_expr], offered an assignment whose
          right-hand side is a map lookup or update whose map operand is not of map type.
          This includes an indexed assignment [x[i] := v], which the parser turns into
          [x := x[i := v]]. Unlike for [claim_expr], the operands are as parsed, not yet
          disambiguated; the extension can type them with [disambiguate_and_check_expr] to
          decide. A claimed statement is type-checked by the extension's
          [type_check_basic_stmt]. *)
  claim_basic_stmt :
    Stmt.basic_stmt_desc ->
    location ->
    DisambiguationTbl.t ->
    type_check_stmt_functs ->
    (Stmt.stmt_ext * expr list) option t;
  type_check_type_expr :
    Type.type_ext ->
    type_expr list ->
    Type.type_attr ->
    type_check_type_expr_functs ->
    type_expr t;
  type_check_expr :
    Expr.expr_ext ->
    expr list ->
    Expr.expr_attr ->
    type_expr ->
    type_check_expr_functs ->
    expr t;
  type_check_basic_stmt :
    Callable.call_decl ->
    Stmt.stmt_ext ->
    expr list ->
    location ->
    DisambiguationTbl.t ->
    type_check_stmt_functs ->
    (Stmt.basic_stmt_desc * DisambiguationTbl.t) t;
      (** The [stmt_desc]-level sibling of [type_check_basic_stmt], for [Stmt.StmtExt].
          Returns a whole [Stmt.stmt_desc] (typically another [StmtExt], left for
          [rewrite_stmt_ext] to lower once type-checking -- e.g. a purity check on the
          asserted fact -- has run) rather than a [basic_stmt_desc], since it isn't
          constrained to stay "basic". *)
  type_check_stmt_ext :
    Callable.call_decl ->
    Stmt.stmt_ext ->
    location ->
    DisambiguationTbl.t ->
    type_check_stmt_functs ->
    (Stmt.stmt_desc * DisambiguationTbl.t) t;
  type_check_contract_ext :
    Callable.call_decl ->
    Stmt.contract_ext ->
    location ->
    DisambiguationTbl.t ->
    type_check_stmt_functs ->
    Stmt.contract_ext t;
      (** Called once per module for every group of mutually-recursive callables (a
          strongly-connected component of the call graph with more than one member), given
          every member's [call_decl] -- see
          [ExtApi.Ext.check_contract_ext_group_compatible] for why this can't just be
          folded into [type_check_contract_ext]. Default (no active contract extension) is
          to do nothing. *)
  check_contract_ext_group_compatible : Callable.call_decl list -> unit t;
  rewrite_type_ext : Type.type_ext -> type_expr list -> location -> type_expr t;
  normalize_contract_expr_ext :
    Expr.expr_ext -> expr list -> Expr.expr_attr -> expr option t;
  rewrite_expr_ext : Expr.expr_ext -> expr list -> Expr.expr_attr -> expr t;
  rewrite_basic_stmt_ext : Stmt.stmt_ext -> expr list -> location -> Stmt.t t;
      (** The [stmt_desc]-level sibling of [rewrite_basic_stmt_ext], for [Stmt.StmtExt].
      *)
  rewrite_stmt_ext : Stmt.stmt_ext -> location -> Stmt.t t;
      (** [caller_call_decl -> callee_call_decl -> in_same_scc -> call_args -> loc -> ...]
          -- see [ExtApi.Ext.rewrite_contract_ext_call]'s doc comment for the full
          contract; [in_same_scc] says whether caller and callee lie in the same
          strongly-connected component of the module's call graph (self-recursion
          included, as the size-1-with-self-loop case), computed once per module by
          [lib/frontend/elaboration/elaboration.ml]. *)
  rewrite_contract_ext_call :
    Callable.call_decl ->
    Callable.call_decl ->
    bool ->
    expr list ->
    location ->
    Stmt.t list t;
      (** Called once for every [Proc]/[Lemma] callable, before any of its statements are
          visited elsewhere. Returns statements to prepend at the very top of the
          callable's body. General-purpose, not tied to [contract_ext]: any extension can
          use it for whatever per-callable body setup it needs (e.g. introducing and
          initializing ghost locals sized to that specific callable, as [DecreasesExt]
          does for its `decreases` measure snapshot). Default (no extension using this
          hook) is to prepend nothing. *)
  rewrite_callable_entry : Callable.call_decl -> Stmt.t list t;
      (** Rewrites the typed module after loops and SCC checks, before call
          instrumentation. *)
  rewrite_module : same_scc:(qual_ident -> qual_ident -> bool) -> Module.t -> Module.t t;
      (** Called by [rewrite_loops] as it transfers a loop's [loop_contract_ext] entries
          onto the synthesized tail-recursive procedure's [call_decl_contract_ext].
          [subst] is the same substitution [rewrite_loops] applies to [loop_contract]
          (loop-local variables -> the synthesized procedure's fresh formals); an
          extension applies it to whatever expressions its value carries, and may also
          swap in loop-specific wording (e.g. via a payload that reuses [Stmt.spec]'s
          [spec_error], the same mechanism [rewrite_stmt_error_msg]'s [Loop] case already
          uses for invariants) -- capturing the original location before calling [subst],
          not after, since substituting a bare-identifier expression replaces the whole
          node. Pure: default (no active contract extension, or a tag the extension
          doesn't recognize) is the identity. *)
  rewrite_contract_ext_loop_transfer :
    subst:(expr -> expr) -> Stmt.contract_ext -> Stmt.contract_ext;
  rewrite_structured_module : Module.t -> Module.t t;
      (** Rewrites a typed module before loops become procedures. Default: the identity.
      *)
}
(** The complete set of extension callbacks: printing/query hooks for the [*_ext] leaves
    of the AST (see AstDef's [make_printers]/[make_symbols]/etc.), the type-rewriting
    hooks used deep inside generic traversal, and the type-checking / rewriting entry
    points an extension implements (see [ExtApi.Ext] in lib/ext/api/extApi.ml, which every
    concrete extension satisfies). Built once from the CLI-selected extension by
    [lib/ext/ext.ml] and installed by [eval]. *)

let default_cli_config : cli_config = { cli_strict = false }

(** What every [Rewriter.t] computation sees before any extension has been installed.
    [eval] below always installs the real hooks for the CLI-selected extension; this
    default only matters for entry points (e.g. the backend, which only ever runs on
    already-rewritten, extension-free ASTs) that never exercise it. *)
let default_ext_hooks : ext_hooks =
  {
    type_ext_to_name = Type.default_type_ext_to_name;
    pr_type_ext = Type.default_pr_type_ext;
    expr_ext_to_string = Expr.default_expr_ext_to_string;
    pr_expr_ext = Expr.default_pr_expr_ext;
    expr_ext_is_literal = (fun _ -> false);
    expr_ext_literal_accepts_type = (fun _ _ state -> (state, true));
    pr_basic_stmt_ext = Stmt.default_pr_basic_stmt_ext;
    pr_contract_ext = Stmt.default_pr_contract_ext;
    field_ext_to_string = Module.default_field_ext_to_string;
    call_modifier_to_string = Callable.default_call_modifier_to_string;
    call_modifier_is_recognized = (fun _ -> false);
    type_check_call_modifier = (fun _ modifier -> State.return modifier);
    field_ext_is_recognized = (fun _ -> false);
    type_check_field_ext = (fun _ ext -> State.return ext);
    basic_stmt_ext_symbols = Stmt.default_basic_stmt_ext_symbols;
    basic_stmt_ext_local_vars_modified = Stmt.default_basic_stmt_ext_local_vars_modified;
    basic_stmt_ext_fields_accessed = Stmt.default_basic_stmt_ext_fields_accessed;
    pr_stmt_ext = Stmt.default_pr_stmt_ext;
    stmt_ext_symbols = Stmt.default_stmt_ext_symbols;
    stmt_ext_local_vars_modified = Stmt.default_stmt_ext_local_vars_modified;
    stmt_ext_fields_accessed = Stmt.default_stmt_ext_fields_accessed;
    stmt_ext_atomicity = Stmt.default_stmt_ext_atomicity;
    suggest_extension_for_type_ext = (fun _ -> None);
    suggest_extension_for_expr_ext = (fun _ -> None);
    suggest_extension_for_stmt_ext = (fun _ -> None);
    suggest_extension_for_contract_ext = (fun _ -> None);
    suggest_extension_for_field_ext = (fun _ -> None);
    suggest_extension_for_call_modifier = (fun _ -> None);
    stmt_ext_contents = (fun _ -> ([], []));
    expr_ext_rewrite_types =
      (fun ~f:_ _ ->
        Error.internal_error Loc.dummy
          "Rewriter.default_ext_hooks.expr_ext_rewrite_types: no extension configured");
    basic_stmt_ext_rewrite_types =
      (fun ~f:_ _ ->
        Error.internal_error Loc.dummy
          "Rewriter.default_ext_hooks.basic_stmt_ext_rewrite_types: no extension \
           configured");
    stmt_ext_rewrite =
      (fun ~f:_ ~c:_ _ ->
        Error.internal_error Loc.dummy
          "Rewriter.default_ext_hooks.stmt_ext_rewrite: no extension configured");
    (* Contract clauses stay on declarations after elaboration, which consumed them: the
       backend's reifications leave them as they are. *)
    contract_ext_rewrite_exprs = (fun ~f:_ contract_ext s -> (s, contract_ext));
    disambiguate_expr_ext =
      (fun _ _ _ _ _ ->
        Error.internal_error Loc.dummy
          "Rewriter.default_ext_hooks.disambiguate_expr_ext: no extension configured");
    claim_expr = (fun _ _ _ s -> (s, None));
    claim_location = (fun _ s -> (s, None));
    claim_basic_stmt = (fun _ _ _ _ s -> (s, None));
    type_check_type_expr =
      (fun _ _ _ _ ->
        Error.internal_error Loc.dummy
          "Rewriter.default_ext_hooks.type_check_type_expr: no extension configured");
    type_check_expr =
      (fun _ _ _ _ _ ->
        Error.internal_error Loc.dummy
          "Rewriter.default_ext_hooks.type_check_expr: no extension configured");
    type_check_basic_stmt =
      (fun _ _ _ _ _ _ ->
        Error.internal_error Loc.dummy
          "Rewriter.default_ext_hooks.type_check_basic_stmt: no extension configured");
    type_check_stmt_ext =
      (fun _ _ _ _ _ ->
        Error.internal_error Loc.dummy
          "Rewriter.default_ext_hooks.type_check_stmt_ext: no extension configured");
    type_check_contract_ext =
      (fun _ _ _ _ _ ->
        Error.internal_error Loc.dummy
          "Rewriter.default_ext_hooks.type_check_contract_ext: no extension configured");
    check_contract_ext_group_compatible =
      (fun _ ->
        Error.internal_error Loc.dummy
          "Rewriter.default_ext_hooks.check_contract_ext_group_compatible: no extension \
           configured");
    rewrite_type_ext =
      (fun _ _ _ ->
        Error.internal_error Loc.dummy
          "Rewriter.default_ext_hooks.rewrite_type_ext: no extension configured");
    normalize_contract_expr_ext = (fun _ _ _ -> State.return None);
    rewrite_expr_ext =
      (fun _ _ _ ->
        Error.internal_error Loc.dummy
          "Rewriter.default_ext_hooks.rewrite_expr_ext: no extension configured");
    rewrite_basic_stmt_ext =
      (fun _ _ _ ->
        Error.internal_error Loc.dummy
          "Rewriter.default_ext_hooks.rewrite_basic_stmt_ext: no extension configured");
    rewrite_stmt_ext =
      (fun _ _ ->
        Error.internal_error Loc.dummy
          "Rewriter.default_ext_hooks.rewrite_stmt_ext: no extension configured");
    rewrite_contract_ext_call =
      (fun _ _ _ _ _ ->
        Error.internal_error Loc.dummy
          "Rewriter.default_ext_hooks.rewrite_contract_ext_call: no extension configured");
    rewrite_callable_entry =
      (fun _ ->
        Error.internal_error Loc.dummy
          "Rewriter.default_ext_hooks.rewrite_callable_entry: no extension configured");
    rewrite_module = (fun ~same_scc:_ m -> State.return m);
    rewrite_contract_ext_loop_transfer = (fun ~subst:_ tag -> tag);
    rewrite_structured_module = (fun m -> State.return m);
  }

(* Using pointers to access certain functions from Typing in certain context while circumventing dependency cycles. *)

(** This is meant to point to: Typing.check_symbol It is initialized at the end of the
    [Typing] library's main module. *)
let check_symbol_ref : 'a. (Module.symbol -> Module.symbol t) ref =
  ref (fun _ ->
      Error.unsupported_error Loc.dummy "Rewriter.check_symbol_ref uninitialized")

(** This is meant to point to: TypeExpr.expand_type_expr It is initialized at the end of
    the [Typing] library's main module. *)
let expand_type_expr_ref : (type_expr -> (type_expr, unit) t_ext) ref =
  ref (fun _ ->
      Error.internal_error Loc.dummy "Rewriter.expand_type_expr_ref uninitialized")

(** [expand_type_expr] as a function of the current state, for code outside the monad. *)
let current_type_expander (s : 'a state) : 'a state * (type_expr -> type_expr) =
  (s, fun typ -> snd (!expand_type_expr_ref typ { s with state_user_data = () }))

(** This is meant to point to: StmtTyping.check It is initialized at the end of the
    [Typing] library's main module. Exists so [type_check_stmt_functs] (built while
    [StmtTyping.check_basic] -- itself not mutually recursive with [StmtTyping.check] --
    is still being defined) can hand an extension a way to recursively type-check a nested
    [Stmt.t] (e.g. [AssertWithExt]'s proof block) without a direct forward reference. *)
let check_stmt_ref :
    (Callable.call_decl ->
    Stmt.t ->
    DisambiguationTbl.t ->
    (Stmt.t * DisambiguationTbl.t) t)
    ref =
  ref (fun _ _ _ ->
      Error.internal_error Loc.dummy "Rewriter.check_stmt_ref uninitialized")

include State

(** The extension-aware sibling of AstDef's default printers ([Type.pr], [Stmt.pr], etc.):
    built from the given extension hooks. Use this (rather than the bare
    [Type.pr]/[Stmt.pr]/...) in debug logging or error messages that might run over an AST
    that can still contain [*_ext] nodes, i.e. before [Elaboration.elaborate_module] has
    rewritten them away. Most callers want [current_printers] below, which reads the hooks
    out of the active [Rewriter.t] state; this pure version exists for the handful of call
    sites (e.g. [lib/driver/driver.ml]) that only have an [ext_hooks] value, not a running
    computation, in scope. *)
let printers_of_ext_hooks ?(names = SourceNames.default) (h : ext_hooks) : printers =
  let _, pr_type, pr_type_var_decl, pr_type_var_decl_list, _, _, _, _, _, _ =
    Type.make_printers_with_names ~names ~pr_type_ext:h.pr_type_ext
      ~type_ext_to_name:h.type_ext_to_name
  in
  let _, _, _, pr_expr, pr_expr_list, _, _, _, _, _, _, _ =
    Expr.make_printers_with_names ~names ~pr_type_ext:h.pr_type_ext
      ~type_ext_to_name:h.type_ext_to_name ~expr_ext_to_string:h.expr_ext_to_string
      ~pr_expr_ext:h.pr_expr_ext
  in
  let _, pr_stmt_spec_list, pr_stmt_basic, pr_stmt, _, _, _ =
    Stmt.make_printers_with_names ~names ~pr_type_ext:h.pr_type_ext
      ~type_ext_to_name:h.type_ext_to_name ~expr_ext_to_string:h.expr_ext_to_string
      ~pr_expr_ext:h.pr_expr_ext ~pr_basic_stmt_ext:h.pr_basic_stmt_ext
      ~pr_stmt_ext:h.pr_stmt_ext ~pr_contract_ext:h.pr_contract_ext
  in
  let _, _, pr_callable =
    Callable.make_printers_with_names ~names ~pr_type_ext:h.pr_type_ext
      ~type_ext_to_name:h.type_ext_to_name ~expr_ext_to_string:h.expr_ext_to_string
      ~pr_expr_ext:h.pr_expr_ext ~pr_basic_stmt_ext:h.pr_basic_stmt_ext
      ~pr_stmt_ext:h.pr_stmt_ext ~pr_contract_ext:h.pr_contract_ext
      ~call_modifier_to_string:h.call_modifier_to_string
  in
  let pr_module, _, pr_module_instrs, _ =
    Module.make_printers_with_names ~names ~pr_type_ext:h.pr_type_ext
      ~type_ext_to_name:h.type_ext_to_name ~expr_ext_to_string:h.expr_ext_to_string
      ~pr_expr_ext:h.pr_expr_ext ~pr_basic_stmt_ext:h.pr_basic_stmt_ext
      ~pr_stmt_ext:h.pr_stmt_ext ~pr_contract_ext:h.pr_contract_ext
      ~field_ext_to_string:h.field_ext_to_string
      ~call_modifier_to_string:h.call_modifier_to_string
  in
  let pr_symbol, symbol_to_string =
    Symbol.make_printers_with_names ~names ~pr_type_ext:h.pr_type_ext
      ~type_ext_to_name:h.type_ext_to_name ~expr_ext_to_string:h.expr_ext_to_string
      ~pr_expr_ext:h.pr_expr_ext ~pr_basic_stmt_ext:h.pr_basic_stmt_ext
      ~pr_stmt_ext:h.pr_stmt_ext ~pr_contract_ext:h.pr_contract_ext
      ~field_ext_to_string:h.field_ext_to_string
      ~call_modifier_to_string:h.call_modifier_to_string
  in
  {
    pr_type;
    type_to_string_user =
      Type.make_to_string_user ~pr_type_ext:h.pr_type_ext
        ~type_ext_to_name:h.type_ext_to_name;
    pr_type_var_decl;
    pr_type_var_decl_list;
    pr_expr;
    pr_expr_list;
    pr_stmt;
    pr_stmt_basic;
    pr_stmt_spec_list;
    pr_callable;
    pr_module;
    pr_module_instrs;
    pr_symbol;
    symbol_to_string;
  }

(** Runs [m] on [tbl]. It records in [diagnostics], the run's, and fails at the end if [m]
    recorded errors, with all of them. *)
let eval ?(update = true) ?(ext_hooks = default_ext_hooks)
    ?(cli_config = default_cli_config) ?(diagnostics = Diagnostics.create ()) m tbl =
  let sin =
    {
      state_table = tbl;
      state_update_table = update;
      state_new_symbols_tree =
        NewSymbolsTree.new_symbol_tree (QualIdent.to_ident tbl.tbl_root.scope_id);
      state_ghost_scope = [];
      state_relaxed_lookup = [];
      state_user_data = ();
      state_ext_hooks = ext_hooks;
      state_printers = lazy (printers_of_ext_hooks ext_hooks);
      state_cli_config = cli_config;
      state_isc_cache = Hashtbl.create (module IscCacheKey);
      state_isc_shapes = Hashtbl.create (module String);
      state_diagnostics = diagnostics;
      state_record_references = false;
    }
  in
  (* Fails with every error recorded at a recovery point, together with the one [m]
     failed with, if any. *)
  let fail_with_recorded diag =
    Diagnostics.record_error diagnostics diag;
    match Diagnostics.report_errors diagnostics with
    | [] -> Error.internal_error Loc.dummy "A failure was not reported"
    | errors -> Error.fail_with errors
  in
  let recorded = Diagnostics.error_count diagnostics in
  let sout, res = try m sin with Error.Msg diag -> fail_with_recorded diag in
  if Diagnostics.error_count diagnostics > recorded || diagnostics.aborted then
    fail_with_recorded [];
  (sout.state_table, res)

let current_diagnostics s = (s, s.state_diagnostics)

(** Runs [m] recording the names that are resolved, or not, as [enabled] says. *)
let recording_references enabled (m : ('b, 'a) t_ext) : ('b, 'a) t_ext =
 fun s ->
  let s', a = m { s with state_record_references = enabled } in
  ({ s' with state_record_references = s.state_record_references }, a)

(** Whether [qual_ident] names something the verifier generated: a name whose parts are
    shown by what they stand for, such as [F[Int]], still has [$] in them. *)
let is_generated qual_ident =
  Base.List.exists (QualIdent.shown_path qual_ident) ~f:(fun (id : Ident.t) ->
      String.contains id.ident_name '$')

(** Records for the editor that [name], as written, resolves to [symbol] as [target], and
    the modules on the path of [name]. A name the verifier generated is not recorded. *)
let record_reference s ~name ~target symbol =
  let generated = is_generated in
  let source_module name =
    let table = s.state_table in
    let first = QualIdent.first_ident name in
    let rec lookup = function
      | [] -> None
      | scope :: rest ->
          if not (Base.Hashtbl.mem (SymbolTbl.get_scope_entries scope) first) then
            lookup rest
          else
            let prefix = SymbolTbl.fully_qualify first scope table in
            let target =
              QualIdent.from_list
                (QualIdent.to_list prefix @ Base.List.tl_exn (QualIdent.to_list name))
            in
            let declared = Base.Map.find table.tbl_symbols target in
            let declared =
              Base.Option.first_some declared
                (if not (QualIdent.is_qualified target) then None
                 else
                   Base.Option.bind
                     (SymbolTbl.resolve_and_find ~read_only:true (QualIdent.pop target)
                        table)
                     ~f:(function
                       | _, _, AstDef.Module.ModDef parent, _ ->
                           Base.List.find_map parent.mod_def ~f:(function
                             | AstDef.Module.SymbolDef symbol
                               when Ident.equal
                                      (AstDef.Symbol.to_name symbol)
                                      (QualIdent.unqualify target) ->
                                 Some symbol
                             | _ -> None)
                       | _ -> None))
            in
            Base.Option.bind declared ~f:(function
              | (AstDef.Module.ModInst _ | ModDef _) as symbol -> Some (target, symbol)
              | _ -> None)
    in
    lookup (table.tbl_curr :: table.tbl_path)
  in
  (* A symbol the verifier generated, or one without a declaration, is not shown. *)
  let record ~name ~target symbol =
    (* An instance of a functor resolves to the functor; its own declaration says more. *)
    let symbol =
      match Base.Map.find s.state_table.tbl_symbols target with
      | Some (AstDef.Module.ModInst _ as instance) -> instance
      | _ -> symbol
    in
    let declared = AstDef.Symbol.to_loc symbol in
    if
      (not (String.contains (Ident.to_string (AstDef.Symbol.to_name symbol)) '$'))
      && not (String.equal (Loc.file_name declared) "")
    then
      Diagnostics.record_reference s.state_diagnostics
        (SymbolReference.reference ~name ~target symbol)
  in
  if
    s.state_record_references
    && Diagnostics.collects_references s.state_diagnostics (QualIdent.to_loc name)
    && not (generated name)
  then begin
    (* A member of a module the verifier generated, such as an instance of a functor
       that a call instantiates implicitly, is shown by the name as written. *)
    record ~name ~target:(if generated target then name else target) symbol;
    (* The modules on the path of [name], each at its own location. *)
    Base.List.iteri (QualIdent.path name) ~f:(fun i _ ->
        let prefix = QualIdent.from_list (Base.List.take (QualIdent.path name) (i + 1)) in
        match SymbolTbl.resolve_and_find ~read_only:true prefix s.state_table with
        | Some (_, module_target, module_symbol, _) ->
            if not (generated module_target) then
              record ~name:prefix ~target:module_target module_symbol
            else
              Base.Option.iter (source_module prefix) ~f:(fun (target, symbol) ->
                  record ~name:prefix ~target symbol)
        | _ -> ())
  end

(** Records the declaration of the local variable [var_decl] as a reference to itself, so
    that it shows its type when hovered over, as a use does. *)
let record_var_declaration s (var_decl : var_decl) =
  let target = QualIdent.from_ident var_decl.var_name in
  (* The declaration's location spans its type too. *)
  let loc = Ident.to_loc var_decl.var_name in
  let name_end =
    {
      loc.loc_start with
      pos_cnum = Loc.start_index loc + String.length (Ident.name var_decl.var_name);
    }
  in
  let name =
    QualIdent.from_ident (Ident.set_loc { loc with loc_end = name_end } var_decl.var_name)
  in
  record_reference s ~name ~target
    (AstDef.Module.VarDef { var_decl; var_init = None; var_is_free = NotFree })

(** Reports the warning [msg] at [loc]. *)
let warning loc msg s =
  Diagnostics.warning s.state_diagnostics loc msg;
  (s, ())

(* The error handling combinators. Besides the top-level handler in bin/raven.ml and
   [eval] above, they are the only places that catch [Error.Msg]. *)

(** Runs [m], applying [f] to every error it raises. *)
let map_errors ~(f : Error.t -> Error.t) (m : ('a, 'b) t_ext) : ('a, 'b) t_ext =
 fun s -> try m s with Error.Msg errs -> Error.fail_with (Base.List.map errs ~f)

let is_internal_error (kind, _, _) = Poly.(kind = Error.Internal)

(** A recovery point: runs [m], and if it fails with a user error, records the error and
    continues from the state before [m] with [fallback]. The name [poison], declared in
    the current scope, is marked as failed, which silences the errors of later uses of it.
    Internal errors, and the failures once the limit on errors is exceeded, propagate. *)
let recover ?(poison : Ident.t option) ~(fallback : 'a) (m : ('a, 'b) t_ext) :
    ('a, 'b) t_ext =
 fun s ->
  let selection = Ident.selection_depth () in
  let checkpoint = SymbolTbl.open_recovery_point s.state_table in
  match m s with
  | result ->
      SymbolTbl.close_recovery_point s.state_table checkpoint;
      result
  | exception Error.Msg diag
    when (not (Base.List.exists diag ~f:is_internal_error))
         && not s.state_diagnostics.aborted ->
      (* The callables [m] entered and did not exit. *)
      Ident.restore_selection selection;
      SymbolTbl.close_recovery_point ~rollback:true s.state_table checkpoint;
      Diagnostics.record_error s.state_diagnostics diag;
      if s.state_diagnostics.aborted then Error.fail_with [];
      (* The scopes are mutable, so lookups cached during [m] may be stale. *)
      SymbolTbl.invalidate_caches s.state_table;
      let state_table =
        Base.Option.fold poison ~init:s.state_table ~f:(fun tbl ident ->
            SymbolTbl.poison (QualIdent.append tbl.tbl_curr.scope_id ident) tbl)
      in
      ({ s with state_table }, fallback)
  | exception exn ->
      SymbolTbl.close_recovery_point s.state_table checkpoint;
      raise exn

let eval_with_user_state ~init (f : 'a state -> 'a state * 'b) : ('b, 'c) t_ext =
 fun st ->
  let previous = st.state_user_data in
  let st, v = f { st with state_user_data = init } in

  let st = { st with state_user_data = previous } in
  (st, v)

let init s _ = (s, ())
let get_table s = (s, s.state_table)
let current_ext_hooks s = (s, s.state_ext_hooks)

(** Runs [k], which takes an expression rewrite in the monad of the extension hooks, with
    [f], one in any state's monad: the state's user data is threaded through [f]. *)
let with_hook_rewrite (k : (expr -> expr t) -> 'r t) ~(f : expr -> (expr, 'a) t_ext) :
    ('r, 'a) t_ext =
 fun s ->
  let data = ref s.state_user_data in
  let f_hook e (su : unit state) =
    let s', r = f e { su with state_user_data = !data } in
    data := s'.state_user_data;
    ({ s' with state_user_data = () }, r)
  in
  let s', r = k f_hook { s with state_user_data = () } in
  ({ s' with state_user_data = !data }, r)

let current_cli_config s = (s, s.state_cli_config)

(** [current_printers] are the printers of the active extension, built once per run -- see
    [printers_of_ext_hooks] for the pure/no-state version. *)
let current_printers (s : 'a state) : 'a state * printers =
  (s, Lazy.force s.state_printers)

(* Captured before [Logs] is shadowed below, for the rest of this file to use when
   logging something that doesn't need [printers] (plain values, no AST fragments). *)
module Stdlib_logs = Logs

(** Rewriter-aware counterparts of [Logs.debug]/[info]/[warn]/[err]/[app]: each takes a
    closure that -- in addition to the usual message-construction function [m] -- also
    receives the [printers] for whichever extension is active in the current state.

    The printer lookup happens inside the closure handed to the underlying [Logs]
    function, so -- exactly as with plain [Logs.debug] -- it is skipped entirely when the
    corresponding log level isn't enabled. *)
module Logs = struct
  let lift (log : ('a, unit) Stdlib_logs.msgf -> unit)
      (f : printers -> ('a, unit) Stdlib_logs.msgf) (s : 'st state) : 'st state * unit =
    log (fun m -> f (Lazy.force s.state_printers) m);
    (s, ())

  let debug f = lift Stdlib_logs.debug f
  let info f = lift Stdlib_logs.info f
  let warn f = lift Stdlib_logs.warn f
  let err f = lift Stdlib_logs.err f
  let app f = lift Stdlib_logs.app f
end

(** Warning: should only be used for debugging purposes *)
let __get_state s = (s, s)

let current_scope s : 'a state * SymbolTbl.scope = (s, s.state_table.tbl_curr)
let current_scope_id s : 'a state * qual_ident = (s, s.state_table.tbl_curr.scope_id)

(** The name of the root scope of the symbol table. *)
let root_scope_id s : 'a state * qual_ident = (s, SymbolTbl.root_ident s.state_table)

let current_scope_children s : 'a state * SymbolTbl.scope IdentHashtbl.t =
  (s, s.state_table.tbl_curr.scope_children)

let current_scope_entries s : 'a state * SymbolTbl.entry IdentHashtbl.t =
  (s, s.state_table.tbl_curr.scope_entries)

let current_user_state s : 'a state * 'a = (s, s.state_user_data)
let set_user_state user_data s = ({ s with state_user_data = user_data }, ())

(* Returns the single [state_isc_cache] table instance for this run. Callers
   [Hashtbl.find]/[Hashtbl.add] into it directly -- the table is mutated in place, not
   rebuilt, so no "set" counterpart is needed the way [state_user_data] has one. *)
let current_isc_cache s : 'a state * isc_template IscCacheTbl.t = (s, s.state_isc_cache)

let current_isc_shapes s : 'a state * isc_template list IscShapeTbl.t =
  (s, s.state_isc_shapes)

let current_module_name s : 'a state * qual_ident =
  let s, curr_scope = current_scope s in

  if curr_scope.scope_is_local then (s, QualIdent.pop curr_scope.scope_id)
  else
    (* Logs.warn (fun m -> m "Rewriter.generate_inv_function: Expected a local scope, but got a non-local scope: %a" QualIdent.pr curr_scope.scope_id); *)
    (s, curr_scope.scope_id)

let update_table f s = ({ s with state_table = f s.state_table }, ())

(* [update_table] for an [f] that reports to the run's diagnostics. *)
let update_table_reporting f s =
  ({ s with state_table = f ~diagnostics:s.state_diagnostics s.state_table }, ())

let is_ghost_scope s =
  let _, scope_id = current_scope_id s in
  ( s,
    NewSymbolsTree.scope_is_ghost_exn scope_id s.state_new_symbols_tree
    || Base.List.hd s.state_ghost_scope |> Base.Option.value ~default:false )

let exit_ghost s =
  ({ s with state_ghost_scope = Base.List.tl_exn s.state_ghost_scope }, ())

let enter_ghost b s = ({ s with state_ghost_scope = b :: s.state_ghost_scope }, ())

let is_relaxed_lookup s =
  (s, Base.List.hd s.state_relaxed_lookup |> Base.Option.value ~default:false)

let exit_relaxed_lookup s =
  ({ s with state_relaxed_lookup = Base.List.tl_exn s.state_relaxed_lookup }, ())

let enter_relaxed_lookup b s =
  ({ s with state_relaxed_lookup = b :: s.state_relaxed_lookup }, ())

(** Looks [qual_ident] up directly in the flat table of all fully-qualified symbols seen
    so far, bypassing [resolve]'s scope-relative guard/alias-chasing. Only valid for
    qualidents that already resolved successfully once before. *)
let find_absolute qual_ident s = (s, Base.Map.find s.state_table.tbl_symbols qual_ident)

let exit_block s = exit_ghost s

let enter_block block s =
  let is_ghost_scope =
    Base.List.hd_exn s.state_ghost_scope || Stmt.block_is_ghost block
  in
  enter_ghost is_ghost_scope s

let rec module_add_descendants (mdef : Module.t) (new_symbols_node : NewSymbolsTree.t) =
  let open Module in
  match new_symbols_node with
  | Node node ->
      let new_symbols, mod_def =
        Base.List.fold_map mdef.mod_def ~init:[] ~f:(fun accum instr ->
            match instr with
            | Import _ -> (accum, instr)
            | SymbolDef (ModDef mdef' as symbol) ->
                begin match Map.find node.children (Symbol.to_name symbol) with
                | None -> (accum, SymbolDef symbol)
                | Some child ->
                    let mdef' = module_add_descendants mdef' child in
                    (accum, SymbolDef (ModDef mdef'))
                end
            | SymbolDef (CallDef call_def as symbol) ->
                begin match Map.find node.children (Symbol.to_name symbol) with
                | None -> (accum, SymbolDef symbol)
                | Some (Node child) ->
                    let new_locals, new_mod_symbols =
                      Base.List.partition_map child.symbols ~f:(function
                        | VarDef ({ var_init = None; _ } as var_def) ->
                            First var_def.var_decl
                        | symbol -> Second symbol)
                    in
                    let call_decl =
                      {
                        call_def.call_decl with
                        call_decl_locals =
                          Base.List.rev_append new_locals
                            call_def.call_decl.call_decl_locals;
                      }
                    in
                    let call_def = { call_def with call_decl } in
                    (new_mod_symbols @ accum, SymbolDef (CallDef call_def))
                end
            | _ -> (accum, instr))
      in

      let new_instr =
        Base.List.rev_map ~f:(fun def -> SymbolDef def) (node.symbols @ new_symbols)
      in

      let mdef = { mdef with mod_def = new_instr @ mod_def } in

      mdef

let exit_module (mdef : Module.t) s =
  (* Logs.debug (fun m -> m "exit_module: %a" Module.pr (mdef)); *)
  let tbl = s.state_table in
  let _, scope_id = current_scope_id s in
  let state_new_symbols_tree, mdef =
    match NewSymbolsTree.find_node scope_id s.state_new_symbols_tree with
    | None -> (s.state_new_symbols_tree, mdef)
    | Some child ->
        let mdef = module_add_descendants mdef child in

        let state_new_symbols_tree =
          NewSymbolsTree.clear_node scope_id s.state_new_symbols_tree
        in

        (state_new_symbols_tree, mdef)
  in

  let state_ghost_scope = Base.List.tl_exn s.state_ghost_scope in
  let state_relaxed_lookup = Base.List.tl_exn s.state_relaxed_lookup in
  ( {
      s with
      state_table = SymbolTbl.exit tbl;
      state_new_symbols_tree;
      state_ghost_scope;
      state_relaxed_lookup;
    },
    mdef )

let exit_callable (call_def : Callable.t) s =
  (*Logs.debug (fun m ->
      m "exit_callable: %a" Ident.pr call_def.call_decl.call_decl_name);*)

  (* (match call_def.call_def with
     | Callable.FuncDef { func_body = Some _; _ } -> ()
     | Callable.ProcDef { proc_body = Some pp; _ } ->
      Logs.debug (fun m -> m "exit_callable: proc_body = %a" AstDef.Stmt.pr pp);
     | _ -> ()); *)
  let tbl = s.state_table in
  let _, scope_id = current_scope_id s in
  let state_new_symbols_tree, call_def =
    match NewSymbolsTree.find_node scope_id s.state_new_symbols_tree with
    | None -> (s.state_new_symbols_tree, call_def)
    | Some (Node node) ->
        let open Callable in
        let new_locals, new_mod_symbols =
          Base.List.partition_map node.symbols ~f:(function
            | VarDef ({ var_init = None; _ } as var_def) -> First var_def.var_decl
            | symbol -> Second symbol)
        in
        let call_decl =
          {
            call_def.call_decl with
            call_decl_locals =
              Base.List.rev_append new_locals call_def.call_decl.call_decl_locals;
          }
        in
        let call_def = { call_def with call_decl } in

        let state_new_symbols_tree =
          NewSymbolsTree.scope_add_symbols (QualIdent.pop scope_id) new_mod_symbols
            s.state_new_symbols_tree
        in
        let state_new_symbols_tree =
          NewSymbolsTree.clear_node scope_id state_new_symbols_tree
        in

        (state_new_symbols_tree, call_def)
  in

  let state_ghost_scope = Base.List.tl_exn s.state_ghost_scope in
  let state_relaxed_lookup = Base.List.tl_exn s.state_relaxed_lookup in
  Ident.deselect_callable ();
  ( {
      s with
      state_table = SymbolTbl.exit tbl;
      state_new_symbols_tree;
      state_ghost_scope;
      state_relaxed_lookup;
    },
    call_def )

let enter symbol s =
  Diagnostics.check_cancelled_now_and_then s.state_diagnostics;
  (*Logs.debug (fun m ->
      m "Rewriter.enter: symbol = %a" Ident.pr (AstDef.Symbol.to_name symbol));*)
  (* Logs.debug (fun m -> m "Rewriter.enter: symbol = %a" Symbol.pr (symbol)); *)
  let is_ghost_scope =
    match symbol with
    | Module.CallDef { call_decl; _ } -> Callable.is_ghost_kind call_decl.call_decl_kind
    | ModDef _ -> false
    | _ -> failwith "enter: expected module or callable symbol"
  in
  (* [MachineFree] only: a user-marked [UserFree] symbol's contract isn't pre-validated,
     so it must not enable [resolve_and_find_opt]'s relaxed-lookup fallback. *)
  let is_free_scope =
    match symbol with
    | Module.CallDef { call_decl = { call_decl_status = MachineFree; _ }; _ } -> true
    | ModDef { mod_decl = { mod_decl_status = MachineFree; _ }; _ } -> true
    | _ -> false
  in
  let relaxed_lookup =
    is_free_scope
    || Base.List.hd s.state_relaxed_lookup |> Base.Option.value ~default:false
  in
  let symbol_ident = Symbol.to_name symbol in
  let _, scope_id = current_scope_id s in
  (* A callable's names come from its own counters, starting above the names it contains
     (see [Ident.fresh]). *)
  (match symbol with
  | Module.CallDef callable ->
      let key =
        Base.String.concat ~sep:"."
          (Base.List.map
             (QualIdent.to_list (QualIdent.append scope_id symbol_ident))
             ~f:Ident.to_string)
      in
      Ident.select_callable key ~name:(Ident.to_string symbol_ident) ~seed:(fun () ->
          Callable.names ~stmt_ext_contents:s.state_ext_hooks.stmt_ext_contents callable)
  | _ -> ());
  let state_new_symbols_tree =
    NewSymbolsTree.create_node ~is_ghost:is_ghost_scope
      (QualIdent.append scope_id symbol_ident)
      s.state_new_symbols_tree
  in
  ( {
      s with
      state_table = SymbolTbl.enter_exn symbol_ident s.state_table;
      state_ghost_scope = is_ghost_scope :: s.state_ghost_scope;
      state_relaxed_lookup = relaxed_lookup :: s.state_relaxed_lookup;
      state_new_symbols_tree;
    },
    () )

let enter_module mdef = enter (ModDef mdef)

let enter_callable callable =
  (*Logs.debug (fun m -> m "Rewriter.enter_callable: callable ");*)
  enter (CallDef callable)

let declare_symbol symbol : unit t = update_table_reporting (SymbolTbl.add_symbol symbol)

(* See [SymbolTbl.add_transparent]. *)
let add_transparent ident target : unit t =
  update_table (SymbolTbl.add_transparent ident target)

let introduce_symbol symbol s =
  Ident.declare (AstDef.Symbol.to_name symbol);
  begin match symbol with
  | AstDef.Module.VarDef { var_decl; _ } -> record_var_declaration s var_decl
  | _ -> ()
  end;
  let _, scope_id = current_scope_id s in
  let state_new_symbols_tree =
    NewSymbolsTree.scope_add_symbols scope_id [ symbol ] s.state_new_symbols_tree
  in
  ( {
      s with
      state_table =
        (if s.state_update_table then
           SymbolTbl.add_symbol ~diagnostics:s.state_diagnostics symbol s.state_table
         else s.state_table);
      state_new_symbols_tree;
      (* state_new_symbols =
        (match s.state_new_symbols with
        | scope :: new_symbols -> (symbol :: scope) :: new_symbols
        | _ -> failwith "empty scope"); *)
    },
    () )

(* `f` represents a typechecking function that will be used to type-check 
 * `symbol` once the state has been set in the correct scope. 
 * This function is almost always intended to be `Typing.check_symbol` function. 
 * However, this cannot be set statically since 
 * that creates a recursive dependency between `module Rewriter` and `module Typing`. *)
let introduce_typecheck_symbols ~loc ~(f : AstDef.Module.symbol -> AstDef.Module.symbol t)
    (symbols : Module.symbol list) (s : 'a state) : 'a state * qual_ident list =
  let s, () =
    Logs.debug
      (fun printers m ->
        m "Rewriter.introduce_typecheck_symbols: symbols = %a"
          (Util.Print.pr_list_comma (fun ppf symbol ->
               Stdlib.Format.fprintf ppf "%a -> %a" AstDef.Ident.pr
                 (AstDef.Symbol.to_name symbol)
                 printers.pr_symbol symbol))
          symbols)
      s
  in

  let current_scope = s.state_table.tbl_curr.scope_id in
  let symbol__qual_idents =
    Base.List.map
      ~f:(fun symbol -> (symbol, QualIdent.append current_scope (Symbol.to_name symbol)))
      symbols
  in

  Stdlib_logs.debug (fun m ->
      m
        "\n\
        \      Rewriter.introduce_typecheck_symbols: current_scope = %a \n\
        \ Rewriter.introduce_typecheck_symbols: qual_ident = %a \n\
        \ "
        QualIdent.pr current_scope
        (Util.Print.pr_list_comma QualIdent.pr)
        (snd (Base.List.unzip symbol__qual_idents)));

  let s, () =
    Base.List.fold symbol__qual_idents ~init:(s, ()) ~f:(fun (s, ()) (symbol, _) ->
        declare_symbol symbol s)
  in

  (* if symbol is getting added to parent scope (see appropriate_scope in SymbolTbl.add_symbol, then we need to go to parent scope before calling `f` on `symbol`) *)
  let s, symbol__qual_idents =
    Base.List.fold_map ~init:s symbol__qual_idents ~f:(fun s (symbol, qual_ident) ->
        match symbol with
        | VarDef _ ->
            let s, symbol = f symbol s in
            (s, (symbol, qual_ident))
        | _ ->
            let s, () =
              Logs.debug
                (fun printers m ->
                  m "Rewriter.introduce_typecheck_symbols: Starting to type-check: %a "
                    printers.pr_symbol symbol)
                s
            in

            if s.state_table.tbl_curr.scope_is_local then
              let curr_scope_name = s.state_table.tbl_curr.scope_id.qual_base in

              let s = { s with state_table = SymbolTbl.exit s.state_table } in

              let s, symbol = f symbol s in

              let qual_ident =
                QualIdent.append s.state_table.tbl_curr.scope_id (Symbol.to_name symbol)
              in

              let s =
                { s with state_table = SymbolTbl.enter_exn curr_scope_name s.state_table }
              in

              (s, (symbol, qual_ident))
            else
              let s, symbol = f symbol s in
              (s, (symbol, qual_ident)))
  in

  let symbols, qual_idents = Base.List.unzip symbol__qual_idents in

  let s, () =
    Logs.debug
      (fun printers m ->
        m "Rewriter.introduce_typecheck_symbol end: symbols = %a"
          (Print.pr_list_comma printers.pr_symbol)
          symbols)
      s
  in

  ( {
      s with
      state_new_symbols_tree =
        NewSymbolsTree.scope_add_symbols current_scope symbols s.state_new_symbols_tree;
    },
    qual_idents )

let introduce_typecheck_symbol ~loc ~(f : AstDef.Module.symbol -> AstDef.Module.symbol t)
    (symbol : Module.symbol) (s : 'a state) : 'a state * qual_ident =
  let s, qual_idents = introduce_typecheck_symbols ~loc ~f [ symbol ] s in

  (s, Base.List.hd_exn qual_idents)

let introduce_typecheck_symbol' ~loc (symbol : Module.symbol) (s : 'a state) :
    'a state * qual_ident =
  introduce_typecheck_symbol ~loc ~f:!check_symbol_ref symbol s

let introduce_typecheck_symbol_at_scope' ~loc (symbol : Module.symbol)
    (scope_qi : qual_ident) (s : 'a state) : 'a state * qual_ident =
  let _, start_scope_id = current_scope_id s in

  let s = { s with state_table = SymbolTbl.goto_scope scope_qi s.state_table } in

  Stdlib_logs.debug (fun m ->
      m
        "introduce_typecheck_symbol_at_scope': scope_qi=%a; after goto, cuurent_scope: \
         %a; symbol = %a "
        QualIdent.pr scope_qi QualIdent.pr s.state_table.tbl_curr.scope_id Ident.pr
        (Symbol.to_name symbol));

  let s, _ = declare_symbol symbol s in
  let s, symbol = !check_symbol_ref symbol s in

  let state_new_symbols_tree =
    NewSymbolsTree.scope_add_symbols scope_qi [ symbol ] s.state_new_symbols_tree
  in

  let s =
    {
      s with
      state_table = SymbolTbl.goto_scope start_scope_id s.state_table;
      state_new_symbols_tree;
    }
  in

  let symbol_qual_ident = QualIdent.append scope_qi (Symbol.to_name symbol) in

  (* Logs.debug (fun m -> m "Rewriter.introduce_typecheck_symbol_at_scope: symbol_qual_ident = %a" QualIdent.pr symbol_qual_ident); *)
  (s, symbol_qual_ident)

let add_locals var_decls s =
  Base.List.iter var_decls ~f:(fun (var_decl : var_decl) ->
      Ident.declare var_decl.var_name;
      record_var_declaration s var_decl);
  if s.state_update_table then
    (*Logs.debug (fun m ->
        m "Rewriter.add_locals: var_decls = %a"
          (Print.pr_list_comma AstDef.Ident.pr)
          (List.map var_decls ~f:(fun (vd : var_decl) -> vd.var_name)));*)
    update_table_reporting (SymbolTbl.add_local_vars var_decls) s
  else (s, ())

(** Runs [m] with the variables [var_decls] of a binder declared, restoring the local
    variables of the same names afterwards: a binder copied from another callable may
    reuse the name of a variable of this one. *)
let with_bound_vars var_decls m =
  let open Syntax in
  let* tbl = get_table in
  let shadowed = SymbolTbl.shadowed_locals var_decls tbl in
  let* () = add_locals var_decls in
  let* result = m in
  let+ () = update_table (SymbolTbl.restore_symbols shadowed) in
  result

let add_call_decl_locals (call_decl : Callable.call_decl) =
  let open Syntax in
  let+ _ = add_locals call_decl.call_decl_formals
  and+ _ = add_locals call_decl.call_decl_returns
  and+ _ = add_locals call_decl.call_decl_locals in
  ()

(** Records the declaration of the member [symbol] of the current module, as a reference
    to itself. *)
let record_declaration symbol s =
  let name = QualIdent.from_ident (AstDef.Symbol.to_name symbol) in
  let target =
    QualIdent.append s.state_table.tbl_curr.scope_id (AstDef.Symbol.to_name symbol)
  in
  (* A member of a module the verifier generated is declared in the module it copies. *)
  if not (is_generated target) then record_reference s ~name ~target symbol;
  (s, ())

let set_symbol symbol s =
  (* Logs.debug (fun m -> m "Rewriter.set_symbol: symbol = %a" AstDef.Ident.pr (AstDef.Symbol.to_name symbol)); *)
  (* Logs.debug (fun m -> m "Rewriter.set_symbol: symbol = %a" Symbol.pr symbol); *)
  if s.state_update_table then
    ({ s with state_table = SymbolTbl.set_symbol symbol s.state_table }, ())
  else (s, ())

let import import_instr s = update_table_reporting (SymbolTbl.import import_instr) s

let wrap_user_state_rewriter (f : 'a state -> 'a state * 'b) (s : unit state) :
    'a state * 'b =
  f s

module VarDecl = struct
  let rewrite_types ~f var_decl : (var_decl, 'a) t_ext =
    let open Syntax in
    let+ var_type = f var_decl.AstDef.Type.var_type in
    { var_decl with var_type }
end

module Type = struct
  let descend ~f (tp_expr : Type.t) : (Type.t, 'a) t_ext =
    let open Syntax in
    match tp_expr with
    | App (constr, tp_list, tp_attr) ->
        let* tp_list = List.map tp_list ~f in

        let+ constr =
          match constr with
          | Data (qi, variant_decls) ->
              let+ variant_decls =
                List.map variant_decls ~f:(fun variant_decl ->
                    let+ variant_args =
                      List.map variant_decl.variant_args ~f:(fun var_decl ->
                          let+ var_type = f var_decl.var_type in
                          { var_decl with var_type })
                    in

                    { variant_decl with variant_args })
              in

              Type.Data (qi, variant_decls)
          | _ -> return constr
        in
        Type.App (constr, tp_list, tp_attr)

  let rec fold ~(init : 'a) ~(f : 'a -> Type.t -> ('a, 'b) t_ext) tp_expr : ('a, 'b) t_ext
      =
    let open Syntax in
    match tp_expr with
    | Type.App (_constr, tp_list, _tp_attr) as typ ->
        let* acc = f typ init in
        List.fold_left tp_list ~f:(fun acc typ -> fold ~f ~init:acc typ) ~init:acc

  let rewrite_qual_idents ~f (tp_expr : Type.t) : (Type.t, 'a) t_ext =
    return (AstDef.Type.map_qual_idents ~f tp_expr)
end

module Expr = struct
  let descend ~f (expr : Expr.t) : (Expr.t, 'a) t_ext =
    let open Syntax in
    match expr with
    | App (constr, expr_list, expr_attr) ->
        let+ expr_list = List.map expr_list ~f in
        Expr.App (constr, expr_list, expr_attr)
    | Binder (b, v_l, trgs, inner_expr, expr_attr) ->
        with_bound_vars v_l
          (let+ inner_expr = f inner_expr and+ trgs = List.map trgs ~f:(List.map ~f) in
           Expr.Binder (b, v_l, trgs, inner_expr, expr_attr))

  let rec rewrite_types ~(f : AstDef.Type.t -> (AstDef.Type.t, 'a) t_ext) (expr : Expr.t)
      : (Expr.t, 'a) t_ext =
    let open Syntax in
    match expr with
    | App (constr, expr_list, expr_attr) ->
        let* constr =
          match constr with
          | ExprExt expr_ext ->
              let* ext_hooks = current_ext_hooks in
              let+ expr_ext = ext_hooks.expr_ext_rewrite_types ~f expr_ext in

              Expr.ExprExt expr_ext
          | _ -> return constr
        in
        let+ expr_list = List.map expr_list ~f:(rewrite_types ~f)
        and+ expr_type = f expr_attr.expr_type
        and+ expr_type_annot = Option.map expr_attr.expr_type_annot ~f in
        let expr_attr = { expr_attr with expr_type; expr_type_annot } in
        Expr.App (constr, expr_list, expr_attr)
    | Binder (b, var_decls, trgs, inner_expr, expr_attr) ->
        let* var_decls = List.map var_decls ~f:(VarDecl.rewrite_types ~f) in
        with_bound_vars var_decls
          (let+ expr_type = f expr_attr.expr_type
           and+ expr_type_annot = Option.map expr_attr.expr_type_annot ~f
           and+ inner_expr = rewrite_types ~f inner_expr
           and+ trgs =
             List.map trgs ~f:(fun exprs -> List.map exprs ~f:(rewrite_types ~f))
           in
           Expr.Binder
             ( b,
               var_decls,
               trgs,
               inner_expr,
               { expr_attr with expr_type; expr_type_annot } ))

  (** [rewrite_qual_idents], but with [f] in the monad, so it can consult the symbol
      table. Type positions are left alone: only the constructor names are rewritten,
      which is what a caller canonicalizing symbol identity needs. *)
  let rec rewrite_qual_idents_m ~f (expr : Expr.t) : (Expr.t, 'a) t_ext =
    let open Syntax in
    match expr with
    | App (constr, expr_list, expr_attr) ->
        let* expr_list = List.map expr_list ~f:(rewrite_qual_idents_m ~f) in
        let+ constr =
          match constr with
          | Expr.Var qual_ident ->
              let+ qual_ident = f qual_ident in
              Expr.Var qual_ident
          | DataConstr qual_ident ->
              let+ qual_ident = f qual_ident in
              Expr.DataConstr qual_ident
          | DataDestr qual_ident ->
              let+ qual_ident = f qual_ident in
              Expr.DataDestr qual_ident
          | DataTest qual_ident ->
              let+ qual_ident = f qual_ident in
              Expr.DataTest qual_ident
          | AUPred qual_ident ->
              let+ qual_ident = f qual_ident in
              Expr.AUPred qual_ident
          | AUPredCommit qual_ident ->
              let+ qual_ident = f qual_ident in
              Expr.AUPredCommit qual_ident
          | ResourceView (FieldResource qual_ident) ->
              let+ qual_ident = f qual_ident in
              Expr.ResourceView (Expr.FieldResource qual_ident)
          | ResourceView (PredicateResource qual_ident) ->
              let+ qual_ident = f qual_ident in
              Expr.ResourceView (Expr.PredicateResource qual_ident)
          | ResourceView (AtomicUpdateResource qual_ident) ->
              let+ qual_ident = f qual_ident in
              Expr.ResourceView (Expr.AtomicUpdateResource qual_ident)
          | _ -> return constr
        in
        Expr.App (constr, expr_list, expr_attr)
    | Binder (b, var_decls, trgs, inner_expr, expr_attr) ->
        with_bound_vars var_decls
          (let+ inner_expr = rewrite_qual_idents_m ~f inner_expr
           and+ trgs =
             List.map trgs ~f:(fun exprs -> List.map exprs ~f:(rewrite_qual_idents_m ~f))
           in
           Expr.Binder (b, var_decls, trgs, inner_expr, expr_attr))

  let rec rewrite_qual_idents ~f (expr : Expr.t) : (Expr.t, 'a) t_ext =
    let open Syntax in
    match expr with
    | App (constr, expr_list, expr_attr) ->
        let+ expr_list = List.map expr_list ~f:(rewrite_qual_idents ~f)
        and+ expr_type = Type.rewrite_qual_idents ~f expr_attr.expr_type
        and+ expr_type_annot =
          Option.map expr_attr.expr_type_annot ~f:(Type.rewrite_qual_idents ~f)
        in
        let expr_attr = { expr_attr with expr_type; expr_type_annot } in
        let constr =
          match constr with
          | Var qual_ident -> Expr.Var (f qual_ident)
          | DataConstr qual_ident -> Expr.DataConstr (f qual_ident)
          | DataDestr qual_ident -> Expr.DataDestr (f qual_ident)
          | DataTest qual_ident -> Expr.DataTest (f qual_ident)
          | AUPred qual_ident -> Expr.AUPred (f qual_ident)
          | AUPredCommit qual_ident -> Expr.AUPredCommit (f qual_ident)
          | ResourceView family -> Expr.ResourceView (Expr.map_resource_family ~f family)
          | _ -> constr
        in
        Expr.App (constr, expr_list, expr_attr)
    | Binder (b, var_decls, trgs, inner_expr, expr_attr) ->
        let* var_decls =
          List.map var_decls ~f:(VarDecl.rewrite_types ~f:(Type.rewrite_qual_idents ~f))
        in
        with_bound_vars var_decls
          (let+ expr_type = Type.rewrite_qual_idents ~f expr_attr.expr_type
           and+ expr_type_annot =
             Option.map expr_attr.expr_type_annot ~f:(Type.rewrite_qual_idents ~f)
           and+ inner_expr = rewrite_qual_idents ~f inner_expr
           and+ trgs =
             List.map trgs ~f:(fun exprs -> List.map exprs ~f:(rewrite_qual_idents ~f))
           in
           Expr.Binder
             ( b,
               var_decls,
               trgs,
               inner_expr,
               { expr_attr with expr_type; expr_type_annot } ))
end

module Stmt = struct
  (** The arguments, witnesses, triggers and guard of [use] rewritten by [f], with the
      variables of its quantifier declared. *)
  let rewrite_use_expressions ~f (use : Stmt.use_desc) : (Stmt.use_desc, 'a) t_ext =
    let open Syntax in
    let vars =
      Base.Option.value_map use.use_quantifier ~default:[] ~f:(fun q -> q.use_vars)
    in
    let rewrite =
      let* use_quantifier =
        Option.map use.use_quantifier ~f:(fun quantifier ->
            let* use_triggers = List.map quantifier.use_triggers ~f:(List.map ~f) in
            let+ use_guard = Option.map quantifier.use_guard ~f in
            { quantifier with use_triggers; use_guard })
      in
      let* use_args = List.map use.use_args ~f in
      let+ use_witnesses_or_binds =
        match use.use_kind with
        | Fold ->
            List.map use.use_witnesses_or_binds ~f:(fun (name, witness) ->
                let+ witness = f witness in
                (name, witness))
        | Unfold -> return use.use_witnesses_or_binds
      in
      { use with use_quantifier; use_args; use_witnesses_or_binds }
    in
    if Base.List.is_empty vars then rewrite else with_bound_vars vars rewrite

  (** The types of the variables that the quantifier of [use] binds rewritten by [f]. *)
  let rewrite_use_var_types ~f (use : Stmt.use_desc) : (Stmt.use_desc, 'a) t_ext =
    let open Syntax in
    let+ use_quantifier =
      Option.map use.use_quantifier ~f:(fun quantifier ->
          let+ use_vars = List.map quantifier.use_vars ~f:(VarDecl.rewrite_types ~f) in
          { quantifier with use_vars })
    in
    { use with use_quantifier }

  let descend ~(f : Stmt.t -> (Stmt.t, 'a) t_ext) (stmt : Stmt.t) : (Stmt.t, 'a) t_ext =
    let open Syntax in
    match stmt.stmt_desc with
    | Block block_desc ->
        let* _ = enter_block block_desc in
        let* stmt_list = List.map block_desc.block_body ~f in
        let+ () = exit_block in
        { stmt with stmt_desc = Block { block_desc with block_body = stmt_list } }
    | Loop loop_desc ->
        let+ new_prebody = f loop_desc.loop_prebody
        and+ new_postbody = f loop_desc.loop_postbody in

        let loop_desc =
          { loop_desc with loop_prebody = new_prebody; loop_postbody = new_postbody }
        in

        { stmt with stmt_desc = Loop loop_desc }
    | Cond cond_desc ->
        let+ new_then_branch = f cond_desc.cond_then
        and+ new_else_branch = f cond_desc.cond_else in

        let cond_desc =
          { cond_desc with cond_then = new_then_branch; cond_else = new_else_branch }
        in

        { stmt with stmt_desc = Cond cond_desc }
    (* [StmtExt] isn't descended into here: unlike [rewrite_expressions_top]/
       [rewrite_types] below (always run in the plain unit-state [Rewriter.t]),
       [descend] is reused under arbitrary custom user-states via
       [eval_with_user_state] (e.g. atomicityAnalysis.ml, heapsExplicitTrnsl.ml's
       skolemization passes), so it can't call [ext_hooks.stmt_ext_rewrite] --
       that hook is fixed at unit state, same as every other [ext_hooks] entry, which
       would pin [descend]'s state type and break every other caller. Same
       pre-existing, accepted limitation as [Stmt.default_stmt_ext_symbols] and
       friends; a [StmtExt] node is expected to already be lowered (via
       [rewrites_stmt_ext]) long before any pass that relies on [descend] to reach a
       statement nested inside one runs. *)
    | _ -> return stmt

  let rewrite_expressions_top ~f ~c (stmt : Stmt.t) : (Stmt.t, 'a) t_ext =
    let open Syntax in
    match stmt.stmt_desc with
    | Basic basic_stmt -> (
        match basic_stmt with
        | VarDef var_def ->
            let+ new_init = Util.State.Option.map var_def.var_init ~f in
            { stmt with stmt_desc = Basic (VarDef { var_def with var_init = new_init }) }
        | Spec (sk, spec) ->
            let+ new_spec_form = f spec.spec_form in
            {
              stmt with
              stmt_desc = Basic (Spec (sk, { spec with spec_form = new_spec_form }));
            }
        | Assign assign ->
            let+ assign_rhs = f assign.assign_rhs in
            { stmt with stmt_desc = Basic (Assign { assign with assign_rhs }) }
        | Bind bind_desc ->
            let+ spec_form = f bind_desc.bind_rhs.spec_form in
            let bind_rhs = { bind_desc.bind_rhs with spec_form } in
            { stmt with stmt_desc = Basic (Bind { bind_desc with bind_rhs }) }
        | FieldRead field_read_desc ->
            let field_read_lhs = field_read_desc.field_read_lhs in
            let field_read_field = field_read_desc.field_read_field in
            let+ field_read_ref = f field_read_desc.field_read_ref in
            {
              stmt with
              stmt_desc =
                Basic
                  (FieldRead
                     {
                       field_read_desc with
                       field_read_lhs;
                       field_read_field;
                       field_read_ref;
                     });
            }
        | FieldWrite field_write_desc ->
            let* field_write_ref = f field_write_desc.field_write_ref in
            let+ field_write_val = f field_write_desc.field_write_val in
            {
              stmt with
              stmt_desc =
                Basic
                  (FieldWrite { field_write_desc with field_write_ref; field_write_val });
            }
        | Return expr ->
            let+ expr = f expr in
            { stmt with stmt_desc = Basic (Return expr) }
        | Call call ->
            let* call_args = List.map call.call_args ~f in
            let+ call_implicit_args =
              List.map call.call_implicit_args ~f:(Option.map ~f)
            in
            {
              stmt with
              stmt_desc = Basic (Call { call with call_args; call_implicit_args });
            }
        | Use use_desc ->
            let+ use_desc = rewrite_use_expressions ~f use_desc in
            { stmt with stmt_desc = Basic (Use use_desc) }
        | New new_desc ->
            let+ new_args =
              List.map new_desc.new_args ~f:(fun (x, e_opt) ->
                  let+ e_opt = Option.map e_opt ~f in
                  (x, e_opt))
            in
            { stmt with stmt_desc = Basic (New { new_desc with new_args }) }
        | Fpu fpu_desc ->
            let* fpu_old_val = Option.map fpu_desc.fpu_old_val ~f in
            let+ fpu_new_val = f fpu_desc.fpu_new_val in
            {
              stmt with
              stmt_desc = Basic (Fpu { fpu_desc with fpu_old_val; fpu_new_val });
            }
        | BasicStmtExt (stmt_ext, stmt_args) ->
            let+ stmt_args = List.map stmt_args ~f:(fun expr -> f expr) in
            { stmt with stmt_desc = Basic (BasicStmtExt (stmt_ext, stmt_args)) }
        | AUAction { auaction_kind } ->
            let+ auaction_kind =
              match auaction_kind with
              | BindAU _ -> return auaction_kind
              | OpenAU action ->
                  let+ token = f action.token
                  and+ proc_args = List.map action.proc_args ~f
                  and+ lhs = List.map action.lhs ~f in
                  Stmt.OpenAU { action with token; proc_args; lhs }
              | CommitAU { token; proc_args; proc_rets } ->
                  let+ token = f token
                  and+ proc_args = List.map proc_args ~f
                  and+ proc_rets = List.map proc_rets ~f in
                  Stmt.CommitAU { token; proc_args; proc_rets }
              | AbortAU { token; proc_args } ->
                  let+ token = f token and+ proc_args = List.map proc_args ~f in
                  Stmt.AbortAU { token; proc_args }
            in
            { stmt with stmt_desc = Basic (AUAction { auaction_kind }) }
        (* TODO: add remaining *)
        | _ -> return stmt)
    | StmtExt stmt_ext ->
        let* ext_hooks = current_ext_hooks in
        let+ stmt_ext = ext_hooks.stmt_ext_rewrite ~f ~c stmt_ext in
        { stmt with stmt_desc = StmtExt stmt_ext }
    | Loop loop_desc ->
        let+ new_contract =
          List.map loop_desc.loop_contract ~f:(fun contract ->
              let+ new_spec_form = f contract.spec_form in
              { contract with spec_form = new_spec_form })
        and+ new_contract_ext =
          let* ext_hooks = current_ext_hooks in
          List.map loop_desc.loop_contract_ext
            ~f:(ext_hooks.contract_ext_rewrite_exprs ~f)
        and+ new_prebody = c loop_desc.loop_prebody
        and+ new_test = f loop_desc.loop_test
        and+ new_postbody = c loop_desc.loop_postbody in
        {
          stmt with
          stmt_desc =
            Loop
              {
                loop_contract = new_contract;
                loop_contract_ext = new_contract_ext;
                loop_prebody = new_prebody;
                loop_test = new_test;
                loop_postbody = new_postbody;
              };
        }
    | Cond cond_desc ->
        let+ new_test = Option.map ~f cond_desc.cond_test
        and+ new_then_branch = c cond_desc.cond_then
        and+ new_else_branch = c cond_desc.cond_else in

        {
          stmt with
          stmt_desc =
            Cond
              {
                cond_desc with
                cond_test = new_test;
                cond_then = new_then_branch;
                cond_else = new_else_branch;
              };
        }
    | _ -> descend stmt ~f:c

  let rec rewrite_expressions ~f stmt : (Stmt.t, 'a) t_ext =
    rewrite_expressions_top ~f ~c:(rewrite_expressions ~f) stmt

  let rec rewrite_types ~f stmt : (Stmt.t, 'a) t_ext =
    let open Syntax in
    match stmt.Stmt.stmt_desc with
    | Stmt.Basic (VarDef var_def) ->
        let* var_decl = VarDecl.rewrite_types ~f var_def.var_decl
        and* new_init = Option.map var_def.var_init ~f:(Expr.rewrite_types ~f) in
        let+ _ = add_locals [ var_decl ] in
        {
          stmt with
          stmt_desc =
            Basic
              (VarDef { var_decl; var_init = new_init; var_is_free = var_def.var_is_free });
        }
    | Stmt.Basic (Use use) ->
        let* use_declarations =
          List.map use.use_declarations ~f:(VarDecl.rewrite_types ~f)
        in
        let* use = rewrite_use_var_types ~f { use with use_declarations } in
        let stmt = { stmt with stmt_desc = Basic (Use use) } in
        rewrite_expressions_top ~f:(Expr.rewrite_types ~f) ~c:(rewrite_types ~f) stmt
    | Stmt.Basic (BasicStmtExt (stmt_ext, stmt_args)) ->
        let* ext_hooks = current_ext_hooks in
        let* stmt_ext = ext_hooks.basic_stmt_ext_rewrite_types ~f stmt_ext in

        let stmt = { stmt with stmt_desc = Basic (BasicStmtExt (stmt_ext, stmt_args)) } in
        rewrite_expressions_top ~f:(Expr.rewrite_types ~f) ~c:(rewrite_types ~f) stmt
    | _ -> rewrite_expressions_top ~f:(Expr.rewrite_types ~f) ~c:(rewrite_types ~f) stmt

  let rec rewrite_qual_idents ~f stmt : (Stmt.t, 'a) t_ext =
    let open Syntax in
    match stmt.Stmt.stmt_desc with
    | Basic basic_stmt -> (
        match basic_stmt with
        | VarDef var_def ->
            let+ var_decl =
              VarDecl.rewrite_types ~f:(Type.rewrite_qual_idents ~f) var_def.var_decl
            and+ var_init =
              Option.map var_def.var_init ~f:(Expr.rewrite_qual_idents ~f)
            in
            {
              stmt with
              stmt_desc =
                Basic (VarDef { var_decl; var_init; var_is_free = var_def.var_is_free });
            }
        | Assign assign ->
            let+ assign_rhs = Expr.rewrite_qual_idents ~f assign.assign_rhs in
            let assign_lhs = Base.List.map assign.assign_lhs ~f in
            {
              stmt with
              stmt_desc = Basic (Assign { assign with assign_lhs; assign_rhs });
            }
        | Bind bind_desc ->
            let bind_lhs = Base.List.map bind_desc.bind_lhs ~f in
            let+ spec_form = Expr.rewrite_qual_idents ~f bind_desc.bind_rhs.spec_form in
            let bind_rhs = { bind_desc.bind_rhs with spec_form } in
            { stmt with stmt_desc = Basic (Bind { bind_lhs; bind_rhs }) }
        | FieldRead field_read_desc ->
            let field_read_lhs = f field_read_desc.field_read_lhs in
            let field_read_field = f field_read_desc.field_read_field in
            let+ field_read_ref =
              Expr.rewrite_qual_idents ~f field_read_desc.field_read_ref
            in
            {
              stmt with
              stmt_desc =
                Basic
                  (FieldRead
                     {
                       field_read_desc with
                       field_read_lhs;
                       field_read_field;
                       field_read_ref;
                     });
            }
        | FieldWrite field_write_desc ->
            let* field_write_val =
              Expr.rewrite_qual_idents ~f field_write_desc.field_write_val
            in
            let field_write_field = f field_write_desc.field_write_field in
            let+ field_write_ref =
              Expr.rewrite_qual_idents ~f field_write_desc.field_write_ref
            in
            {
              stmt with
              stmt_desc =
                Basic (FieldWrite { field_write_ref; field_write_field; field_write_val });
            }
        | Return expr ->
            let+ expr = Expr.rewrite_qual_idents ~f expr in
            { stmt with stmt_desc = Basic (Return expr) }
        | Call call ->
            let* call_args = List.map call.call_args ~f:(Expr.rewrite_qual_idents ~f) in
            let+ call_implicit_args =
              List.map call.call_implicit_args
                ~f:(Option.map ~f:(Expr.rewrite_qual_idents ~f))
            in
            let call_lhs = Base.List.map call.call_lhs ~f in
            let call_name = f call.call_name in
            {
              stmt with
              stmt_desc =
                Basic
                  (Call { call with call_lhs; call_name; call_args; call_implicit_args });
            }
        | Reveal names ->
            return { stmt with stmt_desc = Basic (Reveal (Base.List.map names ~f)) }
        | Use use_desc ->
            let use_name = f use_desc.use_name in
            let* use_desc =
              rewrite_use_var_types ~f:(Type.rewrite_qual_idents ~f) use_desc
            in
            let* use_desc =
              rewrite_use_expressions ~f:(Expr.rewrite_qual_idents ~f) use_desc
            in
            let use_initializations =
              Base.List.map use_desc.use_initializations ~f:(fun name ->
                  QualIdent.to_ident (f (QualIdent.from_ident name)))
            in
            let+ use_declarations =
              List.map use_desc.use_declarations ~f:(fun declaration ->
                  let+ var_type = Type.rewrite_qual_idents ~f declaration.var_type in
                  {
                    declaration with
                    var_name =
                      QualIdent.to_ident (f (QualIdent.from_ident declaration.var_name));
                    var_type;
                  })
            in
            let use_witnesses_or_binds =
              match use_desc.use_kind with
              | Fold -> use_desc.use_witnesses_or_binds
              | Unfold ->
                  Base.List.map use_desc.use_witnesses_or_binds ~f:(fun (i, e) ->
                      (QualIdent.to_ident (f (QualIdent.from_ident i)), e))
            in

            {
              stmt with
              stmt_desc =
                Basic
                  (Use
                     {
                       use_desc with
                       use_name;
                       use_witnesses_or_binds;
                       use_declarations;
                       use_initializations;
                     });
            }
        | New new_desc ->
            let new_lhs = f new_desc.new_lhs in
            let+ new_args =
              List.map new_desc.new_args ~f:(fun (x, e_opt) ->
                  let+ e_opt = Option.map e_opt ~f:(Expr.rewrite_qual_idents ~f) in
                  (f x, e_opt))
            in
            { stmt with stmt_desc = Basic (New { new_desc with new_lhs; new_args }) }
        | Fpu fpu_desc ->
            let fpu_field = f fpu_desc.fpu_field in
            let+ fpu_ref = Expr.rewrite_qual_idents ~f fpu_desc.fpu_ref
            and+ fpu_old_val =
              Option.map fpu_desc.fpu_old_val ~f:(Expr.rewrite_qual_idents ~f)
            and+ fpu_new_val = Expr.rewrite_qual_idents ~f fpu_desc.fpu_new_val in
            {
              stmt with
              stmt_desc = Basic (Fpu { fpu_ref; fpu_field; fpu_old_val; fpu_new_val });
            }
        | Havoc hvc ->
            let havoc_var = f hvc.havoc_var in
            return { stmt with stmt_desc = Basic (Havoc { hvc with havoc_var }) }
        (* TODO: add remaining *)
        | _ ->
            rewrite_expressions_top ~f:(Expr.rewrite_qual_idents ~f)
              ~c:(rewrite_qual_idents ~f) stmt)
    | _ ->
        rewrite_expressions_top ~f:(Expr.rewrite_qual_idents ~f)
          ~c:(rewrite_qual_idents ~f) stmt
end

module Callable = struct
  let rewrite_expressions_top ~(fe : expr -> (expr, 'a) t_ext) ~fs callable :
      (Callable.t, 'a) t_ext =
    let open Syntax in
    let open AstDef.Stmt in
    let rewrite_specs specs =
      List.map specs ~f:(fun spec ->
          let+ new_spec_form = fe spec.spec_form
          and+ spec_trigs = List.map spec.spec_trigs ~f:(List.map ~f:fe) in
          { spec with spec_form = new_spec_form; spec_trigs })
    in
    let call_decl = Callable.to_decl callable in
    (* [call_decl_contract_ext] is left as-is here, same as [stmt_ext] in the proc body
       below -- neither extension point is substituted during this generic rewrite
       (used for e.g. module-instantiation substitution), a pre-existing gap this
       doesn't attempt to close. *)
    let* _ = add_call_decl_locals call_decl
    and* new_preconds = rewrite_specs call_decl.call_decl_precond
    and* new_postconds = rewrite_specs call_decl.call_decl_postcond in
    (* The target is a name, not an expression: [rewrite_qual_idents] maps it. *)
    let* call_decl_ancestry =
      Option.map call_decl.call_decl_ancestry ~f:(fun clause ->
          let+ ancestry_args = List.map clause.ancestry_args ~f:fe in
          { clause with ancestry_args })
    in
    let call_decl =
      {
        call_decl with
        call_decl_precond = new_preconds;
        call_decl_postcond = new_postconds;
        call_decl_ancestry;
      }
    in
    match callable.call_def with
    | Callable.FuncDef { func_body } ->
        let+ func_body = Option.map func_body ~f:fe in
        Callable.{ call_decl; call_def = Callable.FuncDef { func_body } }
    | Callable.ProcDef { proc_body } ->
        (* Logs.debug (fun m -> m "Rewriter.Callable.rewrite_expressions_top: old_proc_body = %a" (Print.pr_option AstDef.Stmt.pr) proc_body); *)
        let+ proc_body = Option.map proc_body ~f:fs in
        (* Logs.debug (fun m -> m "Rewriter.Callable.rewrite_expressions_top: new_proc_body = %a" (Print.pr_option AstDef.Stmt.pr) proc_body); *)
        Callable.{ call_decl; call_def = Callable.ProcDef { proc_body } }

  let rewrite_scoped ~f callable =
    let open Syntax in
    (*Logs.debug (fun m ->
        m "Rewriter.Callable.rewrite_scoped: callable = %a" Callable.pr callable);*)

    (* rewrite_scoped assumes the callable will always be opened BEFORE any Callable.rewrite_ call.
       This is ensured in all the Module.rewrite_ methods.

       Therefore, no need to call enter_callable or exit_callable here.
    *)
    (*Logs.debug (fun m -> m "Rewriter.Callable.rewrite_scoped: entered callable");*)
    let* callable = f callable in

    return callable

  let rewrite_expressions ~f callable =
    rewrite_scoped
      ~f:(rewrite_expressions_top ~fe:f ~fs:(Stmt.rewrite_expressions ~f))
      callable

  let rewrite_types_top ~(ft : type_expr -> type_expr t) ~fe ~fs callable :
      (Callable.t, 'a) t_ext =
    let open Syntax in
    let call_decl = Callable.to_decl callable in
    let* call_decl_formals =
      List.map call_decl.call_decl_formals ~f:(VarDecl.rewrite_types ~f:ft)
    and* call_decl_returns =
      List.map call_decl.call_decl_returns ~f:(VarDecl.rewrite_types ~f:ft)
    and* call_decl_locals =
      List.map call_decl.call_decl_locals ~f:(VarDecl.rewrite_types ~f:ft)
    in
    let call_decl =
      { call_decl with call_decl_formals; call_decl_returns; call_decl_locals }
    in
    let callable = { callable with call_decl } in
    rewrite_expressions_top ~fe ~fs callable

  let rewrite_types ~f callable =
    rewrite_scoped
      ~f:(rewrite_types_top ~ft:f ~fe:(Expr.rewrite_types ~f) ~fs:(Stmt.rewrite_types ~f))
      callable

  let rewrite_stmts ~f callable =
    let id_expr_rewriter e = return e in

    rewrite_scoped ~f:(rewrite_expressions_top ~fe:id_expr_rewriter ~fs:f) callable

  let rewrite_qual_idents ~f callable =
    let open Syntax in
    let* callable =
      rewrite_scoped
        ~f:
          (rewrite_types_top ~ft:(Type.rewrite_qual_idents ~f)
             ~fe:(Expr.rewrite_qual_idents ~f) ~fs:(Stmt.rewrite_qual_idents ~f))
        callable
    in

    let rewrite_mask_entries entries =
      List.map entries ~f:(fun (head, args) ->
          let+ args = List.map args ~f:(Expr.rewrite_qual_idents ~f) in
          (AstDef.Callable.map_mask_head head ~f, args))
    in
    let* call_decl_bound =
      match callable.call_decl.call_decl_bound with
      | None -> return None
      | Some clause ->
          let+ bound_entries = rewrite_mask_entries clause.bound_entries in
          Some { clause with bound_entries }
    in
    (* Location parameters name a field of the callable's own module, so a
       substitution has to reach them too -- otherwise a call through an instance
       would still see the functor's abstract field. *)
    let call_decl_loc_params = Base.List.map callable.call_decl.call_decl_loc_params ~f in
    let* call_decl_ancestry =
      Option.map callable.call_decl.call_decl_ancestry ~f:(fun clause ->
          let+ ancestry_args =
            List.map clause.ancestry_args ~f:(Expr.rewrite_qual_idents ~f)
          in
          { clause with ancestry_target = f clause.ancestry_target; ancestry_args })
    in
    let* call_decl_contract_ext =
      let* ext_hooks = current_ext_hooks in
      with_hook_rewrite ~f:(Expr.rewrite_qual_idents ~f) (fun f_hook ->
          List.map callable.call_decl.call_decl_contract_ext
            ~f:(ext_hooks.contract_ext_rewrite_exprs ~f:f_hook))
    in
    let callable =
      {
        callable with
        call_decl =
          {
            callable.call_decl with
            call_decl_bound;
            call_decl_contract_ext;
            call_decl_loc_params;
            call_decl_ancestry;
            call_decl_alias = Base.Option.map callable.call_decl.call_decl_alias ~f;
          };
      }
    in
    return callable
end

module NamespaceContract = struct
  let rewrite_requalification ~transformations contract =
    return (AstDef.NamespaceContract.requalify_contract transformations contract)

  let rewrite_qual_idents ~f contract =
    AstDef.NamespaceContract.map_state
      ~name:(fun name -> return (f name))
      ~expr:(Expr.rewrite_qual_idents ~f) ~typ:(Type.rewrite_qual_idents ~f) contract
end

module Module = struct
  let rec rewrite_symbols ~f (mdef : Module.t) : (Module.t, 'a) t_ext =
    let open Module in
    let open Syntax in
    let* _ = enter_module mdef
    and* symbols =
      List.map mdef.mod_def ~f:(function
        | SymbolDef symbol ->
            (* Logs.debug (fun m -> m "Rewriter.Module.rewrite_symbols: old_symbol: %a" AstDef.Symbol.pr symbol); *)
            let* symbol_def = f symbol in
            let* _ = set_symbol symbol_def in

            (* Logs.debug (fun m -> m "Rewriter.Module.rewrite_symbols: new_symbol: %a" AstDef.Symbol.pr symbol); *)
            let* tbl = get_table in

            (* Logs.debug (fun m -> m "Rewriter.Module.rewrite_symbols: SymbolTbl Symbols: \n%a\n" (Util.Print.pr_list_comma (fun ppf (k,v) -> Stdlib.Format.fprintf ppf "%a -> %a" QualIdent.pr k Module.pr_symbol v)) (Map.to_alist (Map.filter_keys tbl.tbl_symbols ~f:(fun k -> Poly.((QualIdent.to_string k) = "$Program.pr"))))); *)
            return (SymbolDef symbol_def)
        | import -> return import)
    in
    let mdef = { mdef with mod_def = symbols } in
    exit_module mdef

  let rec rec_rewrite_symbols ~f (mdef : Module.t) : (Module.t, 'a) t_ext =
    let open Module in
    let open Syntax in
    let* _ = enter_module mdef
    and* symbols =
      List.map mdef.mod_def ~f:(function
        | SymbolDef symbol ->
            let* symbol_def =
              match symbol with
              | ModDef mod_def ->
                  let* new_mod_def = rec_rewrite_symbols ~f mod_def in
                  return @@ ModDef new_mod_def
              | _ -> return symbol
            in

            (* Logs.debug (fun m -> m "Rewriter.Module.rewrite_symbols: old_symbol: %a" AstDef.Symbol.pr symbol); *)
            let+ symbol_def = f symbol_def and+ _ = set_symbol symbol_def in
            (* Logs.debug (fun m -> m "Rewriter.Module.rewrite_symbols: new_symbol: %a" AstDef.Symbol.pr symbol); *)
            SymbolDef symbol_def
        | import -> return import)
    in
    let mdef = { mdef with mod_def = symbols } in
    exit_module mdef

  let rec rewrite_expressions ~f mdef : (Module.t, 'a) t_ext =
    let open Syntax in
    let open Module in
    let rewrite_symbol = function
      | VarDef var_def ->
          let+ new_var_init = Option.map var_def.var_init ~f in
          VarDef { var_def with var_init = new_var_init }
      | CallDef { call_decl = { call_decl_alias = Some _; _ }; _ } as symbol ->
          return symbol
      | CallDef call_def ->
          let* _ = enter_callable call_def in

          let* new_call_def = Callable.rewrite_expressions ~f call_def in
          let+ new_call_def = exit_callable new_call_def in

          CallDef new_call_def
      | ModDef mod_def ->
          let+ new_mod_def = rewrite_expressions ~f mod_def in
          ModDef new_mod_def
      | mem_def -> return mem_def
    in
    rewrite_symbols ~f:rewrite_symbol mdef

  let rec rewrite_stmts ~f mdef : (Module.t, 'a) t_ext =
    let open Syntax in
    let open Module in
    let rewrite_symbol = function
      | CallDef { call_decl = { call_decl_alias = Some _; _ }; _ } as symbol ->
          return symbol
      | CallDef call_def ->
          let* _ = enter_callable call_def in

          let* new_call_def = Callable.rewrite_stmts ~f call_def in
          let+ new_call_def = exit_callable new_call_def in

          CallDef new_call_def
      | ModDef mod_def ->
          let+ new_mod_def = rewrite_stmts ~f mod_def in
          ModDef new_mod_def
      | mem_def -> return mem_def
    in
    rewrite_symbols ~f:rewrite_symbol mdef

  let rec rewrite_types ~f mdef : (Module.t, 'a) t_ext =
    let open Syntax in
    let rewrite_symbol : Module.symbol -> Module.symbol t =
      let open Module in
      function
      | TypeDef type_def ->
          let+ type_def_expr = Option.map type_def.type_def_expr ~f in
          TypeDef { type_def with type_def_expr }
      | ConstrDef constr_def ->
          let+ constr_args = List.map constr_def.constr_args ~f:(VarDecl.rewrite_types ~f)
          and+ constr_return_type = f constr_def.constr_return_type in
          ConstrDef { constr_def with constr_args; constr_return_type }
      | DestrDef destr_def ->
          let+ destr_arg = f destr_def.destr_arg
          and+ destr_return_type = f destr_def.destr_return_type in
          DestrDef { destr_def with destr_arg; destr_return_type }
      | VarDef var_def ->
          let+ var_decl = VarDecl.rewrite_types ~f var_def.var_decl
          and+ var_init = Option.map var_def.var_init ~f:(Expr.rewrite_types ~f) in
          VarDef { var_decl; var_init; var_is_free = var_def.var_is_free }
      | FieldDef field_def ->
          let+ field_type = f field_def.field_type in
          FieldDef { field_def with field_type }
      | CallDef ({ call_decl = { call_decl_alias = Some _; _ } as decl; _ } as call) ->
          let* call_decl_formals =
            List.map decl.call_decl_formals ~f:(VarDecl.rewrite_types ~f)
          in
          let+ call_decl_returns =
            List.map decl.call_decl_returns ~f:(VarDecl.rewrite_types ~f)
          in
          CallDef
            { call with call_decl = { decl with call_decl_formals; call_decl_returns } }
      | CallDef call_def ->
          let* _ = enter_callable call_def in

          let* new_call_def = Callable.rewrite_types ~f call_def in
          let+ new_call_def = exit_callable new_call_def in

          CallDef new_call_def
      | ModDef mod_def ->
          let+ new_mod_def = rewrite_types ~f mod_def in
          ModDef new_mod_def
      | mem_def -> return mem_def
    in
    rewrite_symbols ~f:rewrite_symbol mdef

  (** Applies [f] to every callable, recovering from the errors of each. Fails at the end
      if any failed, since a later pass expects every callable rewritten. *)
  let rewrite_callables ~f mdef : (Module.t, 'a) t_ext =
    let open Syntax in
    let rec rewrite mdef =
      let rewrite_symbol =
        let open Module in
        function
        | CallDef { call_decl = { call_decl_alias = Some _; _ }; _ } as symbol ->
            return symbol
        | CallDef call_def ->
            recover ~fallback:(CallDef call_def)
            @@ let* _ = enter_callable call_def in
               let* new_call_def = f call_def in
               let+ new_call_def = exit_callable new_call_def in
               CallDef new_call_def
        | ModDef mod_def ->
            let+ new_mod_def = rewrite mod_def in
            ModDef new_mod_def
        | mem_def -> return mem_def
      in
      rewrite_symbols ~f:rewrite_symbol mdef
    in
    fun s ->
      let recorded = Diagnostics.error_count s.state_diagnostics in
      let s, mdef = rewrite mdef s in
      if Diagnostics.error_count s.state_diagnostics > recorded then Error.fail_with []
      else (s, mdef)

  let rewrite_instance_qual_idents ~f mod_inst =
    let open Syntax in
    let open Module in
    let+ mod_inst_def =
      Option.map mod_inst.mod_inst_def ~f:(fun application ->
          let mod_inst_def_args = Module.application_args application in
          let+ mod_inst_def_args =
            List.map mod_inst_def_args ~f:(function
              | Module.ModArg qi -> return (Module.ModArg (f qi))
              | Module.TypeArg tp ->
                  let+ tp = Type.rewrite_qual_idents ~f tp in
                  Module.TypeArg tp)
          in
          Module.map_application application ~target:f ~args:(fun _ -> mod_inst_def_args))
    in
    let mod_inst_type = f mod_inst.mod_inst_type in
    let mod_inst_shared =
      Base.List.map mod_inst.mod_inst_shared ~f:(fun (generated, inst) ->
          (f generated, f inst))
    in
    { mod_inst with mod_inst_type; mod_inst_def; mod_inst_shared }

  let rec rewrite_qual_idents_in_symbol ?transformations ~(f : QualIdent.t -> QualIdent.t)
      : Module.symbol -> (Module.symbol, 'a) t_ext =
    let open Syntax in
    let open Module in
    function
    | ModInst mod_inst ->
        let+ mod_inst = rewrite_instance_qual_idents ~f mod_inst in
        ModInst mod_inst
    | TypeDef type_def ->
        let+ type_def_expr =
          Option.map type_def.type_def_expr ~f:(Type.rewrite_qual_idents ~f)
        in
        TypeDef { type_def with type_def_expr }
    | ConstrDef constr_def ->
        let+ constr_args =
          List.map constr_def.constr_args
            ~f:(VarDecl.rewrite_types ~f:(Type.rewrite_qual_idents ~f))
        and+ constr_return_type =
          Type.rewrite_qual_idents ~f constr_def.constr_return_type
        in
        ConstrDef { constr_def with constr_args; constr_return_type }
    | DestrDef destr_def ->
        let+ destr_arg = Type.rewrite_qual_idents ~f destr_def.destr_arg
        and+ destr_return_type =
          Type.rewrite_qual_idents ~f destr_def.destr_return_type
        in
        DestrDef { destr_def with destr_arg; destr_return_type }
    | VarDef var_def ->
        let+ var_decl =
          VarDecl.rewrite_types ~f:(Type.rewrite_qual_idents ~f) var_def.var_decl
        and+ var_init = Option.map var_def.var_init ~f:(Expr.rewrite_qual_idents ~f) in
        VarDef { var_decl; var_init; var_is_free = var_def.var_is_free }
    | FieldDef field_def ->
        let+ field_type = Type.rewrite_qual_idents ~f field_def.field_type in
        FieldDef
          {
            field_def with
            field_type;
            field_alias = Base.Option.map field_def.field_alias ~f;
            field_constraint = Base.Option.map field_def.field_constraint ~f;
          }
    | MaskDef mask_def ->
        let* mask_formals =
          List.map mask_def.mask_formals
            ~f:(VarDecl.rewrite_types ~f:(Type.rewrite_qual_idents ~f))
        in
        let+ mask_body =
          Option.map mask_def.mask_body ~f:(fun entries ->
              List.map entries ~f:(fun (head, args) ->
                  let+ args = List.map args ~f:(Expr.rewrite_qual_idents ~f) in
                  (AstDef.Callable.map_mask_head head ~f, args)))
        in
        MaskDef { mask_def with mask_formals; mask_body }
    | CallDef ({ call_decl = { call_decl_alias = Some target; _ } as decl; _ } as call) ->
        let* call_decl_formals =
          List.map decl.call_decl_formals
            ~f:(VarDecl.rewrite_types ~f:(Type.rewrite_qual_idents ~f))
        in
        let+ call_decl_returns =
          List.map decl.call_decl_returns
            ~f:(VarDecl.rewrite_types ~f:(Type.rewrite_qual_idents ~f))
        in
        CallDef
          {
            call with
            call_decl =
              {
                decl with
                call_decl_formals;
                call_decl_returns;
                call_decl_alias = Some (f target);
              };
          }
    | CallDef call_def ->
        let* _ = enter_callable call_def in

        let* new_call_def = Callable.rewrite_qual_idents ~f call_def in
        let+ new_call_def = exit_callable new_call_def in

        CallDef new_call_def
    | ModDef mod_def ->
        let+ new_mod_def = rewrite_qual_idents ?transformations ~f mod_def in
        ModDef new_mod_def

  and rewrite_qual_idents ?transformations ~f mdef : (Module.t, 'a) t_ext =
    (* TODO: rewrite imports *)
    let open Syntax in
    let open Module in
    let* mdef1 =
      rewrite_symbols ~f:(rewrite_qual_idents_in_symbol ?transformations ~f) mdef
    in
    let* formals =
      List.map (Module.formals mdef1.mod_decl) ~f:(rewrite_instance_qual_idents ~f)
    in
    let+ mod_decl_mask_contract =
      Option.map mdef1.mod_decl.mod_decl_mask_contract
        ~f:
          (match transformations with
          | None -> NamespaceContract.rewrite_qual_idents ~f
          | Some transformations ->
              NamespaceContract.rewrite_requalification ~transformations)
    in
    let mod_decl_interfaces =
      Set.fold mdef1.mod_decl.mod_decl_interfaces
        ~init:(Set.empty (module QualIdent))
        ~f:(fun interfaces id -> Set.add interfaces (f id))
    in
    let mod_decl_returns =
      Base.List.map mdef1.mod_decl.mod_decl_returns ~f:(fun (qi, args) ->
          let args =
            Base.List.map args ~f:(function
              | Module.ModArg qi -> Module.ModArg (f qi)
              (* [TypeArg]s in a parent clause are resolved to modules during
                 type-checking, so any surviving here needs no requalification. *)
              | Module.TypeArg _ as arg -> arg)
          in
          (f qi, args))
    in
    let mod_decl =
      Module.with_formals
        {
          mdef1.mod_decl with
          mod_decl_interfaces;
          mod_decl_returns;
          mod_decl_mask_contract;
          mod_decl_instance_subst =
            Base.List.map mdef1.mod_decl.mod_decl_instance_subst
              ~f:(fun (source, target) ->
                (f source, QualIdent.to_list (f (QualIdent.from_list target))));
          mod_decl_sealed_target =
            Base.Option.map mdef1.mod_decl.mod_decl_sealed_target ~f;
        }
        formals
    in
    { mdef1 with mod_decl }
end

module Symbol = struct
  let is_module_instance (name, symbol, subst) =
    match symbol with
    | AstDef.Module.ModDef m -> SymbolTbl.module_is_instantiated name m.mod_decl subst
    | _ -> SymbolTbl.is_instance subst

  let reify ((name, symbol, subst) as resolved) =
    (*Logs.debug (fun m ->
        m "Rewriter.Symbol.reify %a; %a" AstDef.Symbol.pr symbol
          (Print.pr_list_comma (fun ppf (q, i_l) ->
               Stdlib.Format.fprintf ppf "%a -> %a" QualIdent.pr q
                 (Print.pr_list_comma Ident.pr)
                 i_l))
          subst);*)
    match SymbolTbl.qid_subst subst with
    | [] -> return symbol
    | _ -> (
        let open Syntax in
        let* ext_hooks = current_ext_hooks in
        let+ tbl = get_table in
        let tbl_scope = SymbolTbl.goto name tbl in
        let seal =
          match symbol with
          | AstDef.Module.CallDef { call_def = ProcDef { proc_body }; _ } ->
              Base.Option.is_some proc_body
          | _ -> false
        in
        let symbol0 =
          match symbol with
          | AstDef.Module.ModDef mod_def ->
              let mod_decl =
                {
                  mod_def.mod_decl with
                  mod_decl_parameters =
                    (if is_module_instance resolved then AstDef.Module.Structure
                     else mod_def.mod_decl.mod_decl_parameters);
                  mod_decl_is_interface =
                    (if SymbolTbl.has_binding name subst then SymbolTbl.is_abstract subst
                     else mod_def.mod_decl.mod_decl_is_interface);
                }
              in
              AstDef.Module.ModDef { mod_def with mod_decl }
          | CallDef ({ call_def = ProcDef _; _ } as callable) ->
              (* Reification discards procedure bodies; retain the original status
                 until qualification has finished. *)
              CallDef { callable with call_def = ProcDef { proc_body = None } }
          | _ -> symbol
        in
        (* A substituted name may lead through an alias of the argument, such as the
           instance of a generic type that the argument's interface declares. *)
        let requalify qid =
          let requalified = QualIdent.requalify (SymbolTbl.qid_subst subst) qid in
          if QualIdent.equal requalified qid then qid
          else SymbolTbl.follow_transparent requalified tbl
        in
        let _, symbol1 =
          eval ~ext_hooks
            (Module.rewrite_qual_idents_in_symbol
               ~transformations:
                 [ AstDef.NamespaceContract.Substitute (SymbolTbl.qid_subst subst) ]
               ~f:requalify symbol0)
            tbl_scope
        in

        (* Logs.debug (fun m -> m "Rewriter.Symbol.reify: Reified symbol = %a" AstDef.Symbol.pr symbol1); *)
        match symbol1 with
        | CallDef call_def ->
            let call_def = AstDef.Callable.set_machine_free call_def in
            let call_decl =
              {
                call_def.call_decl with
                call_decl_is_sealed = call_def.call_decl.call_decl_is_sealed || seal;
              }
            in
            AstDef.Module.CallDef { call_def with call_decl }
        | _ -> symbol1)

  let reify_type_def loc (name, symbol, subst) : (AstDef.Type.t Base.Option.t, 'a) t_ext =
    let open Syntax in
    match symbol with
    | AstDef.Module.TypeDef { type_def_expr = None; _ } -> return None
    | TypeDef { type_def_expr = Some tp_expr; _ } ->
        let+ tp_expr =
          Type.rewrite_qual_idents
            ~f:(subst |> SymbolTbl.qid_subst |> QualIdent.requalify)
            tp_expr
        in
        Some tp_expr
    | ModDef { mod_decl = { mod_decl_rep = Some rep_id; _ }; _ } ->
        let+ tp_expr =
          AstDef.Type.mk_var (QualIdent.append name rep_id)
          |> Type.rewrite_qual_idents
               ~f:(subst |> SymbolTbl.qid_subst |> QualIdent.requalify)
        in
        Some tp_expr
    | _ -> Error.error loc "Expected type identifier"

  let reify_type loc (_name, symbol, subst) : (AstDef.Type.t, 'a) t_ext =
    let tp_expr =
      match symbol with
      | AstDef.Module.VarDef { var_decl; _ } -> var_decl.var_type
      | FieldDef field_def -> field_def.field_type
      | _ -> Error.error loc "Expected expression identifier"
    in
    match SymbolTbl.qid_subst subst with
    | [] -> return tp_expr
    | subst -> Type.rewrite_qual_idents ~f:(QualIdent.requalify subst) tp_expr

  let reify_field_type loc (_name, symbol, subst) : (AstDef.Type.t, 'a) t_ext =
    let tp_expr =
      match symbol with
      | AstDef.Module.FieldDef { field_type = App (Fld, [ tp ], _); _ } -> tp
      | _ -> Error.error loc "Expected field identifier"
    in
    match SymbolTbl.qid_subst subst with
    | [] -> return tp_expr
    | subst -> Type.rewrite_qual_idents ~f:(QualIdent.requalify subst) tp_expr

  let reify_var_decl ((name, symbol, subst) as resolved) =
    let open Syntax in
    match symbol with
    | AstDef.Module.VarDef { var_decl; _ } ->
        if Base.List.is_empty (SymbolTbl.qid_subst subst) then return var_decl
        else
          let+ var_type = reify_type (QualIdent.to_loc name) resolved in
          { var_decl with var_type }
    | _ ->
        Error.type_error (QualIdent.to_loc name)
          (Printf.sprintf "Expected var or val but found %s" (AstDef.Symbol.kind symbol))

  let reify_callable_decl (name, symbol, subst) =
    let open Syntax in
    let callable =
      match symbol with
      | AstDef.Module.CallDef callable -> callable
      | _ ->
          Error.type_error (QualIdent.to_loc name)
            (Printf.sprintf "Expected callable but found %s" (AstDef.Symbol.kind symbol))
    in
    if Base.List.is_empty (SymbolTbl.qid_subst subst) then return callable.call_decl
    else
      let call_def =
        match callable.call_def with
        | AstDef.Callable.FuncDef _ -> AstDef.Callable.FuncDef { func_body = None }
        | ProcDef _ as call_def -> call_def
      in
      let+ symbol =
        reify (name, AstDef.Module.CallDef { callable with call_def }, subst)
      in
      match symbol with
      | AstDef.Module.CallDef { call_decl; _ } -> call_decl
      | _ -> Error.internal_error (QualIdent.to_loc name) "Expected callable declaration"

  let orig_symbol (_name, symbol, _subst) = symbol
  let orig_qid (name, _symbol, _subst) = name
  let subst (_name, _symbol, subst) = SymbolTbl.qid_subst subst

  let extract (_name, symbol, subst) ~f =
    f (SymbolTbl.is_instance subst)
      (subst |> SymbolTbl.qid_subst |> QualIdent.requalify)
      symbol

  let extend_subst s (name, symbol, subst) = (name, symbol, SymbolTbl.extend_subst s subst)
  let is_instance (_, _, subst) = SymbolTbl.is_instance subst

  type t = QualIdent.t * AstDef.Module.symbol * SymbolTbl.subst

  let pr ppf (name, symbol, subst) =
    Stdlib.Format.fprintf ppf "%a -> %a [%a]" QualIdent.pr name AstDef.Symbol.pr symbol
      (Print.pr_list_comma (fun ppf (q, i_l) ->
           Stdlib.Format.fprintf ppf "%a -> %a" QualIdent.pr q
             (Print.pr_list_comma Ident.pr)
             i_l))
      subst
end

let resolve_and_find_candidates name : ((QualIdent.t * Symbol.t) list, 'a) t_ext =
  let open Syntax in
  let+ tbl = get_table in
  SymbolTbl.resolve_and_find_candidates name tbl
  |> Base.List.map ~f:(fun (alias, target, symbol, subst) ->
      (target, (alias, symbol, subst)))

(** Resolves [name] to its symbol. A [read_only] lookup, for one that only probes the
    table, does not count as a read of a local variable and has no relaxed fallback. *)
let resolve_and_find_opt ?(read_only = false) name :
    ((QualIdent.t * Symbol.t) option, 'a) t_ext =
  let open Syntax in
  let* tbl = get_table in

  match SymbolTbl.resolve_and_find ~read_only name tbl with
  | Some (alias_qual_ident, qual_ident, _, _)
    when SymbolTbl.is_poisoned qual_ident tbl
         || SymbolTbl.is_poisoned alias_qual_ident tbl ->
      (* Neither an instance nor an alias can expose a member that failed to check. *)
      Error.fail_with []
  | Some (alias_qual_ident, qual_ident, symbol, subst) ->
      let* () =
       fun s ->
        record_reference s ~name ~target:qual_ident symbol;
        (s, ())
      in
      return (Some (qual_ident, (alias_qual_ident, symbol, subst)))
  | None when read_only -> return None
  | None ->
      (* Last resort for a machine-free symbol's already-validated contract/body: a prior
       qualident substitution (e.g. a functor formal rewritten to its argument) can
       produce an absolute reference that no longer carries the instantiation context
       that made it legal, so the scope-relative guard above rejects it here even
       though it already resolved once. Only reached after that guard has failed, so
       it can't change the outcome for anything that resolves normally. *)
      let* relaxed = is_relaxed_lookup in
      if not relaxed then return None
      else
        let+ symbol = find_absolute name in
        Base.Option.map symbol ~f:(fun symbol ->
            (name, (name, symbol, (false, false, []))))

(** The names that [name] may resolve to, probed without counting as a read of a local
    variable. *)
let probe_candidates name : (QualIdent.t list, 'a) t_ext =
  let open Syntax in
  let+ tbl = get_table in
  SymbolTbl.resolve_candidates ~read_only:true name tbl
  |> Base.Option.value ~default:[]
  |> Base.List.map ~f:(fun (_, target, _) -> target)

(** Runs [m] in the scope that declares the symbol [name], for lookups relative to it. *)
let in_scope_of name (m : ('b, 'a) t_ext) : ('b, 'a) t_ext =
 fun s ->
  let tbl = s.state_table in
  let s', result = m { s with state_table = SymbolTbl.goto name tbl } in
  ( {
      s' with
      state_table =
        { s'.state_table with tbl_curr = tbl.tbl_curr; tbl_path = tbl.tbl_path };
    },
    result )

(** The sealed view of the instance with the fully qualified name [qual_ident], if it is
    one. *)
let find_sealed_view qual_ident : (SymbolTbl.sealed_view option, 'a) t_ext =
  let open Syntax in
  let+ tbl = get_table in
  Base.Map.find tbl.tbl_sealed qual_ident

let resolve_and_find name : (QualIdent.t * Symbol.t, 'a) t_ext =
  let open Syntax in
  let* resolved = resolve_and_find_opt name in
  let+ tbl = get_table in
  match resolved with
  | Some resolved -> resolved
  | None -> SymbolTbl.unknown_member_error (QualIdent.to_loc name) name tbl

let resolve name : (QualIdent.t, 'a) t_ext =
  let open Syntax in
  let+ qual_ident, _ = resolve_and_find name in
  (*Logs.debug (fun m ->
      m "Rewriter.resolve: name = %a; qual_ident = %a" QualIdent.pr name
        QualIdent.pr qual_ident);*)
  qual_ident

(** Like [resolve_and_find], but for the name of an interface; see
    [SymbolTbl.interface_scope]. *)
let resolve_and_find_interface ?own ~in_header name : (QualIdent.t * Symbol.t, 'a) t_ext =
 fun s ->
  let state_table =
    match SymbolTbl.interface_scope ?own ~in_header name s.state_table with
    | Some table -> table
    | None -> SymbolTbl.unknown_member_error (QualIdent.to_loc name) name s.state_table
  in
  let _, resolved = resolve_and_find name { s with state_table } in
  (s, resolved)

let resolve_opt name : (QualIdent.t option, 'a) t_ext =
  let open Syntax in
  let+ result = resolve_and_find_opt name in

  result |> Base.Option.map ~f:(fun (qual_ident, _) -> qual_ident)

(* See [SymbolTbl.find_import_target]. *)
let find_import_target name : (QualIdent.t option, 'a) t_ext =
  let open Syntax in
  let+ tbl = get_table in
  SymbolTbl.find_import_target name tbl

let find_import_targets name : (QualIdent.t list, 'a) t_ext =
  let open Syntax in
  let+ tbl = get_table in
  SymbolTbl.find_import_targets name tbl

let find name : (Symbol.t, 'a) t_ext =
  let open Syntax in
  let+ _, symbol = resolve_and_find name in
  symbol

let find_and_reify name : (AstDef.Module.symbol, 'a) t_ext =
  let open Syntax in
  let* symbol = find name in
  (*Logs.debug (fun m ->
      m "Rewriter.find_and_reify: symbol = %a" Symbol.pr symbol);*)
  Symbol.reify symbol

let find_and_reify_var name : (AstDef.Stmt.var_def, 'a) t_ext =
  let open Syntax in
  let+ symbol = find_and_reify name in
  match symbol with
  | VarDef var_def -> var_def
  | _ ->
      Error.type_error (QualIdent.to_loc name)
        (Printf.sprintf "Expected var or val but found %s" (AstDef.Symbol.kind symbol))

let find_and_reify_callable name : (AstDef.Callable.t, 'a) t_ext =
  let open Syntax in
  let+ symbol = find_and_reify name in
  match symbol with
  | CallDef call_def -> call_def
  | _ ->
      Error.type_error (QualIdent.to_loc name)
        (Printf.sprintf "Expected callable but found %s" (AstDef.Symbol.kind symbol))

let instantiate_func_body (decl : AstDef.Callable.call_decl) body args =
  match Base.List.zip decl.call_decl_formals args with
  | Unequal_lengths -> None
  | Ok parameters ->
      let substitutions =
        Base.List.fold parameters
          ~init:(Map.empty (module QualIdent))
          ~f:(fun map (parameter, arg) ->
            Map.set map
              ~key:(QualIdent.from_ident parameter.AstDef.Type.var_name)
              ~data:arg)
      in
      Some
        (AstDef.Expr.freshen_bound_vars (AstDef.Expr.alpha_renaming body substitutions))

(* Callers guard recursive expansion; contracts and extension checks stay visible. *)
let inline_func_body name args : (AstDef.expr option, 'a) t_ext =
  let open Syntax in
  let+ call = find_and_reify_callable name in
  match call with
  | {
   call_decl =
     {
       call_decl_kind = Func;
       call_decl_is_inline = true;
       call_decl_returns = [ _ ];
       call_decl_precond = [];
       call_decl_contract_ext = [];
       _;
     } as decl;
   call_def = FuncDef { func_body = Some body };
  } ->
      instantiate_func_body decl body args
  | _ -> None

let find_and_reify_field name : (AstDef.Module.field_def, 'a) t_ext =
  let open Syntax in
  let+ symbol = find_and_reify name in
  match symbol with
  | FieldDef field -> field
  | _ ->
      Error.type_error (QualIdent.to_loc name)
        (Printf.sprintf "Expected field but found %s" (AstDef.Symbol.kind symbol))

let find_and_reify_module name : (AstDef.Module.t, 'a) t_ext =
  let open Syntax in
  let+ symbol = find_and_reify name in
  match symbol with
  | ModDef m -> m
  | _ ->
      Error.type_error (QualIdent.to_loc name)
        (Printf.sprintf "Expected module or interface but found %s"
           (AstDef.Symbol.kind symbol))

(* A name that does not resolve is certainly not a local variable, so answer
   [false] rather than raising: it may be a member imported from an
   uninstantiated functor, which cannot resolve until the type checker solves the
   functor's parameters from the use site. A genuinely unbound identifier is
   still reported, just by the type checker rather than here. *)
let is_local qual_ident s =
  let s, resolved = resolve_opt qual_ident s in
  ( s,
    match resolved with
    | Some qual_ident -> Base.List.is_empty qual_ident.qual_path
    | None -> false )
