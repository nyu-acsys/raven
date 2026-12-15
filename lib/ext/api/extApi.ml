open Ast

(* These callback-bundle types are defined in Ast.Rewriter (alongside the [ext_hooks]
   type they populate) rather than here, because Rewriter's state needs to know their
   shape without depending on lib/ext. The aliases below keep this module's existing
   names -- and every extension's [type_check_*] signatures -- unchanged. *)

type type_check_type_expr_functs = Rewriter.type_check_type_expr_functs = {
  check_type_expr : type_expr -> type_expr Rewriter.t;
}
(** Set of functions of the type checker available for type checking `Type.type_ext` *)

type type_check_expr_functs = Rewriter.type_check_expr_functs = {
  set_checked_type : expr -> type_expr -> type_expr -> type_expr -> expr Rewriter.t;
  check_expr : expr -> type_expr -> expr Rewriter.t;
  type_mismatch_error : 'a. location -> type_expr -> type_expr -> 'a;
  expand_type_expr : type_expr -> (type_expr, unit) Rewriter.t_ext;
}
(** Set of functions of the type checker available for type checking `Expr.expr_ext` *)

type disambiguate_expr_functs = Rewriter.disambiguate_expr_functs = {
  disambiguate_expr : expr -> ProgUtils.DisambiguationTbl.t -> expr Rewriter.t;
}
(** Set of functions of the type checker available for disambiguating `Expr.expr_ext` *)

type type_check_stmt_functs = Rewriter.type_check_stmt_functs = {
  get_assign_lhs :
    is_init:bool ->
    ?is_ghost_cmd:bool ->
    qual_ident ->
    unit Rewriter.state ->
    unit Rewriter.state * (qual_ident * var_decl);
  expand_type_expr : type_expr -> (type_expr, unit) Rewriter.t_ext;
  disambiguate_and_check_expr :
    expr -> type_expr -> ProgUtils.DisambiguationTbl.t -> expr Rewriter.t;
  type_mismatch_error : 'a. location -> type_expr -> type_expr -> 'a;
  disam_tbl_add_var_decl :
    var_decl -> ProgUtils.DisambiguationTbl.t -> var_decl * ProgUtils.DisambiguationTbl.t;
  check_symbol : Module.symbol -> Module.symbol Rewriter.t;
  check_stmt :
    Callable.call_decl ->
    Stmt.t ->
    ProgUtils.DisambiguationTbl.t ->
    (Stmt.t * ProgUtils.DisambiguationTbl.t) Rewriter.t;
}
(** Set of functions of the type checker available for type checking `Stmt.stmt_ext` *)

(** The compilation unit an extension's library source is merged into: [Library_unit],
    which programs can use, or [Elaboration_unit] ([Predefs.elaboration_ident]), for
    modules only the extension itself instantiates. *)
type lib_unit = Library_unit | Elaboration_unit

(* Main Extension API *)
module type Ext = sig
  (* Config *)
  val lib_source : (lib_unit * (string * string)) option

  val library_roots : QualIdent.t list
  (** The library modules that this extension and the ones it builds on name themselves,
      which library pruning keeps even when a program does not mention them. *)

  (* AstDef *)
  val type_ext_to_name : Type.type_ext -> string
  val pr_type_ext : Type.pr_type_ext
  val expr_ext_to_string : Expr.expr_ext -> string

  val pr_expr_ext : Expr.pr_expr_ext
  (** Prints an application of an extension constructor to its arguments, as written. *)

  (* Contextually typed literals may have nonconstant operands. *)
  val expr_ext_is_literal : Expr.expr_ext -> bool

  (* Read-only compatibility check for a literal whose type is still unresolved. *)
  val expr_ext_literal_accepts_type : Expr.expr_ext -> Type.t -> bool Rewriter.t

  val pr_basic_stmt_ext :
    Stmt.ext_printers -> Stdlib.Format.formatter -> Stmt.stmt_ext -> expr list -> unit

  val pr_contract_ext :
    Stmt.ext_printers -> Stdlib.Format.formatter -> Stmt.contract_ext -> unit

  val field_ext_to_string : Module.field_ext -> string
  (** The modifier as written, e.g. [durable]. *)

  val call_modifier_to_string : Callable.call_modifier -> string
  (** The modifier as written before the callable's kind, e.g. [atomic]. *)

  val basic_stmt_ext_symbols : Stmt.stmt_ext -> QualIdentSet.t
  val basic_stmt_ext_local_vars_modified : Stmt.stmt_ext -> expr list -> ident list
  val basic_stmt_ext_fields_accessed : Stmt.stmt_ext -> expr list -> qual_ident list

  val pr_stmt_ext : Stmt.ext_printers -> Stdlib.Format.formatter -> Stmt.stmt_ext -> unit
  (** The [stmt_desc]-level sibling of the [pr_basic_stmt_ext]/[basic_stmt_ext_*] family
      above, for the self-contained [Stmt.StmtExt] extension point (statements that need a
      nested [Stmt.t] of their own -- see [Stmt.basic_stmt_desc.BasicStmtExt]'s doc
      comment). *)

  val stmt_ext_symbols : Stmt.stmt_ext -> QualIdentSet.t
  val stmt_ext_local_vars_modified : Stmt.stmt_ext -> ident list
  val stmt_ext_fields_accessed : Stmt.stmt_ext -> qual_ident list

  val stmt_ext_contents : Stmt.stmt_ext -> Stmt.spec list * Stmt.t list
  (** The specs and the nested statements this extension's statement carries, as written:
      for finding named assertions in the parsed program, such as
      [assert a: e with \{ ... \}], for an editor and [--only]. An extension that adds
      statements carrying either should answer for its own constructors and defer the rest
      to [Cont]; the base of the chain answers that there are none. *)

  val stmt_ext_atomicity : Stmt.stmt_ext -> Stmt.stmt_atomicity
  (** How much of the single atomic step allowed inside an open invariant or atomic update
      this extension's statement consumes -- see [Stmt.stmt_atomicity]. Every extension
      that adds statements should answer for its own constructors (both extension points
      come through here, [BasicStmtExt] and [StmtExt] alike) and defer the rest to [Cont].
      The base of the chain answers [NonAtomicStep], the conservative choice: an
      unclassified statement is rejected while an invariant or atomic update is open
      rather than being waved through as free. When none is open the answer is never
      consulted, so a construct that cannot appear there anyway need not implement this.

      Note this is the *logical* region -- an open invariant or atomic update -- not the
      syntactic [atomic { ... }] block, which makes its own body a single step and is
      handled in the core. *)

  val type_ext_is_recognized : Type.type_ext -> bool
  (** Whether *this extension itself* (not [Cont]) declares the given constructor -- not
      "does this chain recognize it" (that's what chaining to [Cont] in the wildcard case
      already gives every other hook here). Used solely so [lib/ext/ext.ml] can build a
      "did you mean `--extension X`" suggestion when the active chain's
      [type_check_*]/etc. hits its terminal [DefaultExt] case: it tries every *other*
      known `--extension` chain's [type_ext_is_recognized] & co. against the same value,
      and if exactly one recognizes it, names that flag in the error instead of a bare "no
      active extension recognizes this". Implement by matching only your own constructors
      (`true`) and deferring everything else to [Cont]. *)

  val expr_ext_is_recognized : Expr.expr_ext -> bool
  val stmt_ext_is_recognized : Stmt.stmt_ext -> bool
  val contract_ext_is_recognized : Stmt.contract_ext -> bool
  val field_ext_is_recognized : Module.field_ext -> bool
  val call_modifier_is_recognized : Callable.call_modifier -> bool

  (* Rewriter *)
  val expr_ext_rewrite_types :
    f:(type_expr -> type_expr Rewriter.t) -> Expr.expr_ext -> Expr.expr_ext Rewriter.t

  val basic_stmt_ext_rewrite_types :
    f:(type_expr -> type_expr Rewriter.t) -> Stmt.stmt_ext -> Stmt.stmt_ext Rewriter.t

  val stmt_ext_rewrite :
    f:(expr -> expr Rewriter.t) ->
    c:(Stmt.t -> Stmt.t Rewriter.t) ->
    Stmt.stmt_ext ->
    Stmt.stmt_ext Rewriter.t
  (** Generic substitution for the top-level [Stmt.StmtExt] extension point: applies [f]
      to every expression and [c] to every nested [Stmt.t] a [stmt_ext] value carries. *)

  val contract_ext_rewrite_exprs :
    f:(expr -> expr Rewriter.t) -> Stmt.contract_ext -> Stmt.contract_ext Rewriter.t
  (** Applies [f] to every expression a [contract_ext] value carries (e.g. each measure's
      [spec_form] for `decreases`). Used for generic substitution during things like
      module instantiation, the same reason [basic_stmt_ext_rewrite_types] exists for
      types -- core code needs to rewrite every expression in a callable's contract
      uniformly without knowing what a given [contract_ext] means. *)

  (* Typing *)

  val disambiguate_expr_ext :
    Expr.expr_ext ->
    expr list ->
    Expr.expr_attr ->
    ProgUtils.DisambiguationTbl.t ->
    disambiguate_expr_functs ->
    (Expr.expr_ext * expr list) Rewriter.t
  (** Called for every [Expr.ExprExt] node met by [StmtTyping]'s disambiguation pass,
      which alpha-renames a callable body's local variables to fresh names and rejects
      unbound ones. That pass runs *before* any type-checking, so an extension construct
      that binds variables of its own cannot make them visible from [type_check_expr] --
      by then the pass has already rejected the body's references to them as unbound.
      Implement this to push a [DisambiguationTbl] scope (via
      [ProgUtils.DisambiguationTbl.push]/[add]), recurse into the sub-expressions those
      binders scope over using [functs.disambiguate_expr], and return the freshly-renamed
      binders in your own tag -- so the names reaching [type_check_expr] are the ones the
      body now refers to. Constructs that bind nothing need not implement this at all:
      [DefaultExt]'s structural default (recurse into every sub-expression under the
      unchanged table, tag untouched) is already correct for them, and -- unlike the other
      [DefaultExt] cases -- is a real implementation rather than an "unrecognized
      construct" error. See [MatchExt]'s `match` arms for the binding case. *)

  val claim_expr :
    Expr.constr ->
    expr list ->
    Expr.expr_attr ->
    (Expr.expr_ext * expr list) option Rewriter.t
  (** Offered an indexing expression whose container has a type other than a map.
      Constructors include native lookups/updates and calls to [_[_]]/[_[_:=_]]. The
      operands the core needed to reject the node are already type-checked; the others are
      as parsed. An extension that takes responsibility for the node returns a constructor
      of its own together with its operands, which are then type-checked by its
      [type_check_expr], so that any further error comes from the extension. [None] leaves
      the node to ordinary overload resolution or the native core rule. *)

  val claim_location : expr -> (expr * qual_ident) option Rewriter.t
  (** Offered an expression that the core finds where it expects a field location [x.f] --
      the location argument of [own] or of a procedure's location parameter -- but that is
      not of that form, currently a map lookup whose map operand is not of map type. The
      operands the core needed to reject the expression are already type-checked. An
      extension that takes responsibility returns the reference and the field of the
      location the expression denotes, and the core continues as for that location. [None]
      leaves the expression to the core. *)

  val claim_basic_stmt :
    Stmt.basic_stmt_desc ->
    location ->
    ProgUtils.DisambiguationTbl.t ->
    type_check_stmt_functs ->
    (Stmt.stmt_ext * expr list) option Rewriter.t
  (** The statement-level counterpart of [claim_expr], offered an assignment whose
      right-hand side is a map lookup or update whose map operand is not of map type. This
      includes an indexed assignment [x[i] := v], which the parser turns into
      [x := x[i := v]]. Unlike for [claim_expr], the operands are as parsed, not yet
      disambiguated; the extension can type them with [disambiguate_and_check_expr] to
      decide. A claimed statement is type-checked by the extension's
      [type_check_basic_stmt]. *)

  val type_check_type_expr :
    Type.type_ext ->
    type_expr list ->
    Type.type_attr ->
    type_check_type_expr_functs ->
    type_expr Rewriter.t

  val type_check_expr :
    Expr.expr_ext ->
    expr list ->
    Expr.expr_attr ->
    type_expr ->
    type_check_expr_functs ->
    expr Rewriter.t

  val type_check_basic_stmt :
    Callable.call_decl ->
    Stmt.stmt_ext ->
    expr list ->
    location ->
    ProgUtils.DisambiguationTbl.t ->
    type_check_stmt_functs ->
    (Stmt.basic_stmt_desc * ProgUtils.DisambiguationTbl.t) Rewriter.t

  val type_check_stmt_ext :
    Callable.call_decl ->
    Stmt.stmt_ext ->
    location ->
    ProgUtils.DisambiguationTbl.t ->
    type_check_stmt_functs ->
    (Stmt.stmt_desc * ProgUtils.DisambiguationTbl.t) Rewriter.t
  (** The [stmt_desc]-level sibling of [type_check_basic_stmt], for the self-contained
      [Stmt.StmtExt] extension point. Returns a whole [Stmt.stmt_desc] (typically another
      [StmtExt], left for [rewrite_stmt_ext] to lower once type-checking has run -- e.g. a
      purity check on an asserted fact) rather than a [basic_stmt_desc], since it isn't
      constrained to stay "basic". *)

  val type_check_contract_ext :
    Callable.call_decl ->
    Stmt.contract_ext ->
    location ->
    ProgUtils.DisambiguationTbl.t ->
    type_check_stmt_functs ->
    Stmt.contract_ext Rewriter.t
  (** Type-checks one entry of a [call_decl_contract_ext]/[loop_contract_ext] list against
      the declaring callable's/loop's formals (given via [call_decl] -- for a loop this is
      the [call_decl] of the tail-recursive procedure the loop is about to be rewritten
      into, since loop contracts are type-checked before that rewrite runs but share the
      same formal-scope shape). Takes and returns a whole [contract_ext] value. *)

  val type_check_field_ext :
    Module.field_def -> Module.field_ext -> Module.field_ext Rewriter.t
  (** Checks a modifier an extension defines for a field declaration. The base of the
      chain rejects every modifier, suggesting the extension that defines it. *)

  val type_check_call_modifier :
    Callable.call_decl -> Callable.call_modifier -> Callable.call_modifier Rewriter.t
  (** Checks a modifier of a callable declaration. The base of the chain accepts [atomic]
      and rejects every other modifier, suggesting the extension that defines it. *)

  val check_contract_ext_group_compatible : Callable.call_decl list -> unit Rewriter.t
  (** Called once for every group of mutually-recursive callables (a strongly-connected
      component of the call graph with more than one member) found in a module, given
      every member's [call_decl]. [type_check_contract_ext] above only ever sees one
      callable at a time, so it can't check a property that has to hold *across* a group
      -- e.g. [DecreasesExt] uses this to require that if any member of the group has a
      `decreases` clause, every member does (an unguarded edge in the cycle would mean the
      cycle's termination isn't actually proved) and that all members' clauses share the
      same lexicographic shape, raising a located [Util.Error] otherwise. Singleton groups
      (including self-recursive ones) are never passed to this hook -- a lone callable's
      own clause is already fully checked by [type_check_contract_ext]. Default (no active
      contract extension, or a group none of them care about) is to do nothing. *)

  (* Rewrites *)
  val rewrite_type_ext :
    Ast.Type.type_ext -> type_expr list -> location -> type_expr Rewriter.t

  val normalize_contract_expr_ext :
    Expr.expr_ext -> expr list -> Expr.expr_attr -> expr option Rewriter.t
  (** Eliminates binding syntax before contract comparison, substitution, and
      free-variable analysis without elaborating resources. *)

  val rewrite_expr_ext : Expr.expr_ext -> expr list -> Expr.expr_attr -> expr Rewriter.t
  val rewrite_basic_stmt_ext : Stmt.stmt_ext -> expr list -> location -> Stmt.t Rewriter.t

  val rewrite_stmt_ext : Stmt.stmt_ext -> location -> Stmt.t Rewriter.t
  (** The [stmt_desc]-level sibling of [rewrite_basic_stmt_ext], for the self-contained
      [Stmt.StmtExt] extension point. *)

  val rewrite_module :
    same_scc:(qual_ident -> qual_ident -> bool) -> Module.t -> Module.t Rewriter.t
  (** Rewrites a typed module after loop desugaring and call-graph SCC checks, before
      recursive-call instrumentation. Must preserve the call graph and recursive groups.
      The default is the identity. *)

  val rewrite_contract_ext_call :
    Callable.call_decl ->
    Callable.call_decl ->
    bool ->
    expr list ->
    location ->
    Stmt.t list Rewriter.t
  (** Called once for every call site found in a [Proc]/[Lemma] body whose *callee* has a
      non-empty [call_decl_contract_ext] (or, for [Func]s, at the point
      [rewrite_add_func_contract_lemmas] emits a call to a companion auto-lemma, for every
      eligible-func call) where [caller_call_decl] and [callee_call_decl] denote the
      calling and called callable's declarations, the [bool] says whether caller and
      callee lie in the same strongly-connected component of the module's call graph
      (always [true] for a literal self-call; also [true] for any two callables that are
      mutually recursive with each other, even through intermediate calls -- computed once
      per module from the whole call graph, see
      [lib/frontend/elaboration/elaboration.ml]), and [call_args] are the actual arguments
      of that call. Omitted implicit arguments on recursive calls are bound against the
      callee's preconditions before this hook, and included in [call_args]. Returns
      statements (typically an assert) to insert immediately before the call. This is
      *not* restricted to recursive calls -- caller and callee may be entirely unrelated
      callables, and the [bool] is [false] for such a call; it's up to the extension to
      decide, from [caller_call_decl]/[callee_call_decl]/the [bool], whether and how
      they're related (e.g. [DecreasesExt] only acts when the [bool] is [true], i.e. for
      calls within a recursive group, self- or mutually-recursive alike -- but a different
      contract extension might care about every call to a given callable regardless of
      recursion). Core code invokes this uniformly for every candidate call site -- it
      does not know what [call_decl_contract_ext] means, only that some extension may want
      to instrument the call; the default (no active contract extension) is to return no
      extra statements. *)

  val rewrite_callable_entry : Callable.call_decl -> Stmt.t list Rewriter.t
  (** Called once for every [Proc]/[Lemma] callable, before any of its statements are
      visited by [rewrite_contract_ext_call] above (or by anything else). Returns
      statements to prepend at the very top of the callable's body. Not tied to
      [contract_ext] at all -- any extension can use this for whatever per-callable body
      setup it needs, e.g. introducing (via [Rewriter.introduce_symbol]) and initializing
      ghost locals sized/typed however that specific callable requires. [DecreasesExt]
      uses it to snapshot a `decreases` measure's entry-time value, needed because the
      measure may itself be reassigned by the body before a recursive call is reached (see
      docs/ext/README.md, "Rewrites"). This is also the general replacement for what a
      fixed-size, uniformly-added-to-every-callable pool of scratch locals would otherwise
      be used for: unlike such a pool, what gets introduced here can vary per callable (in
      count, in type, in name) and costs nothing for callables that don't need it. Default
      (no active extension using this hook) is to prepend nothing. *)

  val rewrite_contract_ext_loop_transfer :
    subst:(expr -> expr) -> Stmt.contract_ext -> Stmt.contract_ext
  (** Called by [rewrite_loops] for every entry of a loop's [loop_contract_ext] as it
      transfers that entry onto the synthesized tail-recursive procedure's
      [call_decl_contract_ext]. [subst] is the same substitution [rewrite_loops] applies
      to [loop_contract] (loop-local variables -> the synthesized procedure's fresh
      formals); an extension applies it to whatever expressions its value carries, and may
      also swap in loop-specific wording (e.g. via a payload that reuses [Stmt.spec]'s
      [spec_error], the same mechanism [rewrite_stmt_error_msg]'s [Loop] case already uses
      for invariants) -- capturing the original location before calling [subst], not
      after, since substituting a bare-identifier expression replaces the whole node. Pure
      and total: default (no active contract extension, or a tag the extension doesn't
      recognize) is the identity. *)

  val rewrite_structured_module : Module.t -> Module.t Rewriter.t
  (** Rewrites a typed module before elaboration turns its loops into procedures, for
      rewrites of structured control flow: statements added to a loop's body move with it
      into the loop's procedure, and the variables they use become its parameters. Runs
      before [rewrite_module]. The default is the identity. *)

  val lib_sources : (lib_unit * (string * string)) list
end

(** Whether [constr] is a lookup [_[_]] offered to [claim_expr]. *)
let is_lookup_constr = function
  | Expr.MapLookUp -> true
  | Expr.Var name ->
      QualIdent.is_local name
      && String.equal (Ident.name (QualIdent.unqualify name)) "_[_]"
  | _ -> false

(** Whether [constr] is an update [_[_:=_]] offered to [claim_expr]. *)
let is_update_constr = function
  | Expr.MapUpdate -> true
  | Expr.Var name ->
      QualIdent.is_local name
      && String.equal (Ident.name (QualIdent.unqualify name)) "_[_:=_]"
  | _ -> false

(** Combines an extension's own answer to [claim_expr] or [claim_basic_stmt] with that of
    its continuation [cont], reporting a construct that both claim. *)
let combine_claims (loc : location) (own : 'a option) (cont : 'a option Rewriter.t) :
    'a option Rewriter.t =
  let open Rewriter.Syntax in
  let+ cont = cont in
  match (own, cont) with
  | Some _, Some _ ->
      Util.Error.error loc "This construct is claimed by more than one active extension"
  | Some claim, None | None, Some claim -> Some claim
  | None, None -> None
