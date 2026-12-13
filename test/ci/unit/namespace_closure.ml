open Base
open Raven
open Ast
module Closure = Frontend.NamespaceClosure
module Inference = Frontend.NamespaceInference

let id name = Ident.make Util.Loc.dummy name 0
let qi names = QualIdent.from_list (Predefs.prog_ident :: List.map names ~f:id)
let own names = Callable.MaskHead.Invariant (qi names)

let parse ?(root = Predefs.prog_ident) ?(tbl = SymbolTbl.create ()) ?(free = false)
    ?ext_hooks source =
  let diagnostics = Util.Diagnostics.create () in
  let lexbuf = Lexing.from_string source in
  Frontend.Lexer.set_file_name lexbuf "namespace_closure.rav";
  let _, parsed =
    Driver.parse_cu ~diagnostics ~includes:(Driver.create_includes ()) "." root lexbuf
  in
  let parsed = if free then Module.set_unit_free parsed else parsed in
  let tbl = SymbolTbl.add_symbol ~diagnostics (Module.ModDef parsed) tbl in
  let tbl, typed = Frontend.Typing.check_module ?ext_hooks ~tbl ~diagnostics parsed in
  (diagnostics, tbl, typed)

let has_separation requirements left right =
  let matches mask head = Callable.mask_equal mask [ (head, []) ] in
  List.exists requirements ~f:(fun requirement ->
      (matches requirement.NamespaceContract.left left && matches requirement.right right)
      || (matches requirement.left right && matches requirement.right left))

let module_summary contract =
  match NamespaceContract.view contract with
  | NamespaceContract.Module summary -> summary
  | Functor _ | Requalified _ -> assert false

let child summary name =
  List.Assoc.find_exn summary.NamespaceContract.modules (id name) ~equal:Ident.equal

let call summary name =
  List.Assoc.find_exn summary.NamespaceContract.callables (id name) ~equal:Ident.equal

let contract program = Option.value_exn program.Module.mod_decl.mod_decl_mask_contract

let cyclic_source =
  "interface S { inv i(x: Int) inv j(x: Int) }\n\
   module F[P: S] {\n\
   lemma first(ghost x: Int) requires P.i(x) && P.j(x) { second(x); }\n\
   lemma second(ghost x: Int) requires P.i(x) && P.j(x) {\n\
   unfold P.i(x); unfold P.j(x); fold P.j(x); fold P.i(x); first(x); } }"

let test_cycle_and_freeze () =
  let _, tbl, typed = parse cyclic_source in
  let tbl, collected = Rewriter.eval (Closure.collect typed) tbl in
  let bodies =
    Map.map collected.analyses ~f:(fun analysis ->
        analysis.Frontend.AtomicityAnalysis.callable)
  in
  let count = Map.length collected.analyses in
  let tbl, closed = Rewriter.eval (Closure.close collected) tbl in
  assert (Map.length collected.analyses = count);
  assert (
    Map.equal phys_equal bodies
      (Map.map collected.analyses ~f:(fun analysis ->
           analysis.Frontend.AtomicityAnalysis.callable)));
  List.iter [ "first"; "second" ] ~f:(fun name ->
      let summary = Option.value_exn (Inference.callable closed (qi [ "F"; name ])) in
      assert (
        has_separation summary.separation (own [ "F"; "P"; "i" ]) (own [ "F"; "P"; "j" ])));
  let _, frozen = Rewriter.eval (Closure.freeze closed collected.program) tbl in
  let root = module_summary (contract frozen) in
  assert (List.is_empty root.separation);
  match NamespaceContract.view (child root "F") with
  | Module _ | Requalified _ -> assert false
  | Functor summary ->
      assert (List.length summary.parameters = 1);
      let parameter = module_summary (snd (List.hd_exn summary.parameters)) in
      assert (List.length parameter.namespaces = 2);
      let result = module_summary summary.result in
      List.iter [ "first"; "second" ] ~f:(fun name ->
          assert (
            has_separation (call result name).separation
              (own [ "F"; "P"; "i" ])
              (own [ "F"; "P"; "j" ])))

let test_instantiated_callee () =
  let source =
    cyclic_source
    ^ "\n\
       inv left(x: Int) { true } inv right(x: Int) { true }\n\
       module Actual: S { inv i(x: Int) = left inv j(x: Int) = right }\n\
       module Instance = F[Actual]\n\
       lemma use(ghost x: Int) requires left(x) && right(x) { Instance.first(x); }"
  in
  let _, tbl, typed = parse source in
  let _, frozen = Rewriter.eval (Closure.elaborate typed) tbl in
  let summary = call (module_summary (contract frozen)) "use" in
  assert (has_separation summary.separation (own [ "left" ]) (own [ "right" ]))

let test_reflexive_instantiation () =
  let source =
    cyclic_source
    ^ "\n\
       inv leaf(x: Int) { true }\n\
       module Actual: S { inv i(x: Int) = leaf inv j(x: Int) = leaf }\n\
       module Instance = F[Actual]\n\
       lemma use(ghost x: Int) requires leaf(x) { Instance.first(x); }"
  in
  let _, tbl, typed = parse source in
  let _, frozen = Rewriter.eval (Closure.elaborate typed) tbl in
  let summary = call (module_summary (contract frozen)) "use" in
  assert (has_separation summary.separation (own [ "leaf" ]) (own [ "leaf" ]))

let test_nested_and_unit_signatures () =
  let _, tbl, typed =
    parse
      "module Outer { module Inner { inv i() { true } lemma use() {} } } module \
       Factory() { lemma make() {} }"
  in
  let _, frozen = Rewriter.eval (Closure.elaborate typed) tbl in
  let root = module_summary (contract frozen) in
  let inner = module_summary (child (module_summary (child root "Outer")) "Inner") in
  assert (List.length inner.namespaces = 1);
  ignore (call inner "use" : NamespaceContract.callable_summary);
  match NamespaceContract.view (child root "Factory") with
  | Module _ | Requalified _ -> assert false
  | Functor summary ->
      assert (List.is_empty summary.parameters);
      ignore
        (call (module_summary summary.result) "make" : NamespaceContract.callable_summary)

let test_prior_compilation_unit () =
  let _, tbl, library =
    parse ~root:(id "Previous")
      "inv leaf(x: Int) { true } pred wrapper(x: Int) { leaf(x) } lemma helper(ghost x: \
       Int) requires wrapper(x) {}"
  in
  let tbl, _ = Rewriter.eval (Closure.elaborate library) tbl in
  let _, tbl, typed =
    parse ~tbl
      "lemma use(ghost x: Int) requires Previous.wrapper(x) { Previous.helper(x); }"
  in
  let _, frozen = Rewriter.eval (Closure.elaborate typed) tbl in
  let use = call (module_summary (contract frozen)) "use" in
  let previous_leaf = QualIdent.from_list [ id "Previous"; id "leaf" ] in
  assert (
    List.exists use.requires ~f:(fun (head, _) ->
        QualIdent.equal (Callable.mask_head_name head) previous_leaf));
  assert (
    not
      (List.exists use.requires ~f:(fun (head, _) ->
           QualIdent.equal
             (Callable.mask_head_name head)
             (QualIdent.from_list [ id "Previous"; id "wrapper" ]))))

let test_imported_ancestry_reference () =
  let namespace : NamespaceContract.namespace_decl =
    {
      name = qi [ "hidden" ];
      formals = [];
      definition = Abstract;
      alias = None;
      ancestry =
        Declared
          {
            ancestry_kind = Parent;
            ancestry_target = qi [ "root" ];
            ancestry_args = [];
            ancestry_loc = Util.Loc.dummy;
          };
    }
  in
  let inner =
    NamespaceContract.Module
      { namespaces = [ namespace ]; callables = []; modules = []; separation = [] }
  in
  let outer =
    NamespaceContract.Module
      {
        namespaces = [];
        callables = [];
        modules = [ (id "Hidden", NamespaceContract.reference inner) ];
        separation = [];
      }
  in
  let imported =
    Module.ModDef
      {
        mod_decl =
          {
            Module.empty_decl with
            mod_decl_name = id "Imported";
            mod_decl_mask_contract = Some (NamespaceContract.reference outer);
          };
        mod_def = [];
      }
  in
  let table =
    SymbolTbl.add_symbol ~diagnostics:(Util.Diagnostics.create ()) imported
      (SymbolTbl.create ())
  in
  let _, (namespaces, _) = Rewriter.eval (Closure.imported_summaries ()) table in
  let imported = Map.find_exn namespaces namespace.name in
  assert (NamespaceContract.equal_ancestry imported.ancestry namespace.ancestry)

let test_prior_instantiated_compilation_unit () =
  let _, tbl, library =
    parse ~root:(id "Previous")
      "interface S { inv i(x: Int) }\n\
       module F[P: S] { pred wrapper(x: Int) { P.i(x) }\n\
       lemma helper(ghost x: Int) requires wrapper(x) {} }\n\
       inv leaf(x: Int) { true }\n\
       module Actual: S { inv i(x: Int) = leaf }\n\
       module Instance = F[Actual]"
  in
  let tbl, _ = Rewriter.eval (Closure.elaborate library) tbl in
  let _, tbl, typed =
    parse ~tbl
      "lemma use(ghost x: Int) requires Previous.Instance.wrapper(x) { \
       Previous.Instance.helper(x); }"
  in
  let _, frozen = Rewriter.eval (Closure.elaborate typed) tbl in
  let use = call (module_summary (contract frozen)) "use" in
  let previous_leaf = QualIdent.from_list [ id "Previous"; id "leaf" ] in
  match use.requires with
  | [ (Callable.MaskHead.Invariant name, [ _ ]) ] ->
      assert (QualIdent.equal name previous_leaf)
  | _ -> assert false

let rec assertions statement =
  match statement.Stmt.stmt_desc with
  | Basic (Spec (Assert, spec)) -> [ spec.spec_form ]
  | Block block -> List.concat_map block.block_body ~f:assertions
  | Cond branch -> assertions branch.cond_then @ assertions branch.cond_else
  | Loop loop -> assertions loop.loop_prebody @ assertions loop.loop_postbody
  | Basic _ | StmtExt _ -> []

let test_prior_exact_grant_compilation_unit () =
  let _, tbl, library =
    parse ~root:(id "Previous")
      "inv root(x: Int) { child(x) }\n\
       inv child(x: Int) within root(x) { true }\n\
       lemma wrap(ghost x: Int)\n\
       requires child(x) ensures root(x) opens {} { fold root(x); }"
  in
  let tbl, frozen = Rewriter.eval (Closure.elaborate library) tbl in
  let wrap = call (module_summary (contract frozen)) "wrap" in
  let previous_root = QualIdent.from_list [ id "Previous"; id "root" ] in
  let entry =
    Callable.invariant_mask_entry previous_root
      [ Expr.from_var_decl (List.hd_exn wrap.formals) ]
  in
  let contains mask =
    List.exists mask ~f:(fun candidate -> Callable.mask_equal [ candidate ] [ entry ])
  in
  assert (contains wrap.exact_grants);
  assert (not (contains wrap.grants));
  let _, tbl, typed =
    parse ~tbl
      "lemma use(ghost x: Int) requires Previous.child(x) opens {} {\n\
       Previous.wrap(x); unfold Previous.root(x); fold Previous.root(x); }"
  in
  let _, frozen = Rewriter.eval (Closure.elaborate typed) tbl in
  let use = call (module_summary (contract frozen)) "use" in
  assert (List.is_empty use.requires)

let test_prior_latent_au_dependency () =
  let _, tbl, library =
    parse ~root:(id "Previous")
      "inv root(x: Int) { true }\n\
       inv child(x: Int) within root(x) { true }\n\
       free proc host(x: Int)\n\
       atomic requires child(x) atomic ensures child(x) opens child(x)\n\
       pred stored(token: AtomicToken<host>, x: Int) { au<host>(token, x) }\n\
       lemma step(ghost x: Int) requires root(x) ensures root(x) opens root(x) {\n\
       unfold root(x); fold root(x); }"
  in
  let tbl, frozen = Rewriter.eval (Closure.elaborate library) tbl in
  let summary = module_summary (contract frozen) in
  let previous name = QualIdent.from_list [ id "Previous"; id name ] in
  let stored =
    List.find_exn summary.namespaces ~f:(fun declaration ->
        QualIdent.equal declaration.NamespaceContract.name (previous "stored"))
  in
  (* The token exposes what [host]'s atomic precondition may contain. *)
  begin match stored.definition with
  | Defined body ->
      assert (
        List.exists body ~f:(fun (head, _) ->
            Callable.equal_mask_head head (Invariant (previous "child"))))
  | Abstract | Bounded _ -> assert false
  end;
  let _, tbl, typed =
    parse ~tbl
      "lemma bad(token: AtomicToken<Previous.host>, ghost x: Int)\n\
       requires Previous.stored(token, x) ensures Previous.stored(token, x) opens {} {\n\
       unfold Previous.stored(token, x); fold Previous.root(x); Previous.step(x);\n\
       openAU(token, x); unfold Previous.child(x); fold Previous.child(x);\n\
       abortAU(token, x); fold Previous.stored(token, x); }"
  in
  let validate =
    let open Rewriter.Syntax in
    let* collected = Closure.collect typed in
    let* draft = Closure.close collected in
    let* frozen = Closure.freeze draft collected.program in
    Frontend.NamespaceRealization.validate ~draft frozen
  in
  match Rewriter.eval validate tbl with
  | _ -> assert false
  | exception Util.Error.Msg errors ->
      (* The fresh root overlaps what the token exposes, so it gives no authority. *)
      assert (
        List.exists errors ~f:(function
          | Util.Error.Type, _, message ->
              String.is_substring message
                ~substring:"Opening this atomic update requires input authority"
          | _ -> false))

let test_imported_namespace_merge_aligns_formals () =
  let open NamespaceContract in
  let x = Type.mk_var_decl ~loc:Util.Loc.dummy (id "x") Type.int in
  let y = Type.mk_var_decl ~loc:Util.Loc.dummy (id "y") Type.int in
  let declaration ?(ancestry = Root) formal definition : namespace_decl =
    { name = qi [ "shared" ]; formals = [ formal ]; definition; ancestry; alias = None }
  in
  let left = (own [ "left" ], [ Expr.from_var_decl x ]) in
  let right_with_y = (own [ "right" ], [ Expr.from_var_decl y ]) in
  let right_with_x = (own [ "right" ], [ Expr.from_var_decl x ]) in
  let defined = declaration x (Defined [ left ]) in
  let other_defined = declaration y (Defined [ right_with_y ]) in
  let abstract = declaration x Abstract in
  let expect merged entries =
    match merged.NamespaceContract.definition with
    | Defined body -> assert (Callable.mask_equal body entries)
    | Abstract | Bounded _ -> assert false
  in
  expect
    (NamespaceContract.merge_declarations defined other_defined)
    [ left; right_with_x ];
  expect (NamespaceContract.merge_declarations defined (declaration y Abstract)) [ left ];
  expect (NamespaceContract.merge_declarations abstract other_defined) [ right_with_x ];
  let parent formal =
    NamespaceContract.Declared
      {
        ancestry_kind = Within;
        ancestry_target = qi [ "outer" ];
        ancestry_args = [ Expr.from_var_decl formal ];
        ancestry_loc = Util.Loc.dummy;
      }
  in
  let left = { defined with ancestry = parent x } in
  let right = { other_defined with ancestry = parent y } in
  let merged = NamespaceContract.merge_declarations left right in
  assert (compare_ancestry merged.ancestry left.ancestry = 0);
  match NamespaceContract.merge_declarations left other_defined with
  | _ -> assert false
  | exception Util.Error.Msg [ (Util.Error.Internal, _, message) ] ->
      assert (String.is_substring message ~substring:"conflicting ancestry")

let test_imported_namespace_identity_metadata () =
  let open NamespaceContract in
  let declaration : namespace_decl =
    {
      name = qi [ "exported" ];
      formals = [];
      definition = Abstract;
      ancestry = Root;
      alias = Some (qi [ "target" ]);
    }
  in
  let different = { declaration with alias = Some (qi [ "other" ]) } in
  match NamespaceContract.merge_declarations declaration different with
  | _ -> assert false
  | exception Util.Error.Msg [ (Util.Error.Internal, _, message) ] ->
      assert (String.is_substring message ~substring:"conflicting aliases")

let test_imported_projection_preserves_concrete_namespace () =
  let _, tbl, library =
    parse ~root:(id "Previous")
      "interface S { pred p(x: Int) }\n\
       module F[P: S] { lemma relay(ghost x: Int) requires P.p(x) opens P.p(x) {} }\n\
       module Actual: S { pred p(x: Int) { true } }\n\
       module Instance = F[Actual]"
  in
  let tbl, _ = Rewriter.eval (Closure.elaborate library) tbl in
  let _, tbl, program =
    parse ~tbl "lemma use(ghost x: Int) { Previous.Instance.relay(x); }"
  in
  let _, collected = Rewriter.eval (Closure.collect program) tbl in
  let actual_p = QualIdent.from_list [ id "Previous"; id "Actual"; id "p" ] in
  begin match
    (Map.find_exn collected.draft.namespaces actual_p).NamespaceContract.definition
  with
  | Defined [] -> ()
  | Abstract | Bounded _ | Defined _ -> assert false
  end;
  let use = Map.find_exn collected.analyses (qi [ "use" ]) in
  let body =
    match use.callable.call_def with
    | ProcDef { proc_body = Some body } -> body
    | FuncDef _ | ProcDef { proc_body = None } -> assert false
  in
  assert (List.is_empty (assertions body))

let test_module_binding_signatures () =
  let _, tbl, typed =
    parse
      "module Original { inv i() { true } lemma use() {} }\n\
       module Alias = Original\n\
       module Factory() { inv j() { true } lemma make() {} }\n\
       module Created = Factory()\n\
       module FactoryAlias = Factory"
  in
  let _, frozen = Rewriter.eval (Closure.elaborate typed) tbl in
  let root = module_summary (contract frozen) in
  let alias = module_summary (child root "Alias") in
  assert (List.length alias.namespaces = 1);
  ignore (call alias "use" : NamespaceContract.callable_summary);
  let created = module_summary (child root "Created") in
  assert (List.length created.namespaces = 1);
  ignore (call created "make" : NamespaceContract.callable_summary);
  match NamespaceContract.view (child root "FactoryAlias") with
  | NamespaceContract.Module _ | Requalified _ -> assert false
  | Functor summary ->
      assert (List.is_empty summary.parameters);
      ignore
        (call (module_summary summary.result) "make" : NamespaceContract.callable_summary)

let test_aliases_exposed_by_imported_equations () =
  let _, tbl, library =
    parse ~root:(id "Previous")
      "interface S { inv i(x: Int) }\n\
       module F[P: S] { pred wrapper(x: Int) { P.i(x) } }\n\
       inv leaf(x: Int) { true }\n\
       module Actual: S { inv i(x: Int) = leaf }\n\
       module Instance = F[Actual]\n\
       interface Predicate { pred p(x: Int) }\n\
       module Wrapped: Predicate { pred p(x: Int) { Instance.wrapper(x) } }\n\
       module G[P: Predicate] { lemma helper(ghost x: Int) requires P.p(x) opens P.p(x) \
       {} }\n\
       module Action = G[Wrapped]"
  in
  let tbl, _ = Rewriter.eval (Closure.elaborate library) tbl in
  let _, tbl, program =
    parse ~tbl
      "lemma use(ghost x: Int) requires Previous.Wrapped.p(x) { \
       Previous.Action.helper(x); }"
  in
  let _, collected = Rewriter.eval (Closure.collect program) tbl in
  let use = Map.find_exn collected.analyses (qi [ "use" ]) in
  let body =
    match use.callable.call_def with
    | ProcDef { proc_body = Some body } -> body
    | FuncDef _ | ProcDef { proc_body = None } -> assert false
  in
  assert (List.is_empty (assertions body))

let test_realization_preserves_bodies () =
  let _, tbl, typed = parse cyclic_source in
  let tbl, collected = Rewriter.eval (Closure.collect typed) tbl in
  let tbl, draft = Rewriter.eval (Closure.close collected) tbl in
  let tbl, frozen = Rewriter.eval (Closure.freeze draft collected.program) tbl in
  let bodies program =
    let rec gather owner program bodies =
      List.fold program.Module.mod_def ~init:bodies ~f:(fun bodies -> function
        | Module.SymbolDef (CallDef call) ->
            Map.set bodies
              ~key:(QualIdent.append owner call.call_decl.call_decl_name)
              ~data:call.call_def
        | SymbolDef (ModDef child) ->
            gather (QualIdent.append owner child.mod_decl.mod_decl_name) child bodies
        | SymbolDef
            ( ModInst _ | TypeDef _ | VarDef _ | FieldDef _ | MaskDef _ | ConstrDef _
            | DestrDef _ )
        | Import _ ->
            bodies)
    in
    gather
      (QualIdent.from_ident program.Module.mod_decl.mod_decl_name)
      program
      (Map.empty (module QualIdent))
  in
  let before = bodies frozen in
  let _, (validated, _) =
    Rewriter.eval (Frontend.NamespaceRealization.validate ~draft frozen) tbl
  in
  assert (Map.equal phys_equal before (bodies validated))

let test_conditional_interface_requirements () =
  let _, tbl, typed =
    parse
      "interface Conditional { inv cell(x: Int) pred resource(x: Int) lemma helper(ghost \
       x: Int) requires resource(x) opens resource(x) {} lemma use(ghost x: Int) \
       requires cell(x) && resource(x) opens cell(x), resource(x) { unfold cell(x); \
       helper(x); fold cell(x); } }"
  in
  let tbl, collected = Rewriter.eval (Closure.collect typed) tbl in
  let tbl, draft = Rewriter.eval (Closure.close collected) tbl in
  let tbl, frozen = Rewriter.eval (Closure.freeze draft collected.program) tbl in
  let root = module_summary (contract frozen) in
  assert (List.is_empty root.separation);
  let conditional = module_summary (child root "Conditional") in
  assert (not (List.is_empty conditional.separation));
  ignore
    (Rewriter.eval (Frontend.NamespaceRealization.validate ~draft frozen) tbl
      : SymbolTbl.t * (Module.t * Frontend.NamespaceRealization.obligation list))

let test_standard_library_headers () =
  let ext_hooks = Ext.to_ext_hooks (Ext.module_map Ext.DefaultExt) in
  let source = String.concat ~sep:"\n" (List.map Library.library_sources ~f:snd) in
  let diagnostics, tbl, typed =
    parse ~root:Predefs.lib_ident ~free:true ~ext_hooks source
  in
  let _, frozen =
    Frontend.Elaboration.elaborate_module ~ext_hooks ~tbl ~diagnostics typed
  in
  ignore (module_summary (contract frozen) : NamespaceContract.module_summary)

let test_forward_header_dependency () =
  let _, tbl, typed = parse "module F[P: S] {} interface S {}" in
  let _, frozen = Rewriter.eval (Closure.elaborate typed) tbl in
  let root = module_summary (contract frozen) in
  match NamespaceContract.view (child root "F") with
  | Module _ | Requalified _ -> assert false
  | Functor summary -> assert (List.length summary.parameters = 1)

let test_formal_nested_member () =
  let _, tbl, typed =
    parse
      "interface Element { inv value() } interface Container { module E : Element } \
       module Make[E: Element] : Container {}"
  in
  let tbl, collected = Rewriter.eval (Closure.collect typed) tbl in
  let tbl, draft = Rewriter.eval (Closure.close collected) tbl in
  let tbl, frozen = Rewriter.eval (Closure.freeze draft collected.program) tbl in
  let root = module_summary (contract frozen) in
  let result =
    match NamespaceContract.view (child root "Make") with
    | Module _ | Requalified _ -> assert false
    | Functor summary -> module_summary summary.result
  in
  let element = module_summary (child result "E") in
  assert (List.length element.namespaces = 1);
  ignore (Rewriter.eval (Frontend.NamespaceRealization.validate ~draft frozen) tbl)

let shared_instance_diamond_size level =
  let layers =
    List.init (level + 1) ~f:(fun index ->
        if index = 0 then "module Layer0[P: Regions] { inv cell() { P.cell() } }"
        else
          Printf.sprintf
            "module Layer%d[P: Regions] { module Left = Layer%d[P] module Right = \
             Layer%d[P] }"
            index (index - 1) (index - 1))
  in
  let source =
    String.concat ~sep:"\n"
      ([ "interface Regions { inv cell() }" ]
      @ layers
      @ [
          "module Actual: Regions { inv cell() { true } }";
          Printf.sprintf "module Instance = Layer%d[Actual]" level;
        ])
  in
  let _, tbl, typed = parse source in
  let _, frozen = Rewriter.eval (Closure.elaborate typed) tbl in
  let rec visit seen contract =
    if List.mem seen contract ~equal:phys_equal then seen
    else begin
      assert (List.length seen < 10000);
      let seen = contract :: seen in
      match contract with
      | NamespaceContract.Module summary ->
          List.fold summary.modules ~init:seen ~f:(fun seen (_, contract) ->
              visit seen contract)
      | Functor summary ->
          let seen =
            List.fold summary.parameters ~init:seen ~f:(fun seen (_, contract) ->
                visit seen contract)
          in
          visit seen summary.result
      | Requalified { original; _ } -> visit seen original
    end
  in
  let summary = contract frozen in
  let size = List.length (visit [] summary) in
  assert (NamespaceContract.is_instance (child (module_summary summary) "Instance"));
  size

let test_shared_instance_diamond () =
  let smaller = shared_instance_diamond_size 8 in
  let larger = shared_instance_diamond_size 12 in
  (* A tree duplicates sixteen times over four additional diamond layers. *)
  assert (larger < 3 * smaller)

let test_pipeline () =
  let ext_hooks = Ext.to_ext_hooks (Ext.module_map Ext.DefaultExt) in
  let diagnostics, tbl, typed = parse "lemma use() { while (false) {} }" in
  let _, frozen =
    Frontend.Elaboration.elaborate_module ~ext_hooks ~tbl ~diagnostics typed
  in
  let summary = module_summary (contract frozen) in
  assert (List.length summary.callables >= 2)

let () =
  match
    test_cycle_and_freeze ();
    test_instantiated_callee ();
    test_reflexive_instantiation ();
    test_nested_and_unit_signatures ();
    test_prior_compilation_unit ();
    test_imported_ancestry_reference ();
    test_prior_instantiated_compilation_unit ();
    test_prior_exact_grant_compilation_unit ();
    test_prior_latent_au_dependency ();
    test_imported_namespace_merge_aligns_formals ();
    test_imported_namespace_identity_metadata ();
    test_imported_projection_preserves_concrete_namespace ();
    test_module_binding_signatures ();
    test_forward_header_dependency ();
    test_formal_nested_member ();
    test_shared_instance_diamond ();
    test_pipeline ();
    test_conditional_interface_requirements ();
    test_realization_preserves_bodies ();
    test_aliases_exposed_by_imported_equations ();
    test_standard_library_headers ()
  with
  | () -> ()
  | exception Util.Error.Msg errors ->
      failwith (String.concat ~sep:"\n" (List.map errors ~f:Util.Error.to_string))
