(** Proof obligations and resource transfers along a symbolic path. *)

open Base
open Ast
open Expr
open Stmt
open Util
open SymbolicHeap
open SymbolicLowering
open SymbolicPath
open SymbolicCounterexample

let prove env stmt (spec : Stmt.spec) ?related ?heap_at_entry ?saved_snapshot
    ?resource_check fact =
  let open State.Syntax in
  let selected =
    match env.focus with
    | None -> true
    | Some name -> Option.equal String.equal (Some name) spec.spec_name
  in
  if not selected then State.return ()
  else
    let* path = get_state in
    let loc = Stmt.to_loc stmt in
    let heap = Option.value heap_at_entry ~default:path.heap in
    let variables =
      if path.checker.counterexamples then counterexample_variables path else []
    in
    let* result, model =
      if path.checker.counterexamples then
        lift
          (CheckerContext.check_valid_with_model fact ~model:(fun get_values ->
               let checks = Option.to_list resource_check in
               let cells =
                 counterexample_cells env ~loc ~variables ~checks ~fact path heap
               in
               Counterexample.collect_symbolic ~variables ~checks ~cells
                 ~arms:(List.rev path.arms) ~get_values
                 ~sequence_functions:path.checker.sequence_functions))
      else
        let+ result = lift (CheckerContext.check_valid fact) in
        (result, None)
    in
    let outcome : Diagnostics.MemberStatus.outcome =
      match result with
      | Valid -> Verified
      | Timeout -> Timeout
      | Invalid | Inconclusive -> Failed
    in
    let* () =
      match spec.spec_name with
      | None -> State.return ()
      | Some name ->
          lift
            (CheckerContext.record_result
               (VerificationMember.assertion_result spec name env.callable stmt)
               outcome)
    in
    match result with
    | Valid -> State.return ()
    | Invalid | Inconclusive | Timeout ->
        let* () =
          if Option.is_none env.focus then
            lift (CheckerContext.record_result env.procedure outcome)
          else State.return ()
        in
        let diagnostics =
          CheckerContext.assertion_failure ~result spec env.callable loc
        in
        let counterexample =
          if path.checker.counterexamples then begin
            (* The symbolic heap is in terms of the encoding, for debugging only. *)
            Logs.debug (fun m ->
                let show = counterexample_expression variables in
                let lines =
                  symbolic_heap_lines ~show
                    ~title:"Symbolic heap at statement entry (ordered updates from empty)"
                    heap
                  @ Option.value_map saved_snapshot ~default:[] ~f:(fun saved ->
                      symbolic_heap_lines ~show
                        ~title:"Saved snapshot (ordered updates from empty)" saved)
                  @ Option.value_map resource_check ~default:[]
                      ~f:(symbolic_resource_check ~show)
                in
                m "%s" (String.concat ~sep:"\n" lines));
            Option.value_map (Option.join model) ~default:[] ~f:(fun model ->
                Counterexample.to_errors
                  ~certain:(Poly.equal result SmtSolver.Invalid)
                  model)
          end
          else []
        in
        lift
          (CheckerContext.record_error
             (diagnostics @ Option.to_list related @ counterexample))

let quantify ~loc ?(trigs = []) vars guard fact =
  Expr.mk_binder ~loc ~trigs Forall vars (Expr.mk_impl ~loc guard fact)

let exhale_snapshot env stmt spec saved =
  let open State.Syntax in
  let loc = Stmt.to_loc stmt in
  let* path = get_state in
  let families =
    List.map saved ~f:(fun entry -> entry.family)
    |> List.dedup_and_sort ~compare:Expr.compare_resource_family
  in
  let* framed =
    State.List.map families ~f:(fun family ->
        let saved = family_entries family saved in
        let current = family_entries family path.heap in
        let resource = resolve env (resource_view family) in
        let* () =
          (* Framing a valid chunk by itself is valid, including in a lattice RA. *)
          if List.equal phys_equal current saved then State.return ()
          else
            let remainder ~equality key =
              frame_at ~equality ~loc resource key current saved
            in
            let fact =
              match support saved with
              | Finite keys ->
                  Expr.mk_and ~loc
                    (List.map keys ~f:(fun key ->
                         valid_chunk ~loc resource (remainder ~equality:path.equality key)))
              | Indexed chunk ->
                  let key =
                    Type.mk_var_decl ~loc
                      (Ident.fresh loc "$snapshot_key")
                      resource.key_type
                  in
                  let at = Expr.from_var_decl key in
                  let trigger = apply_ra ~loc resource chunk [ at ] in
                  Expr.mk_binder ~loc ~trigs:[ [ trigger ] ] Forall [ key ]
                    (valid_chunk ~loc resource
                       (remainder ~equality:TermEquality.empty at))
            in
            let* () = prove env stmt spec ~saved_snapshot:saved fact in
            assume fact
        in
        State.return { family; update = Framed saved })
  in
  map_state ~f:(fun path -> { path with heap = framed @ path.heap })

let unprojected vars key =
  List.filter vars ~f:(fun vd -> Option.is_none (QuantifiedIndex.project_key vd key))

(** Inverses of the unprojected variables of [key], shared by the transfers of a path, if
    [key] is injective in [vars] regardless of guards. *)
let shared_inverses env ~loc ~key_type vars key =
  let open State.Syntax in
  let missing = unprojected vars key in
  let rename vars' =
    List.fold2_exn vars vars'
      ~init:(Map.empty (module QualIdent))
      ~f:(fun map vd vd' ->
        Map.set map
          ~key:(QualIdent.from_ident vd.Type.var_name)
          ~data:(Expr.from_var_decl vd'))
  in
  let copy name =
    List.map vars ~f:(fun vd ->
        Type.mk_var_decl ~loc (Ident.fresh loc name) vd.Type.var_type)
  in
  let canonical =
    List.mapi vars ~f:(fun i vd ->
        Type.mk_var_decl ~loc (Ident.make loc "$index" i) vd.var_type)
  in
  let index = Expr.alpha_renaming key (rename canonical) in
  let* path = get_state in
  let known = List.Assoc.find path.inverses index ~equal:Expr.alpha_equal in
  let* functions =
    match known with
    | Some functions -> State.return functions
    | None when List.is_empty missing -> State.return None
    | None ->
        let left = copy "$left" and right = copy "$right" in
        let claim =
          Expr.mk_binder ~loc Forall (left @ right)
            (Expr.mk_impl ~loc
               (Expr.mk_eq ~loc
                  (Expr.alpha_renaming key (rename left))
                  (Expr.alpha_renaming key (rename right)))
               (Expr.mk_and ~loc
                  (List.map2_exn left right ~f:(fun l r ->
                       Expr.mk_eq ~loc (Expr.from_var_decl l) (Expr.from_var_decl r)))))
        in
        let* result =
          lift (CheckerContext.check_valid ~timeout:env.branch_timeout claim)
        in
        let* functions =
          match result with
          | Valid ->
              let* functions =
                State.List.map missing ~f:(fun vd ->
                    fresh_function ~loc key_type vd.Type.var_type)
              in
              let inverse fn vd =
                Expr.mk_app ~loc ~typ:vd.Type.var_type (Var fn) [ key ]
              in
              let equalities =
                List.map2_exn functions missing ~f:(fun fn vd ->
                    Expr.mk_eq ~loc (Expr.from_var_decl vd) (inverse fn vd))
              in
              let trigs =
                QuantifiedIndex.triggers_for vars
                  (inverse (List.hd_exn functions) (List.hd_exn missing))
              in
              let+ () =
                lift
                  (CheckerContext.assume_definition
                     (Expr.mk_binder ~loc ~trigs Forall vars (Expr.mk_and ~loc equalities)))
              in
              Some functions
          | Invalid | Inconclusive | Timeout -> State.return None
        in
        let+ () =
          map_state ~f:(fun path ->
              { path with inverses = (index, functions) :: path.inverses })
        in
        functions
  in
  State.return (Option.map functions ~f:(List.zip_exn missing))

let select_index ?shared ~loc ~key_type ~persistent vars guard key =
  let open State.Syntax in
  let projected, missing =
    List.partition_map vars ~f:(fun vd ->
        match QuantifiedIndex.project_key vd key with
        | Some Key -> First (vd, Fn.id)
        | Some (Component i) -> First (vd, fun key -> Expr.mk_tuple_lookup ~loc key i)
        | None -> Second vd)
  in
  let apply fn vd key = Expr.mk_app ~loc ~typ:vd.Type.var_type (Var fn) [ key ] in
  let* choices =
    match shared with
    | Some functions ->
        State.return (List.map functions ~f:(fun (vd, fn) -> (vd, apply fn vd)))
    | None ->
        State.List.map missing ~f:(fun vd ->
            let+ fn = fresh_function ~loc key_type vd.Type.var_type in
            (vd, apply fn vd))
  in
  let arguments = projected @ choices in
  let choose key =
    List.fold arguments
      ~init:(Map.empty (module QualIdent))
      ~f:(fun map (vd, value) ->
        Map.set map ~key:(QualIdent.from_ident vd.var_name) ~data:(value key))
  in
  let+ () =
    match choices with
    | [] -> State.return ()
    | _ when persistent || Option.is_some shared -> State.return ()
    | (_, first) :: _ ->
        let equalities =
          List.map choices ~f:(fun (vd, at) ->
              Expr.mk_eq ~loc (Expr.from_var_decl vd) (at key))
        in
        let trigs = QuantifiedIndex.triggers_for vars (first key) in
        (* Projected components already have an inverse. *)
        assume (quantify ~loc ~trigs vars guard (Expr.mk_and ~loc equalities))
  in
  choose

let quantified_transfer env stmt spec action (quant : QuantifiedIndex.universal_quants)
    ~heap_at_entry ~value conditions (atom : ResourceDescriptor.atom) atom_expr =
  let open State.Syntax in
  let loc = Expr.to_loc atom_expr in
  let resource = atom.resource in
  let persistent =
    match atom.payload with Predicate { kind = Invariant; _ } -> true | _ -> false
  in
  let all_vars = List.map quant.univ_vars ~f:snd in
  let key = value atom.key in
  let chunk = value (ResourceDescriptor.chunk ~loc atom) in
  let conditions = List.map conditions ~f:value in
  let vars, conditions =
    if persistent then
      QuantifiedIndex.project_invariant_indices ~loc all_vars conditions key chunk
    else (all_vars, conditions)
  in
  let guard = Expr.mk_and ~loc conditions in
  let inverse_conditions =
    if persistent then conditions
    else
      conditions @ List.map (QuantifiedIndex.injectivity_context quant atom.key) ~f:value
  in
  let* shared =
    if persistent then State.return None
    else shared_inverses env ~loc ~key_type:resource.key_type vars key
  in
  let* () =
    if
      persistent || QuantifiedIndex.trivially_injective quant key || Option.is_some shared
    then State.return ()
    else
      let obligation =
        QuantifiedIndex.injectivity_spec ~loc quant inverse_conditions
          ~env_local_var_decls:[] key
      in
      prove env stmt
        { obligation with spec_name = spec.spec_name }
        ~heap_at_entry obligation.spec_form
  in
  let op = match action with Inhale -> resource.comp | _ -> resource.frame in
  let* path = get_state in
  let equality = if List.is_empty vars then path.equality else TermEquality.empty in
  let held key = lookup ~equality ~loc resource key path.heap in
  let result key chunk = apply_ra ~loc resource op [ held key; chunk ] in
  (* Chunks of known shape are transferred without the RA's operations. *)
  let shaped =
    if persistent then None
    else
      let classified =
        resolve env
          (ScalarEncoding.classify ~loc ~element_type:resource.element_type atom)
      in
      match classified.encoding with
      | (Counted _ | Counter) as encoding ->
          Some (ScalarEncoding.map_terms ~f:value encoding)
      | Generic | Lattice | Persistent _ -> None
  in
  (* When the shaped transfer of [chunk] to [held] applies, and its result. *)
  let shaped_transfer encoding held chunk =
    let generic () = apply_ra ~loc resource op [ held; chunk ] in
    match action with
    | Inhale -> ScalarEncoding.composition ~loc ~generic ~chunk encoding held
    | Exhale | Assert | Inspect ->
        ( ScalarEncoding.consumption ~loc ~generic ~chunk encoding held,
          ScalarEncoding.remainder ~loc ~generic ~chunk encoding held )
  in
  let validity key result =
    let valid = valid_chunk ~loc resource result in
    match action with
    | Inhale when resource.null_is_identity ->
        Expr.mk_and ~loc
          [
            valid;
            Expr.mk_impl ~loc
              (Expr.mk_eq ~loc key (Expr.mk_null ~loc ()))
              (Expr.mk_eq ~loc result (identity resource));
          ]
    | _ -> valid
  in
  let trigs =
    if List.is_empty quant.triggers || List.length vars <> List.length all_vars then
      QuantifiedIndex.triggers_for vars key
    else List.map quant.triggers ~f:(List.map ~f:value)
  in
  let available =
    match shaped with
    | None -> validity key (result key chunk)
    | Some encoding -> (
        let condition, result = shaped_transfer encoding (held key) chunk in
        match action with
        | Inhale -> Expr.mk_and ~loc [ condition; validity key result ]
        | Exhale | Assert | Inspect -> condition)
  in
  let fact = quantify ~loc ~trigs vars guard available in
  let related = (Error.RelatedLoc, loc, "This resource may not be available") in
  let* () =
    match action with
    | Inhale | Inspect -> State.return ()
    | Exhale | Assert -> prove env stmt spec ~related ~heap_at_entry fact
  in
  let* () = assume fact in
  match (action, persistent) with
  | Inspect, _ | (Exhale | Assert), true -> State.return ()
  | Inhale, true when List.is_empty vars ->
      let held = lookup ~equality ~loc resource key path.heap in
      update_heap ~loc resource.family key
        (Expr.mk_ite ~loc guard (result key chunk) held)
  | Inhale, _ | (Exhale | Assert), false ->
      let* invert =
        select_index ?shared ~loc ~key_type:resource.key_type ~persistent vars
          (Expr.mk_and ~loc inverse_conditions)
          key
      in
      let* delta = fresh_function ~loc resource.key_type resource.element_type in
      let at_decl =
        Type.mk_var_decl ~loc (Ident.fresh loc "$resource_key") resource.key_type
      in
      let at = Expr.from_var_decl at_decl in
      let chunk_at = apply_ra ~loc resource delta [ at ] in
      let substitution = invert at in
      let instantiate expr = Expr.alpha_renaming expr substitution in
      let member =
        QuantifiedIndex.in_image ~loc inverse_conditions key ~at substitution
      in
      let contribution_at =
        Expr.mk_ite ~loc member (instantiate chunk) (identity resource)
      in
      let definition =
        Expr.mk_binder ~loc ~trigs:[ [ chunk_at ] ] Forall [ at_decl ]
          (Expr.mk_eq ~loc chunk_at contribution_at)
      in
      let* () = assume definition in
      (* For injective indices this follows from the inverse. For invariants it
         ensures that every source chunk agrees with the contribution at its key. *)
      let contribution = apply_ra ~loc resource delta [ key ] in
      let patterns = QuantifiedIndex.triggers_for vars contribution in
      let trigs =
        if not (List.is_empty patterns) then patterns
        else if not (List.is_empty trigs) then trigs
        else QuantifiedIndex.triggers_for vars chunk
      in
      let* () =
        assume (quantify ~loc ~trigs vars guard (Expr.mk_eq ~loc contribution chunk))
      in
      let* () =
        map_state ~f:(fun path ->
            let definition =
              Option.some_if path.checker.counterexamples (at_decl, contribution_at)
            in
            {
              path with
              heap =
                {
                  family = resource.family;
                  update = Iterated { operation = op; delta; definition };
                }
                :: path.heap;
            })
      in
      (* The shaped transfer of [delta]'s chunk at each key. *)
      let chunk_at =
        Option.map shaped ~f:(fun encoding at ->
            let previous =
              lookup ~equality:TermEquality.empty ~loc resource at path.heap
            in
            let transferred = apply_ra ~loc resource delta [ at ] in
            match encoding with
            | Counted c ->
                let value, amount = ScalarEncoding.projections ~loc c transferred in
                let _, updated =
                  shaped_transfer (Counted { c with value; amount }) previous transferred
                in
                Expr.mk_ite ~loc (Expr.mk_eq ~loc transferred c.empty) previous updated
            | encoding -> snd (shaped_transfer encoding previous transferred))
      in
      version_family ?chunk_at ~loc resource

let rec has_quantified_ownership expr =
  match expr with
  | Binder (Forall, _, _, _, _) -> is_permission expr
  | App ((And | Impl | Ite), args, _) -> List.exists args ~f:has_quantified_ownership
  | _ -> false

let rec conjuncts = function
  | App (And, parts, _) -> List.concat_map parts ~f:conjuncts
  | expr -> [ expr ]

(** The atoms of an exhale of [spec] and of the inhale that follows it past pure
    statements, if they are at one stable key, so that the exhale can leave the chunk to
    the inhale. Being the only resources of their family in either spec, they alias
    nothing else these take. *)
let fusion env (spec : Stmt.spec) (rest : Stmt.t list) =
  let open Util.Option.Syntax in
  let resources form = List.filter (conjuncts form) ~f:is_permission in
  let decode expr =
    let* atom = resolve env (decode_atom expr) in
    let chunk = ResourceDescriptor.chunk ~loc:(Expr.to_loc expr) atom in
    Option.some_if
      (ScalarEncoding.stable atom.key && ScalarEncoding.stable chunk)
      (atom, expr)
  in
  let* outgoing, out_expr =
    match resources spec.spec_form with [ expr ] -> decode expr | _ -> None
  in
  let same_family (atom : ResourceDescriptor.atom) =
    Expr.equal_resource_family atom.resource.family outgoing.resource.family
  in
  let symbols = Expr.symbols outgoing.key in
  let rec scan = function
    | { stmt_desc = Block block; _ } :: after -> scan (block.block_body @ after)
    | { stmt_desc = Basic (Spec (Inhale, post)); _ } :: _ -> (
        (* Guarded or quantified resources could be at the same key. *)
        let* atoms =
          Option.all
            (List.map (resources post.spec_form) ~f:(fun expr ->
                 let+ atom = resolve env (decode_atom expr) in
                 (atom, expr)))
        in
        match List.filter atoms ~f:(fun (atom, _) -> same_family atom) with
        | [ (_, expr) ] ->
            let* incoming, in_expr = decode expr in
            Option.some_if (Expr.alpha_equal outgoing.key incoming.key) (out_expr, in_expr)
        | _ -> None)
    | { stmt_desc = Basic (Spec ((Exhale | Assert | Assume), pure)); _ } :: after
      when not (is_permission pure.spec_form) ->
        scan after
    | { stmt_desc = Basic (Havoc { havoc_var; _ }); _ } :: after
      when not (Set.mem symbols havoc_var) ->
        scan after
    | { stmt_desc = Basic (Assign { assign_lhs; _ }); _ } :: after
      when not (List.exists assign_lhs ~f:(Set.mem symbols)) ->
        scan after
    | _ -> None
  in
  scan rest

(** Before an exclusive chunk of [resource] is inhaled at [key]: [key] is distinct from
    the keys that hold exclusive chunks of the family, since the inhale assumes the
    validity of the composition, which two exclusive chunks violate. Not while a fused
    exhale has left its chunk in the heap. *)
let separate ~loc (resource : ResourceDescriptor.t) key =
  let open State.Syntax in
  let* path = get_state in
  let unrelated at =
    (not (Expr.alpha_equal key at))
    && Poly.equal (TermEquality.relate path.equality key at) CongruenceClosure.Unknown
  in
  (if Option.is_some path.fusion then []
   else exclusive_keys ~equality:path.equality resource.family path.heap)
  |> List.filter ~f:unrelated
  |> State.List.iter ~f:(fun at -> assume (Expr.mk_not ~loc (Expr.mk_eq ~loc key at)))

(** After a counted chunk is inhaled, the value of the entry it updated is the chunk's,
    which lets later reads of the key compare equal to that value. *)
let remember_value ~loc (c : ScalarEncoding.counted) =
  let open State.Syntax in
  let* path = get_state in
  match path.heap with
  | { update = Point { value = entry; _ }; _ } :: _ ->
      let value, _ = ScalarEncoding.projections ~loc c entry in
      map_state ~f:(remember [ TermEquality.definition value c.value ])
  | _ -> State.return ()

(** Transfers the resources of [spec]. An exhale only checks for the chunk of the first
    atom of [fused], which it leaves for the inhale of the second. *)
let transfer ?fused env stmt spec action =
  let open State.Syntax in
  let loc = Stmt.to_loc stmt in
  let* entry = get_state in
  let* evaluate =
    prepare_eval env ~equality:entry.equality ~loc entry.heap [ spec.spec_form ]
  in
  let value = evaluate entry.store in
  let enforce ?related ?resource_check guard fact =
    let fact = Expr.mk_impl ~loc guard fact |> Expr.drop_trivially_true in
    let* () =
      match action with
      | Inhale | Inspect -> State.return ()
      | Exhale | Assert ->
          prove env stmt spec ?related ~heap_at_entry:entry.heap ?resource_check fact
    in
    assume fact
  in
  (* The inhale that completes [fusion]: the held chunk still contains the exhaled one. *)
  let exchange ~guard ~key ~chunk ~held ~encoding (resource : ResourceDescriptor.t) fusion
      =
    let* () = map_state ~f:(fun path -> { path with fusion = None }) in
    if Expr.alpha_equal fusion.outgoing chunk then State.return ()
    else
      let rest =
        ScalarEncoding.remainder ~loc
          ~generic:(fun () ->
            apply_ra ~loc resource resource.frame [ held; fusion.outgoing ])
          ~chunk:fusion.outgoing fusion.outgoing_encoding held
      in
      let compose base =
        ScalarEncoding.composition ~loc
          ~generic:(fun () -> apply_ra ~loc resource resource.comp [ base; chunk ])
          ~chunk encoding base
      in
      let condition, replacement =
        ScalarEncoding.exchange ~loc ~rest ~compose ~old_chunk:fusion.outgoing
          ~new_chunk:chunk fusion.outgoing_encoding encoding held
      in
      match replacement with
      | None -> enforce guard condition
      | Some result ->
          let* () =
            enforce guard
              (Expr.mk_and ~loc [ condition; valid_chunk ~loc resource result ])
          in
          let* () =
            if resource.null_is_identity then
              enforce
                (Expr.mk_and ~loc [ guard; Expr.mk_eq ~loc key (Expr.mk_null ~loc ()) ])
                (Expr.mk_eq ~loc result (identity resource))
            else State.return ()
          in
          update_heap ~loc resource.family key (Expr.mk_ite ~loc guard result held)
  in
  let rec visit ~value guard expr =
    match expr with
    | App (And, parts, _) -> State.List.iter parts ~f:(visit ~value guard)
    | App (Impl, [ condition; body ], _) when is_permission expr ->
        visit ~value (Expr.mk_and ~loc [ guard; value condition ]) body
    | App (Ite, [ condition; yes; no ], _) when is_permission expr ->
        let condition = value condition in
        let* () = visit ~value (Expr.mk_and ~loc [ guard; condition ]) yes in
        visit ~value (Expr.mk_and ~loc [ guard; Expr.mk_not condition ]) no
    | Binder _ when is_permission expr ->
        unsupported (Expr.to_loc expr) "quantified ownership"
    | _ when not (is_permission expr) -> enforce guard (value expr)
    | _ -> (
        match resolve env (decode_atom expr) with
        | None -> unsupported (Expr.to_loc expr) "this resource assertion"
        | Some atom -> (
            let resource = atom.resource in
            let key = value atom.key in
            let chunk = value (ResourceDescriptor.chunk ~loc atom) in
            let classified =
              resolve env
                (ScalarEncoding.classify ~loc ~element_type:resource.element_type atom)
            in
            let exclusive =
              Poly.equal action Inhale && classified.exclusive
              && match guard with App (Bool true, [], _) -> true | _ -> false
            in
            let* () = if exclusive then separate ~loc resource key else State.return () in
            let* path = get_state in
            let held = lookup ~equality:path.equality ~loc resource key path.heap in
            (* A chunk of known shape is transferred without the RA's operations. *)
            let encoding = ScalarEncoding.map_terms ~f:value classified.encoding in
            let pending =
              match (action, path.fusion) with
              | Inhale, Some fusion when Expr.alpha_equal expr fusion.incoming ->
                  Some fusion
              | _ -> None
            in
            match pending with
            | Some fusion -> exchange ~guard ~key ~chunk ~held ~encoding resource fusion
            | None -> (
                let rest () = apply_ra ~loc resource resource.frame [ held; chunk ] in
                let valid, result =
                  match action with
                  | Inhale ->
                      let combined () =
                        apply_ra ~loc resource resource.comp [ held; chunk ]
                      in
                      let condition, result =
                        ScalarEncoding.composition ~loc ~generic:combined ~chunk encoding
                          held
                      in
                      ( Expr.mk_and ~loc [ condition; valid_chunk ~loc resource result ],
                        result )
                  | Exhale | Assert | Inspect ->
                      let generic () = valid_chunk ~loc resource (rest ()) in
                      ( ScalarEncoding.consumption ~loc ~generic ~chunk encoding held,
                        ScalarEncoding.remainder ~loc ~generic:rest ~chunk encoding held
                      )
                in
                let related =
                  ( Error.RelatedLoc,
                    Expr.to_loc expr,
                    "This resource may not be available" )
                in
                let resource_check : Counterexample.resource_check option =
                  if path.checker.counterexamples then
                    Some
                      {
                        family = resource.family;
                        key;
                        held;
                        held_is_identity = Expr.mk_eq ~loc held (identity resource);
                        requested = chunk;
                      }
                  else None
                in
                let* () = enforce ~related ?resource_check guard valid in
                let* () =
                  if Poly.equal action Inhale && resource.null_is_identity then
                    enforce
                      (Expr.mk_and ~loc
                         [ guard; Expr.mk_eq ~loc key (Expr.mk_null ~loc ()) ])
                      (Expr.mk_eq ~loc result (identity resource))
                  else State.return ()
                in
                match action with
                (* A resource assumption constrains the current heap. *)
                | Inspect -> State.return ()
                | Exhale
                  when Option.exists fused ~f:(fun (outgoing, _) ->
                           Expr.alpha_equal expr outgoing) ->
                    map_state ~f:(fun path ->
                        let incoming = snd (Option.value_exn fused) in
                        {
                          path with
                          fusion =
                            Some
                              { incoming; outgoing = chunk; outgoing_encoding = encoding };
                        })
                | Inhale | Exhale | Assert -> (
                    let* () =
                      update_heap ~exclusive ~loc resource.family key
                        (Expr.mk_ite ~loc guard result held)
                    in
                    match (action, encoding, guard) with
                    | Inhale, Counted c, App (Bool true, [], _) -> remember_value ~loc c
                    | _ -> State.return ()))))
  in
  let* () =
    if not (has_quantified_ownership spec.spec_form) then
      visit ~value (Expr.mk_bool true) spec.spec_form
    else
      (* Substitute locals before opening binders: an unfolded predicate's index and
         a caller local can have the same name. *)
      let assertion =
        Expr.alpha_renaming spec.spec_form entry.store |> Expr.freshen_bound_vars
      in
      let value = evaluate (Map.empty (module QualIdent)) in
      let leaves =
        resolve env
          (ResourceAssertion.fold ~loc ~combine:List.concat [] assertion
             ~parse_a0:(fun
                 ?cmnt:_ ?spec_error:_ ?spec_source:_ ~loc:_ quant conditions expr ->
               Rewriter.return [ (quant, conditions, expr) ]))
      in
      let pure, owned =
        List.partition_tf leaves ~f:(fun (_, _, expr) -> not (is_permission expr))
      in
      let* () =
        State.List.iter pure ~f:(fun (quant, conditions, expr) ->
            let vars = List.map quant.QuantifiedIndex.univ_vars ~f:snd in
            let guard = Expr.mk_and ~loc (List.map conditions ~f:value) in
            let trigs = List.map quant.triggers ~f:(List.map ~f:value) in
            enforce (Expr.mk_bool true) (quantify ~loc ~trigs vars guard (value expr)))
      in
      State.List.iter owned ~f:(fun (quant, conditions, expr) ->
          match quant.QuantifiedIndex.univ_vars with
          | [] -> visit ~value (Expr.mk_and ~loc (List.map conditions ~f:value)) expr
          | _ -> (
              match resolve env (decode_atom expr) with
              | Some atom ->
                  quantified_transfer env stmt spec action quant ~heap_at_entry:entry.heap
                    ~value conditions atom expr
              | _ -> unsupported (Expr.to_loc expr) "quantified ownership"))
  in
  match action with
  | Assert -> map_state ~f:(fun path -> { path with heap = entry.heap })
  | _ -> State.return ()

let assign loc names expr =
  let open State.Syntax in
  let arity = List.length names in
  let values =
    if arity = 1 then [ expr ]
    else
      match expr with
      | App (Tuple, values, _) -> values
      | _ -> List.init arity ~f:(Expr.mk_tuple_lookup ~loc expr)
  in
  (* Cuts preserve local assignments. The heap facts used to evaluate them retire. *)
  let* values = State.List.map values ~f:(bind_term ~loc ~keep:true) in
  map_state ~f:(fun path ->
      let store =
        List.fold2_exn names values ~init:path.store ~f:(fun store key data ->
            Map.set store ~key ~data)
      in
      { path with store })

let havoc env loc key =
  let open State.Syntax in
  let typ = Map.find_exn env.locals key in
  if is_permission_type typ then unsupported loc "permission locals";
  let* data = fresh ~loc typ in
  map_state ~f:(fun path -> { path with store = Map.set path.store ~key ~data })
