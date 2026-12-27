(** Errors reported by type checking. *)

open Base
open Ast
open Util

(* General *)

let type_mismatch_error_with to_string loc exp_ty fnd_ty =
  Error.type_error loc
    (Printf.sprintf
       "Expected an expression of type\n  %s\nbut found an expression of type\n  %s"
       (to_string exp_ty) (to_string fnd_ty))

let type_mismatch_error loc exp_ty fnd_ty =
  type_mismatch_error_with Type.to_string_user loc exp_ty fnd_ty

let number_to_string kind d =
  if d = 1 then Printf.sprintf "one %s" kind else Printf.sprintf "%d %ss" d kind

let tuple_arg_mismatch_error loc expected =
  Error.type_error loc
    (Printf.sprintf "Expected tuple with %s" (number_to_string "component" expected))

let arg_mismatch_error kind loc typ_constr expected =
  Error.type_error loc
    (Printf.sprintf "%s %s expects %s" kind (Type.to_name typ_constr)
       (number_to_string "argument" expected))

let param_mismatch_error kind loc id expected =
  Error.type_error loc
    (Printf.sprintf
       !"%s %{QualIdent#user} expects %s"
       kind id
       (number_to_string "parameter" expected))

let unexpected_functor_error loc =
  Error.type_error loc
    "A functor can only be instantiated as the definition of a module (e.g. 'module M = \
     F[...]'), not used as a type or value here"

(* Types *)

let no_rep_type_error loc qual_ident =
  Error.type_error loc
    ("Module "
    ^ QualIdent.to_string_user qual_ident
    ^ " does not have a rep type. It cannot be used in a context expecting a type")

let expected_type_ident_error loc = Error.type_error loc "Expected type identifier"

let recursive_type_alias_error loc ident =
  Error.type_error loc
    (Printf.sprintf
       !"The definition of type %{Ident#user} refers to itself. Only data types can be \
         recursive"
       ident)

(* Expressions *)

let finset_arity_error loc = Error.type_error loc "finset takes zero or one argument"

let constr_arity_error loc constr expected =
  Error.type_error loc (Expr.constr_to_string constr ^ " takes " ^ expected)

let proc_call_in_expression_error loc kind_name name =
  Error.type_error loc
    (Printf.sprintf
       !"%s %{Ident#user} can only be called as the right-hand side of an assignment \
         statement, e.g. `x := %{Ident#user}(...)`. Assign its result to a variable \
         first if you need to use it in an expression"
       kind_name name name)

let expected_identifier_error loc qual_ident =
  Error.type_error loc
    ("Expected a variable, field, or callable identifier, but found "
    ^ QualIdent.to_string_user qual_ident)

let constructor_arity_error loc constr_ident =
  Error.type_error loc
    ("data constructor "
    ^ QualIdent.to_string_user constr_ident
    ^ " called with incorrect number of arguments")

let missing_explicit_argument_error loc var_name callable_name =
  Error.type_error loc
  @@ Printf.sprintf
       !"Explicit argument %s is missing in this call to %{Ident#user}"
       (Ident.name var_name) callable_name

let omitted_explicit_argument_error loc callable_name =
  Error.type_error loc
  @@ Printf.sprintf
       !"Only an implicit argument of %{Ident#user} can be omitted with _"
       callable_name

let too_many_arguments_error loc callable_name =
  Error.type_error loc
  @@ Printf.sprintf "Too many arguments passed to %s" (Ident.to_string_user callable_name)

let return_count_error loc callable_name ~expected ~found =
  Error.type_error loc
  @@ Printf.sprintf
       !"%s has %d return parameter(s), but found %d return variable(s)"
       (callable_name |> Ident.to_string_user)
       expected found

let too_many_returns_error loc callable_name =
  Error.type_error loc
  @@ Printf.sprintf "Too many values returned for %s" (Ident.to_string_user callable_name)

let expected_atomic_procedure_error loc =
  Error.type_error loc "Expected procedure with atomic specification"

let expected_data_constructor_error loc = Error.type_error loc "Expected data constructor"

let tuple_index_error loc idx typ components =
  Error.type_error loc
    (Printf.sprintf
       !"Tuple index %d is out of bounds; %{Type#user} has %d component(s)"
       idx typ components)

let location_field_mismatch_error loc callable declared_field field =
  Error.type_error loc
    (Printf.sprintf
       !"%{Ident#user} operates on field %{QualIdent#user} here, but this argument names \
         %{QualIdent#user}"
       callable declared_field field)

let trigger_missing_variable_error loc kind var_name context =
  Error.type_error loc
    (Printf.sprintf "This trigger does not mention the %s %s%s" kind var_name context)

let trigger_pattern_error loc what context =
  Error.type_error loc
    (Printf.sprintf "This trigger contains %s%s, which the solver cannot match on" what
       context)

let expected_destructor_error loc kind ident =
  Error.type_error loc
    (Printf.sprintf
       !"Expected destructor identifier, but found %s %{QualIdent#user}"
       kind ident)

let impure_auto_lemma_spec_error loc name =
  Error.type_error loc
    (Printf.sprintf !"This specification of auto lemma %{Ident#user} is not pure" name)

let not_callable_error loc ident =
  Error.type_error loc
    (Printf.sprintf !"Identifier %{QualIdent#user} cannot be called" ident)

let expected_product_type_error loc typ =
  Error.type_error loc
    (Printf.sprintf !"Expected product type, but found %{Type#user}" typ)

let field_read_context_error loc field =
  Error.type_error loc
    (Printf.sprintf !"Cannot read field %{QualIdent#user} in this context" field)

let to_real_arity_error loc = Error.type_error loc "to_real takes exactly one argument"

let bitvec_operand_error loc op fnd_ty =
  Error.type_error loc
    (Printf.sprintf "%s takes bit vectors, but found an expression of type\n  %s" op
       (Type.to_string_user fnd_ty))

let bitvec_literal_range_error loc value width =
  Error.type_error loc
    (Printf.sprintf "The value %s does not fit in %d bits" (Z.to_string value) width)

let au_pred_commit_arity_error loc =
  Error.type_error loc
    "auCommit<proc>() called with incorrect number of arguments. Expected: first \
     argument: AtomicToken<proc>; second argument: tuple of prog args (or unit); third \
     argument: tuple of proc ret vals (or unit)"

let au_pred_arity_error loc =
  Error.type_error loc
    "au<proc>() called with incorrect number of arguments. Expected: first argument: \
     AtomicToken<proc>; second argument: tuple of proc args (or unit)"

let ghost_read_error loc =
  Error.type_error loc
    "This expression reads ghost state, so it can only be used inside a ghost block, \
     spec, or ghost-typed field"

let comprehension_variables_error loc =
  Error.type_error loc "Map/set comprehensions can only quantify over one variable"

let expected_procedure_error loc = Error.type_error loc "Expected procedure identifier"
let expected_data_destructor_error loc = Error.type_error loc "Expected data destructor"
let expected_callable_error loc = Error.type_error loc "Expected callable identifier"

let ghost_procedure_call_error loc =
  Error.type_error loc "Cannot call procedure in ghost context"

let own_arity_error loc =
  Error.type_error loc "Too many arguments supplied to predicate 'own'"

let own_ra_fraction_error loc =
  Error.type_error loc
    "'own(...)' for a field whose value is a resource algebra (RA) element does not take \
     an extra fraction argument"

(* Statements *)

let expected_predicate_error loc name =
  Error.type_error loc
    ("Expected predicate or invariant identifier, but found "
   ^ QualIdent.to_string_user name)

let reveal_abstract_function_error loc name =
  Error.type_error loc ("Cannot reveal abstract function " ^ QualIdent.to_string_user name)

let expected_reveal_function_error loc =
  Error.type_error loc "Expected a function to reveal"

let unfold_abstract_function_error loc name =
  Error.type_error loc ("Cannot unfold abstract function " ^ QualIdent.to_string_user name)

let function_unfold_witness_error loc =
  Error.type_error loc "A function unfold cannot bind witnesses"

let function_unfold_arity_error loc =
  Error.type_error loc "A function unfold requires all arguments"

let binding_outside_unfold_error loc =
  Error.type_error loc "A binding declaration is only allowed in unfold statements"

let quantified_use_kind_error loc name kind =
  Error.type_error loc
    (Printf.sprintf
       !"Only a predicate can be folded or unfolded under a quantifier, but %{QualIdent} \
         is %s"
       name kind)

let quantified_use_arity_error loc name =
  Error.type_error loc
    (Printf.sprintf
       !"A fold or unfold under a quantifier needs all arguments of %{QualIdent}, also \
         the implicit ones"
       name)

let quantified_unfold_binding_error loc =
  Error.type_error loc
    "An unfold under a quantifier cannot bind witnesses, which differ between instances; \
     afterwards, a statement 'm :| forall ...' can bind them as a map"

let duplicate_unfold_binding_error loc =
  Error.type_error loc "Duplicate unfold binding target"

let not_a_field_error loc = Error.type_error loc "Expected field"

let duplicate_new_field_error loc field =
  Error.type_error loc
    (Printf.sprintf !"Field %{QualIdent#user} is initialized twice in this `new`" field)

let aliasing_new_fields_error loc field other =
  Error.type_error loc
    (Printf.sprintf
       !"Field %{QualIdent#user} may be the same field as %{QualIdent#user}, which this \
         `new` also initializes"
       field other)

let renamed_fields_error loc field other =
  Error.type_error loc
    (Printf.sprintf
       !"Field %{Ident} may be the same field as %{Ident}, but different fields of an \
         interface must stay different"
       field other)

let renamed_to_nested_field_error loc field =
  Error.type_error loc
    (Printf.sprintf
       !"Field %{Ident} may be the same field as one in a module of the interface, but \
         different fields of an interface must stay different"
       field)

let expected_field_identifier_error loc = Error.type_error loc "Expected field identifier"

let field_identifier_mismatch_error loc kind field =
  Error.type_error loc
    (Printf.sprintf
       !"Expected field identifier but found %s %{QualIdent#user}"
       kind field)

let expected_field_location_error loc = Error.type_error loc "Expected field location"
let expected_local_identifier_error loc = Error.type_error loc "Expected local identifier"

let unknown_existential_error loc ident kind name =
  Error.type_error loc
    (Printf.sprintf
       !"Could not find existential variable %{Ident#user} in %s %{QualIdent#user}"
       ident kind name)

let cannot_assign_error loc kind ident =
  Error.type_error loc
    (Printf.sprintf !"Cannot assign to %s %{QualIdent#user}" kind ident)

let implicit_lhs_count_error loc proc =
  Error.type_error loc
    (Printf.sprintf
       !"Incorrect number of implicit arguments supplied on LHS for %{QualIdent#user}"
       proc)

let field_read_not_destructor_error loc kind =
  Error.type_error loc
    (Printf.sprintf
       "Expected a data destructor on the right-hand side of this field read, but found \
        %s"
       kind)

let duplicate_bind_error loc ident =
  Error.type_error loc
    (Printf.sprintf !"Duplicate bind destination %{QualIdent#user}" ident)

let ghost_assign_var_error loc ident =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot assign to non-ghost var %{QualIdent#user} in ghost context"
       ident)

let ghost_assign_field_error loc field =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot assign to non-ghost field %{QualIdent#user} in ghost context"
       field)

let missing_arguments_error loc ident =
  Error.type_error loc
    (Printf.sprintf !"%{QualIdent#user} expects at least one argument" ident)

let ra_field_assign_error loc field =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot assign directly to field %{QualIdent#user}, whose value is a resource \
         algebra (RA) element; use a frame-preserving update ('fpu') instead"
       field)

let unknown_au_action_error loc ident =
  Error.type_error loc
    (Printf.sprintf
       !"'%{QualIdent#user}' is not a recognized atomic-update (AU) action (expected one \
         of bindAU, openAU, commitAU, abortAU, ...)"
       ident)

let fpu_arity_error loc =
  Error.type_error loc
    "fpu expects a field location followed by one or two values, or a reference and \
     field followed by one or two values"

let bind_au_arity_error loc = Error.type_error loc "bindAU takes no arguments"

let commit_au_results_error loc proc_qual_ident results =
  Error.type_error loc
    (Printf.sprintf
       !"commitAU takes the %d results of %{QualIdent#user} as one tuple, after the \
         token and the procedure's arguments if given, as in commitAU(phi, (x, y))"
       results proc_qual_ident)

let au_operator_arity_error loc =
  Error.type_error loc "Incorrect number of arguments supplied to AU operator."

let ghost_command_assign_error loc =
  Error.type_error loc "Ghost command cannot assign to non-ghost variable"

let fpu_non_ghost_error loc =
  Error.type_error loc "Frame-preserving updates are only allowed on ghost fields"

let field_read_lhs_error loc =
  Error.type_error loc "Expected exactly one variable on left-hand side of field read"

let fpu_location_error loc = Error.type_error loc "Could not find field location in fpu"
let ghost_return_error loc = Error.type_error loc "Cannot return in a ghost block"

let au_operator_foreign_token_error loc =
  Error.type_error loc
    "Incorrect number of arguments supplied to AU operator; expected in-args (as a \
     single tuple) since another procedure's atomicToken is being manipulated."

let fpu_field_error loc =
  Error.type_error loc
    "Frame-preserving updates ('fpu') can only be applied to ghost fields whose value is \
     a resource algebra (RA) element"

(* Overloading *)

let overload_type_normalization_error loc qual_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot normalize type %{QualIdent#user} while resolving overloads"
       qual_ident)

let no_applicable_overload_error loc name =
  Error.type_error loc
    (Printf.sprintf !"No applicable overload of %{QualIdent#user}" name)

let literal_argument_type_error loc =
  Error.type_error loc "This argument does not match the contextual literal type"

let ambiguous_overload_error loc name candidates =
  Error.type_error loc
    (Printf.sprintf
       !"Ambiguous function name %{Ident#user} (%d candidates); add a type annotation or \
         qualify the call"
       name candidates)

(* Implicit instantiation *)

let conflicting_inferred_types_error loc formal_ident functor_qual_ident prior t2 =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot infer a single type for parameter %{Ident#user} of %{QualIdent#user}: \
         found both %{Type#user} and %{Type#user}"
       formal_ident functor_qual_ident prior t2)

let unify_types_error loc t1 t2 =
  Error.type_error loc
    (Printf.sprintf !"Cannot unify type %{Type#user} with type %{Type#user}" t1 t2)

let field_argument_from_arg_error loc formal_ident functor_qual_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot infer the field argument for parameter %{Ident#user} of \
         %{QualIdent#user} from this argument; pass a location, `x.f`, or write an \
         explicit instantiation, e.g. `module M_X = %{QualIdent#user}[...]`"
       formal_ident functor_qual_ident functor_qual_ident)

let field_argument_error loc formal_ident functor_qual_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot infer a field argument for parameter %{Ident#user} of %{QualIdent#user}"
       formal_ident functor_qual_ident)

let field_argument_without_location_error loc formal_ident functor_qual_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot infer a field argument for parameter %{Ident#user} of %{QualIdent#user}, \
         since this call takes no location; write an explicit instantiation, e.g. \
         `module M_X = %{QualIdent#user}[...]`"
       formal_ident functor_qual_ident functor_qual_ident)

let type_argument_inference_error loc formal_ident functor_qual_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot infer a type argument for parameter %{Ident#user} of %{QualIdent#user}; \
         write an explicit instantiation, e.g. `module M_X = %{QualIdent#user}[...]`"
       formal_ident functor_qual_ident functor_qual_ident)

let undetermined_parameter_error loc formal_ident functor_qual_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot infer parameter %{Ident#user} of %{QualIdent#user}: its interface \
         declares neither a rep type nor a single field, so no call determines it; write \
         an explicit instantiation, e.g. `module M_X = %{QualIdent#user}[...]`"
       formal_ident functor_qual_ident functor_qual_ident)

let module_member_inference_error loc member interface_qi field_qi =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot infer module member %{Ident#user} of %{QualIdent#user} from field \
         %{QualIdent#user}; write an explicit instantiation instead"
       member interface_qi field_qi)

let ambiguous_member_error loc member candidates =
  Error.type_error loc
    (Printf.sprintf
       !"Ambiguous function name %{Ident#user} (%d candidates)"
       member candidates)

let expected_field_error loc qual_ident =
  Error.type_error loc
    (Printf.sprintf !"Expected a field, but found %{QualIdent#user}" qual_ident)

(* Callables *)

let opens_on_pure_callable_error loc name =
  Error.type_error loc
    (Printf.sprintf
       !"%{Ident#user} may not have an opens clause; only procedures and lemmas can"
       name)

let depends_on_non_resource_error loc name =
  Error.type_error loc
    (Printf.sprintf
       !"%{Ident#user} may not have a depends clause; only predicates and invariants can"
       name)

let depends_on_definition_error loc =
  Error.type_error loc
    "Only a predicate or invariant without a definition may have a depends clause; a \
     definition determines what it depends on"

let opens_not_resource_error loc ~keyword kind qual_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Expected a predicate, invariant or mask member in this %s clause, but found %s \
         %{QualIdent#user}"
       keyword kind qual_ident)

let opens_arity_error loc resource_name ~kind ~expected ~given =
  Error.type_error loc
    (Printf.sprintf
       !"%s %{Ident#user} takes %d argument(s), but %d are given here; write `_` for an \
         argument left unspecified"
       kind resource_name expected given)

let opens_non_formal_error loc ~keyword ident ~is_atomic =
  Error.type_error loc
    (Printf.sprintf
       !"%{String} cannot be used in a%s %s clause; arguments may only mention the \
         callable's formals%s"
       (Ident.name ident)
       (if String.equal keyword "opens" then "n" else "")
       keyword
       (if is_atomic then ", other than implicit ones" else ""))

let mixfix_not_function_error loc =
  Error.type_error loc "A mixfix operator must be declared as a function"

let mixfix_parameters_error loc name holes =
  Error.type_error loc
    (Printf.sprintf
       "Mixfix operator %s requires %d explicit parameters, followed only by implicit \
        ghost parameters"
       (Ident.name name) holes)

let implicit_pred_input_error loc =
  Error.type_error loc "Implicit predicate parameters must follow the ';' delimiter"

let loc_param_not_field_error loc callable_name kind field =
  Error.type_error loc
    (Printf.sprintf
       !"Expected a field in the location parameter of %{Ident#user}, but found %s \
         %{QualIdent#user}"
       callable_name kind field)

let update_operator_type_error loc =
  Error.type_error loc
    "An update operator must return the same type as its container parameter"

let equality_operator_error loc =
  Error.type_error loc
    "The equality of a module's type T must be declared as `func ==(a: T, b: T) returns \
     (r: Bool)`, without a contract: it is the solver's equality on T"

let trigger_outside_auto_lemma_error loc =
  Error.type_error loc "Only the postcondition of an auto lemma can have triggers"

let return_var_in_requires_error loc var_name =
  Error.type_error loc
    (Printf.sprintf
       !"Return variable %{String} cannot be used in a requires clause; it is only in \
         scope in ensures clauses"
       var_name)

let requires_on_pure_callable_error loc name =
  Error.type_error loc
    (Printf.sprintf
       !"%{Ident#user} may not have a requires clause; func/pred/invariant contracts \
         must be total"
       name)

let return_var_in_func_body_error loc var_name func_name =
  Error.type_error loc
    (Printf.sprintf
       !"Return variable %{String} cannot be used in the body of %{String}; it is only \
         in scope in ensures clauses"
       var_name func_name)

(* Modules *)

let data_type_without_constructors_error loc =
  Error.error loc "data types must have at least one constructor"

let duplicate_constructor_error loc tp_expr =
  Error.error loc
  @@ Printf.sprintf "Duplicate constructor found in data type %s"
       (Type.to_string_user tp_expr)

let data_type_arguments_error loc = Error.error loc "Data types don't take arguments"

let manifest_field_target_error loc field_name kind target =
  Error.type_error loc
    (Printf.sprintf
       !"Expected a field on the right-hand side of 'field %{Ident#user} = ...', but \
         found %s %{QualIdent#user}"
       field_name kind target)

let manifest_field_ghost_error loc field_name ~ghost target ~target_ghost =
  Error.type_error loc
    (Printf.sprintf
       !"Field %{Ident#user} is declared %s, but %{QualIdent#user} is %s"
       field_name
       (if ghost then "ghost" else "non-ghost")
       target
       (if target_ghost then "ghost" else "non-ghost"))

let manifest_field_modifier_error loc field_name modifier target =
  Error.type_error loc
    (Printf.sprintf
       !"Field %{Ident#user} is declared %s, but %{QualIdent#user} is not"
       field_name modifier target)

let field_constraint_ra_error loc field_name =
  Error.type_error loc
    (Printf.sprintf
       !"Field %{Ident#user} has a resource algebra as its type, so it cannot have a \
         constraint; build the constraint into the algebra's validity"
       field_name)

let field_constraint_error loc field_name constraint_name value_type =
  Error.type_error loc
    (Printf.sprintf
       !"The constraint %{QualIdent#user} of field %{Ident#user} must be a func taking \
         one %{Type#user} and returning a Bool"
       constraint_name field_name value_type)

let var_member_error loc =
  Error.type_error loc "Modules and interfaces cannot have var members"

let missing_type_annotation_error loc var_name =
  Error.error loc
  @@ Printf.sprintf "Type annotation missing for variable %s"
       (Ident.to_string_user var_name)

let abstract_in_program_error loc kind name =
  Error.type_error loc
    (Printf.sprintf
       !"The %s %{Ident#user} cannot be abstract here. An abstract member can only be \
         declared in an interface"
       kind name)

let still_abstract_error loc module_name kind name =
  Error.type_error loc
    (Printf.sprintf
       !"Module %{Ident#user} must be declared as an interface. The %s %{Ident#user} is \
         still abstract"
       module_name kind name)

let must_be_interface_error loc module_name =
  Error.type_error loc
    (Printf.sprintf !"Module %{Ident#user} must be declared as an interface" module_name)

let not_word_sized_error loc rep_type word_sized =
  Error.type_error loc
    (Printf.sprintf
       !"`%s` is not word-sized, so it cannot implement %{QualIdent#user}. An atomic \
         primitive operates on a single machine word: Int, Bool, Ref, or a data type \
         with at most four constructors each taking at most one of those"
       rep_type word_sized)

let duplicate_overload_error loc name =
  Error.redeclaration_error loc (Ident.to_string_user name)

let sealed_interface_error loc name =
  Error.type_error loc
    (Printf.sprintf !"Interface %{Ident#user} cannot be sealed with ':>'" name)

let multiple_rep_types_error loc module_name =
  Error.syntax_error loc
    (Printf.sprintf !"Found more than one rep type in module %{Ident#user}" module_name)

let parameter_mismatch_error loc param kind module_name oparam interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Parameter %{Ident#user} of %s %{Ident#user} does not match declaration of \
         parameter %{Ident#user} of interface %{QualIdent#user}"
       param kind module_name oparam interface_ident)

let type_argument_without_rep_error loc formal interface_qi =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot pass a type as argument for parameter %{Ident#user}: interface \
         %{QualIdent#user} does not declare a rep type"
       formal interface_qi)

(* Interfaces *)

let inherited_member_msg kind ident parent_kind parent_ident =
  Printf.sprintf
    !"%s %{Ident#user} inherited from %s %{QualIdent#user}.%{Ident#user}"
    (String.capitalize kind) ident parent_kind parent_ident ident

let contract_mismatch_error loc ~clause kind ident interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"%s %{Ident#user} does not have the same %s as %{Ident#user} in interface \
         %{QualIdent#user}. Repeat its contract exactly, or omit it to inherit it"
       (String.capitalize kind) ident clause ident interface_ident)

let redeclared_as_ghost_error loc kind ident interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot redeclare %s %{Ident#user} from interface %{QualIdent#user} as ghost"
       kind ident interface_ident)

let redeclared_as_non_ghost_error loc kind ident interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot redeclare ghost %s %{Ident#user} from interface %{QualIdent#user} as \
         non-ghost"
       kind ident interface_ident)

let interface_type_mismatch_error loc kind ident typ interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"%s %{Ident#user} must have type %{Type#user} according to interface \
         %{QualIdent#user}"
       (String.capitalize kind) ident typ interface_ident)

let redefined_error loc kind ident interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"%s %{Ident#user} was already defined in interface %{QualIdent#user}. It cannot \
         be redefined"
       (String.capitalize kind) ident interface_ident)

let redeclared_abstract_error loc kind ident interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"%s %{Ident#user} cannot be redeclared as abstract. It was already defined in \
         interface %{QualIdent#user}"
       (String.capitalize kind) ident interface_ident)

let formal_parameter_mismatch_error loc param kind ident orig_param orig_ident
    interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Formal parameter %{Ident#user} of %s %{Ident#user} does not match parameter \
         %{Ident#user} of %{Ident#user} in interface %{QualIdent#user}"
       param kind ident orig_param orig_ident interface_ident)

let parameter_count_mismatch_error loc kind ident orig_ident interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"%s %{Ident#user} does not have the same number of parameters as %{Ident#user} \
         in interface %{QualIdent#user}"
       kind ident orig_ident interface_ident)

let redeclared_as_other_kind_error loc orig_kind ident interface_ident kind =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot redeclare %s %{Ident#user} from %{QualIdent#user} as %s"
       orig_kind ident interface_ident kind)

let redeclared_from_interface_as_other_kind_error loc orig_kind ident interface_ident kind
    =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot redeclare %s %{Ident#user} from interface %{QualIdent#user} as %s"
       orig_kind ident interface_ident kind)

let redeclared_module_as_interface_error loc ident interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot redeclare module %{Ident#user} from interface %{QualIdent#user} as \
         interface"
       ident interface_ident)

let redeclared_interface_as_module_error loc ident interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot redeclare interface %{Ident#user} from interface %{QualIdent#user} as \
         module"
       ident interface_ident)

let must_implement_error loc kind ident module_type interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"%s %{Ident#user} must implement interface %{QualIdent#user} according to \
         interface %{QualIdent#user}"
       (String.capitalize kind) ident module_type interface_ident)

let functor_member_parent_error loc ident parent interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Module %{Ident#user} implements interface %{QualIdent#user} with other \
         arguments than interface %{QualIdent#user} declares for it"
       ident parent interface_ident)

let functor_member_parameters_error loc ident ~expected interface_ident =
  let parameters =
    match expected with
    | Module.UnitParameter -> "a unit parameter ()"
    | Structure -> "no parameters"
    | NamedParameters [ _ ] -> "one module parameter"
    | NamedParameters formals ->
        Printf.sprintf "%d module parameters" (List.length formals)
  in
  Error.type_error loc
    (Printf.sprintf
       !"Module %{Ident#user} must take %s, as interface %{QualIdent#user} declares"
       ident parameters interface_ident)

let module_parameters_error loc kind ident =
  Error.type_error loc
    (Printf.sprintf
       !"%s %{Ident#user} cannot have module parameters"
       (String.capitalize kind) ident)

let manifest_field_type_error loc ident target target_type interface_ident orig_type =
  Error.type_error loc
    (Printf.sprintf
       !"Field %{Ident#user} stands for %{QualIdent#user}, of type %{Type#user}, but \
         interface %{QualIdent#user} declares it with type %{Type#user}"
       ident target target_type interface_ident orig_type)

let interface_field_ghost_error loc ident ~ghost interface_ident ~orig_ghost =
  Error.type_error loc
    (Printf.sprintf
       !"Field %{Ident#user} is declared %s, but interface %{QualIdent#user} declares it \
         %s"
       ident
       (if ghost then "ghost" else "non-ghost")
       interface_ident
       (if orig_ghost then "ghost" else "non-ghost"))

let interface_callable_modifiers_error loc kind ident interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"%s %{Ident#user} has other modifiers than interface %{QualIdent#user} declares \
         for it"
       (String.capitalize kind) ident interface_ident)

let interface_field_modifiers_error loc ident interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Field %{Ident#user} has other modifiers than interface %{QualIdent#user} \
         declares for it"
       ident interface_ident)

let rep_type_change_error loc ident interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot change rep type annotation for type %{Ident#user} inherited from \
         interface %{QualIdent#user}"
       ident interface_ident)

let type_redeclared_abstract_error loc ident interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Type %{Ident#user} cannot be redeclared as abstract. It was already defined in \
         interface %{QualIdent#user}"
       ident interface_ident)

let mask_redeclared_abstract_error loc ident interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Mask member %{Ident#user} cannot be redeclared without a definition. It was \
         already defined in interface %{QualIdent#user}"
       ident interface_ident)

let mask_redefined_error loc ident interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Mask member %{Ident#user} was already defined in interface %{QualIdent#user}"
       ident interface_ident)

let type_redefined_error loc ident interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"Type %{Ident#user} was already defined in interface %{QualIdent#user}"
       ident interface_ident)

let does_not_implement_error loc kind module_ident interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"%s %{QualIdent#user} does not implement interface %{QualIdent#user}"
       (String.capitalize kind) module_ident interface_ident)

let needs_instantiation_error loc kind module_ident interface_ident =
  Error.type_error loc
    (Printf.sprintf
       !"%s %{QualIdent#user} first needs to be instantiated to obtain a module with \
         interface %{QualIdent#user}"
       (String.capitalize kind) module_ident interface_ident)

let shared_ancestor_error loc first second ancestor =
  Error.type_error loc
    (Printf.sprintf
       !"Interfaces %{QualIdent#user} and %{QualIdent#user} cannot both be implemented \
         here: they share the ancestor %{QualIdent#user}"
       first second ancestor)

let overloaded_interface_type_error loc typ =
  Error.type_error loc
    (Printf.sprintf
       !"Cannot determine type %{Type#user} while matching overloaded interface function"
       typ)

let no_overload_implementation_error loc source parent =
  Error.type_error loc
    (Printf.sprintf
       !"No implementation matches overload %{Ident#user} in interface %{QualIdent#user}"
       source parent)

let multiple_overload_implementations_error loc source parent =
  Error.type_error loc
    (Printf.sprintf
       !"Multiple implementations match overload %{Ident#user} in interface \
         %{QualIdent#user}"
       source parent)

let parent_not_module_error loc kind parent =
  Error.type_error loc
    (Printf.sprintf
       !"Expected a module or interface in the parent clause, but found %s \
         %{QualIdent#user}"
       kind parent)

let inherited_twice_error loc member module_name =
  Error.type_error loc
    (Printf.sprintf
       !"Member %{Ident#user} is declared by more than one of the interfaces \
         %{Ident#user} implements; a module cannot inherit two declarations of the same \
         name"
       member module_name)

let map_literal_key_type_error loc =
  Error.type_error loc
    "Cannot infer the key type of this map literal; annotate it, as in `({else 0} : \
     Map[Int, Int])`"
