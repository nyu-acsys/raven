(** Permission checks for direct accesses to fractional fields. *)

open Base
open Ast
open Util

let fractional_field ~loc field =
  let open Rewriter.Syntax in
  let* resource = ResourceDescriptor.field field in
  let+ origin, _, _ = Rewriter.find resource.ra in
  if not (Predefs.is_lib_frac_mod origin) then
    Error.type_error loc "Expected a FracRA type.";
  (resource, QualIdent.equal origin Predefs.lib_constrained_frac_mod_qual_ident)

let check kind loc message expr =
  let error = (Error.Verification kind, loc, message) in
  Stmt.mk_spec ~spec_error:[ Stmt.mk_const_spec_error error ] expr

let chunk_constructor (resource : ResourceDescriptor.t) =
  QualIdent.append resource.ra Predefs.lib_frac_chunk_constr_ident

let held_chunk ~loc resource key =
  Expr.mk_maplookup ~loc (ResourceDescriptor.view ~loc resource) key

let has_permission ~loc (resource : ResourceDescriptor.t) held comparison fraction =
  let amount = QualIdent.append resource.ra Predefs.lib_frac_chunk_destr2_ident in
  let is_chunk =
    Expr.mk_app ~loc ~typ:Type.bool (DataTest (chunk_constructor resource)) [ held ]
  in
  let has_fraction =
    Expr.mk_app ~loc ~typ:Type.bool comparison
      [ Expr.mk_app ~loc ~typ:Type.real (DataDestr amount) [ held ]; fraction ]
  in
  Expr.mk_ite ~loc is_chunk has_fraction (Expr.mk_bool ~loc false)

let rec lower_reads (stmt : Stmt.t) =
  let open Rewriter.Syntax in
  match stmt.stmt_desc with
  | Basic (FieldRead read) ->
      let loc = stmt.stmt_loc in
      let* resource, _ = fractional_field ~loc read.field_read_field in
      let* lhs = Rewriter.find read.field_read_lhs in
      let+ lhs = Rewriter.Symbol.reify_var_decl lhs in
      let held = held_chunk ~loc resource read.field_read_ref in
      let access_loc =
        Loc.merge
          (Expr.to_loc read.field_read_ref)
          (QualIdent.to_loc read.field_read_field)
      in
      let permission =
        check Permission access_loc
          "Could not assert sufficient permissions to access this field"
          (has_permission ~loc resource held Gt (Expr.mk_real ~loc 0.))
      in
      let value = QualIdent.append resource.ra Predefs.lib_frac_chunk_destr1_ident in
      Stmt.mk_block_stmt ~loc
        [
          Stmt.mk_assert_spec ~loc permission;
          Stmt.mk_assign ~loc ~is_init:read.field_read_is_init [ read.field_read_lhs ]
            (Expr.mk_app ~loc ~typ:lhs.var_type (DataDestr value) [ held ]);
        ]
  | _ -> Rewriter.Stmt.descend stmt ~f:lower_reads

type write = { resource : ResourceDescriptor.t; checks : Stmt.spec list; chunk : Expr.t }

let prepare_write ~loc (write : Stmt.field_write_desc) =
  let open Rewriter.Syntax in
  let+ resource, constrained = fractional_field ~loc write.field_write_field in
  let full = Expr.mk_real ~loc 1. in
  let held = held_chunk ~loc resource write.field_write_ref in
  let permission =
    check Permission loc "Could not assert sufficient permissions to assign this field"
      (has_permission ~loc resource held Geq full)
  in
  let chunk =
    Expr.mk_app ~loc ~typ:resource.element_type
      (DataConstr (chunk_constructor resource))
      [ write.field_write_val; full ]
  in
  let checks =
    if constrained then
      let valid = Expr.mk_app ~loc ~typ:Type.bool (Var resource.valid) [ chunk ] in
      [
        permission;
        check Frame_preserving_update loc
          "The value written may not satisfy the constraint of this field" valid;
      ]
    else [ permission ]
  in
  { resource; checks; chunk }
