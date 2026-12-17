(* A pattern variable matches only expressions of its type, up to type aliases. *)

open Base
open Raven
open Ast

let printers =
  let (module Extension) = Ext.module_map Ext.ProphecyExt in
  Rewriter.printers_of_ext_hooks (Ext.to_ext_hooks (module Extension : ExtApi.Ext))

let decl name typ =
  Type.mk_var_decl ~loc:Util.Loc.dummy (Ident.make Util.Loc.dummy name 0) typ

let int_set = Type.set_typed Type.int

let matches ?expand pattern_vars pattern expr =
  Option.is_some
    (Backend.ExpressionMatching.match_up_expr ?expand ~printers pattern expr pattern_vars)

let x = decl "x" Type.int
let y = decl "y" Type.int
let pattern = Expr.mk_eq (Expr.from_var_decl x) (Expr.from_var_decl y)

(* x == y matches i == j for integers i, j. *)
let () =
  let i = Expr.from_var_decl (decl "i" Type.int) in
  let j = Expr.from_var_decl (decl "j" Type.int) in
  assert (matches [ x; y ] pattern (Expr.mk_eq i j))

(* x == y does not match s == t for sets s, t. *)
let () =
  let s = Expr.from_var_decl (decl "s" int_set) in
  let t = Expr.from_var_decl (decl "t" int_set) in
  assert (not (matches [ x; y ] pattern (Expr.mk_eq s t)))

(* With x of an alias of Int, x == y matches i == j once the alias is expanded. *)
let () =
  let alias = Type.var (QualIdent.from_ident (Ident.make Util.Loc.dummy "Word" 0)) in
  let expand typ = if Type.equal typ alias then Type.int else typ in
  let x = decl "x" alias in
  let pattern = Expr.mk_eq (Expr.from_var_decl x) (Expr.from_var_decl y) in
  let i = Expr.from_var_decl (decl "i" Type.int) in
  let j = Expr.from_var_decl (decl "j" Type.int) in
  assert (not (matches [ x; y ] pattern (Expr.mk_eq i j)));
  assert (matches ~expand [ x; y ] pattern (Expr.mk_eq i j))
