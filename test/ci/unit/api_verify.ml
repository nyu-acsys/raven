(* Builds programs through the API, as a front end does, prints and verifies them. The
   locations are those of a source in another language, here lines of `incr.ml`. *)

open Raven_api

let line n =
  let pos = { Lexing.pos_fname = "incr.ml"; pos_lnum = n; pos_bol = 0; pos_cnum = 0 } in
  Loc.make pos pos

let name s = Name.make ~loc:Loc.none s
let ident s = Ident.make ~loc:Loc.none s

(* field f: Int
   proc incr(x: Ref) requires own(x.f, 0, 1.0) ensures own(x.f, result, 1.0)
   { x.f := 1; } *)
let program ~result =
  let x = Expr.var ~loc:(line 3) (name "x") in
  let own loc v =
    Expr.own ~loc [ Expr.field ~loc x (name "f"); Expr.int ~loc v; Expr.real ~loc 1.0 ]
  in
  let incr =
    Callable.proc ~loc:(line 2)
      ~formals:[ Var.make ~loc:(line 2) (ident "x") (Type.ref ~loc:(line 2)) ]
      ~requires:[ Spec.make (own (line 2) 0) ]
      ~ensures:[ Spec.make (own (line 2) result) ]
      (ident "incr")
      (Some
         [
           Stmt.assign ~loc:(line 3)
             [ Expr.field ~loc:(line 3) x (name "f") ]
             (Stmt.expr_rhs (Expr.int ~loc:(line 3) 1));
         ])
  in
  Program.make ~loc:(line 1)
    [
      Member.field ~loc:(line 1) (ident "f") (Type.int ~loc:(line 1));
      Member.callable incr;
    ]

let report_result result =
  Printf.printf "verified: %b\n" result.verified;
  List.iter
    (fun (d : Diagnostic.t) ->
      Printf.printf "%s at line %d: %s\n"
        (match d.code with Some code -> Diagnostic.code_name code | None -> "no code")
        (Loc.start d.loc).pos_lnum d.message)
    result.diagnostics

let report program =
  print_endline (Program.to_string program);
  report_result (verify program)

(* The programs above, by symbolic execution. *)
let report_symbolic program =
  let options = { default_options with backend = Symbolic { joins = false } } in
  report_result (verify ~options program)

(* type S = data { case some(v: Int); case none }
   proc get(s: S) returns (r: Int)
     ensures r == match s { case some(v) => v case none => 0 }
   { match s { case some(v) => { r := v; } case none => { r := 0; } } } *)
let matching =
  let l = line 5 in
  let s = Expr.var ~loc:l (name "s") and r = Expr.var ~loc:l (name "r") in
  let v = Expr.var ~loc:l (name "v") in
  let some = ident "some" and none = ident "none" in
  let data =
    Type.data ~loc:l
      [
        Type.variant ~loc:l some [ (ident "v", Type.int ~loc:l) ];
        Type.variant ~loc:l none [];
      ]
  in
  let value =
    Expr.match_ ~loc:l s
      [ (Case (some, [ ident "v" ]), v); (Case (none, []), Expr.int ~loc:l 0) ]
  in
  let assign e = Stmt.assign ~loc:l [ r ] (Stmt.expr_rhs e) in
  let get =
    Callable.proc ~loc:l
      ~formals:[ Var.make ~loc:l (ident "s") (Type.named ~loc:l (name "S") []) ]
      ~returns:[ Var.make ~loc:l (ident "r") (Type.int ~loc:l) ]
      ~ensures:[ Spec.make (Expr.binary ~loc:l Eq r value) ]
      (ident "get")
      (Some
         [
           Stmt.match_ ~loc:l s
             [
               (Expr.Case (some, [ ident "v" ]), [ assign v ]);
               (Expr.Case (none, []), [ assign (Expr.int ~loc:l 0) ]);
             ];
         ])
  in
  Program.make ~loc:l [ Member.type_ ~loc:l (ident "S") (Some data); Member.callable get ]

(* free module Trusted { free val zero: Int := 0 }, printed trusted as it is built. *)
let trusted =
  let l = line 6 in
  Program.make ~loc:l
    [
      Member.free
        (Member.module_ ~loc:l (ident "Trusted")
           [
             Member.value ~loc:l ~typ:(Type.int ~loc:l) (ident "zero")
               (Some (Expr.int ~loc:l 0));
           ]);
    ]

(* opaque func inc(x: Int) returns (r: Int) { x + 1 }
   lemma step() ensures inc(1) == 2 { reveal inc; } *)
let opaque ~revealed =
  let l = line 7 in
  let int = Expr.int ~loc:l in
  let inc =
    Callable.func ~loc:l ~opaque:true
      ~formals:[ Var.make ~loc:l (ident "x") (Type.int ~loc:l) ]
      ~returns:[ Var.make ~loc:l (ident "r") (Type.int ~loc:l) ]
      (ident "inc")
      (Some (Expr.binary ~loc:l Plus (Expr.var ~loc:l (name "x")) (int 1)))
  in
  let step =
    Callable.proc ~loc:l ~kind:Lemma
      ~ensures:
        [
          Spec.make
            (Expr.binary ~loc:l Eq (Expr.call ~loc:l (name "inc") [ int 1 ]) (int 2));
        ]
      (ident "step")
      (Some (if revealed then [ Stmt.reveal ~loc:l (name "inc") ] else []))
  in
  Program.make ~loc:l [ Member.callable inc; Member.callable step ]

let () =
  Printf.printf "raven-ivl.api version %d\n\n" version;
  report (program ~result:1);
  print_newline ();
  report (program ~result:2);
  print_newline ();
  print_endline "By symbolic execution:";
  report_symbolic (program ~result:1);
  report_symbolic (program ~result:2);
  print_newline ();
  report matching;
  print_newline ();
  report trusted;
  print_newline ();
  report (opaque ~revealed:true);
  print_newline ();
  report (opaque ~revealed:false)
