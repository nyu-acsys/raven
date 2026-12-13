open Base
module R = Raven_api

let loc = R.Loc.none
let id text = R.Ident.make ~loc text
let name ?(path = []) text = R.Name.make ~loc ~path text
let proc text body = R.Member.callable (R.Callable.proc ~loc (id text) body)

(* An interface with an abstract functor member, which an implementation defines, if
   [defined], and a functor applies. *)
let program ~defined =
  let params = [ (id "X", name "Arg") ] in
  let x = [ R.Type.named ~loc (name "X") [] ] in
  R.Program.make ~loc
    [
      R.Member.module_ ~loc ~interface:true (id "Arg") [ proc "arg" None ];
      R.Member.module_ ~loc ~interface:true (id "Lifting")
        [
          R.Member.module_ ~loc ~interface:true ~params (id "Lifted")
            [ proc "lifted" None ];
          R.Member.functor_member ~loc ~params (id "Lift") (name "Lifted", x);
        ];
      R.Member.module_ ~loc
        ~implements:[ (name "Lifting", []) ]
        (id "Impl")
        (if defined then
           [
             R.Member.module_ ~loc ~params
               ~implements:[ (name "Lifted", x) ]
               (id "Lift")
               [
                 proc "lifted"
                   (Some
                      [
                        R.Stmt.call ~loc
                          (R.Expr.call ~loc (name ~path:[ "Impl"; "Lift"; "X" ] "arg") []);
                      ]);
               ];
           ]
         else []);
      R.Member.module_ ~loc
        ~implements:[ (name "Arg", []) ]
        (id "A")
        [ proc "arg" (Some []) ];
      R.Member.module_ ~loc
        ~params:[ (id "L", name "Lifting") ]
        (id "User")
        [
          R.Member.instance ~loc
            ~def:(name ~path:[ "User"; "L" ] "Lift", [ R.Type.named ~loc (name "A") [] ])
            (id "Applied")
            (name ~path:[ "User"; "L" ] "Lift");
          proc "use"
            (Some
               [
                 R.Stmt.call ~loc
                   (R.Expr.call ~loc (name ~path:[ "User"; "Applied" ] "lifted") []);
               ]);
        ];
      R.Member.instance ~loc
        ~def:(name "User", [ R.Type.named ~loc (name "Impl") [] ])
        (id "Used") (name "User");
    ]

let () =
  let result = R.verify (program ~defined:true) in
  if not result.verified then
    failwith
      (String.concat ~sep:"\n" (List.map result.diagnostics ~f:R.Diagnostic.to_string));
  let result = R.verify (program ~defined:false) in
  assert (not result.verified)
