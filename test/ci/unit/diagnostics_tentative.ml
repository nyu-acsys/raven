open Base
open Raven.Util

let error line : Error.t list =
  [ (Error.Verification Error.Permission, Loc.dummy, "error " ^ Int.to_string line) ]

let () =
  (* A tentative run records past the limit, and its warnings wait for the commit. *)
  let d = Diagnostics.create ~max_errors:1 ~collect_warnings:true () in
  let t = Diagnostics.tentative d in
  Diagnostics.record_error t (error 1);
  Diagnostics.record_error t (error 2);
  Diagnostics.warning t Loc.dummy "tentative warning";
  assert (Diagnostics.error_count t = 2 && not t.aborted);
  assert (List.is_empty (Diagnostics.warnings d) && Diagnostics.error_count d = 0);
  (* Committing applies the limit and keeps the warnings. *)
  Diagnostics.commit d ~tentative:t;
  assert (Diagnostics.error_count d = 1 && d.aborted);
  assert (List.length (Diagnostics.warnings d) = 1);
  (* A discarded tentative run leaves nothing behind. *)
  let d = Diagnostics.create () in
  let t = Diagnostics.tentative d in
  Diagnostics.record_error t (error 3);
  assert (not (Diagnostics.has_errors d))
