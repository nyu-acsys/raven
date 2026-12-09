open Base
open Raven.Util.CongruenceClosure

let () =
  let t = empty String.comparator in
  let t, a = intern t "a" [] in
  let t, b = intern t "b" [] in
  let t, c = intern t "c" [] in
  let t, fa = intern t "f" [ a ] in
  let t, fb = intern t "f" [ b ] in
  let t, ga = intern t "g" [ fa; a ] in
  let t, gb = intern t "g" [ fb; b ] in
  let t = separate t ga c in
  let left = equate t a b in
  let right = equate t b c in
  assert (Poly.equal (relate left ga gb) Equal);
  assert (Poly.equal (relate left gb c) Distinct);
  assert (Poly.equal (relate right ga b) Distinct);
  assert (Poly.equal (relate t ga gb) Unknown);
  assert (Poly.equal (relate right fa fb) Unknown);
  let left, fc = intern left "f" [ c ] in
  let left, gc = intern left "g" [ fc; c ] in
  let left = equate left b c in
  assert (Poly.equal (relate left gc gb) Equal);
  assert (Poly.equal (relate left gc c) Distinct);
  let from_lookup = Option.value_exn (lookup left "g" [ fa; c ]) in
  assert (Poly.equal (relate left from_lookup gc) Equal);
  (* A class may be used by one of its own terms. *)
  let left = equate left a fa in
  let left, ffa = intern left "f" [ fa ] in
  assert (Poly.equal (relate left ffa a) Equal);
  assert (Option.is_none (lookup right "f" [ ga ]))
