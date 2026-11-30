A newly bound immutable ghost value cannot be reassigned or rebound by an unfold.

  $ dune exec -- raven --shh --typeonly ./unfold_declaration_reassign.rav > reassign.out 2>&1
  [1]
  $ grep -q 'Cannot assign to value captured' reassign.out
  $ dune exec -- raven --shh --typeonly ./unfold_declaration_rebind.rav > rebind.out 2>&1
  [1]
  $ grep -q 'Cannot assign to value captured' rebind.out

Annotations are checked against the selected existential's type.

  $ dune exec -- raven --shh --typeonly ./unfold_declaration_annotation.rav > annotation.out 2>&1
  [1]
  $ grep -q 'Type Error:' annotation.out

New declarations still select an existing existential in the predicate body.

  $ dune exec -- raven --shh --typeonly ./unfold_declaration_unknown.rav > unknown.out 2>&1
  [1]
  $ grep -q 'Could not find existential variable missing' unknown.out

Fold witnesses do not declare locals, and declaration names in one unfold must
be distinct.

  $ dune exec -- raven --shh --typeonly ./unfold_declaration_fold.rav > fold.out 2>&1
  [1]
  $ grep -qi 'Error: .*declar' fold.out
  $ dune exec -- raven --shh --typeonly ./unfold_declaration_duplicate.rav > duplicate.out 2>&1
  [1]
  $ grep -qi 'Error: .*duplicate' duplicate.out
