  $ raven --shh au_aliases.rav
  Verification successful.

Copies of the token use the same scalar chunk, including after a cut.

  $ for member in assignment_alias alias_through_cut; do
  >   raven --shh --verbosity=debug --only="$member" au_aliases.rav > /dev/null 2>&1 || exit 1
  >   grep -Fq '$scalar$Chunk' log.smt2 || exit 1
  >   if grep -Fq '(store ' log.smt2; then echo "Unexpected store in $member"; fi
  > done
