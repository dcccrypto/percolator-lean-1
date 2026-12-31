# br.sh BRANCH [own tests...]: main merged with one branch. All proofs, the static gates, then the tests. Run inside w/svm.
name=$1; shift
git checkout -q -f --detach m/$name && git clean -fdq
echo "### $name merged=$(git rev-parse --short=8 HEAD) $(date +%T)"
lake build > $OUT/r2-$name.log 2>&1; b=$?
echo "lake build=$b $(tail -1 $OUT/r2-$name.log)"
[ $b = 0 ] || { grep -E "^error" -A8 $OUT/r2-$name.log | head -40; exit 1; }
for g in check_reach check_docs check_tactics; do python3 -B scripts/$g.py > $OUT/r2-g.log 2>&1; rc=$?; echo "$g=$rc"; [ $rc = 0 ] || tail -5 $OUT/r2-g.log; done
python3 -B scripts/verify_gate.py LeanSVM/Svm/Checker.lean LeanSVM/Svm/CheckerDeclTest.lean LeanSVM/Svm/CheckerTest.lean LeanSVM/Verify/DslCheckedResultTest.lean > $OUT/r2-g.log 2>&1; echo "verify_gate=$?"
for t in "$@"; do
  if [ "$t" = ALL ]; then a="--no-fail-fast"; else a="--test $t"; fi
  cargo test --release --manifest-path svm-runner/Cargo.toml $a > $OUT/r2-$name-$t.log 2>&1
  echo "vm tests [$t]=$?"; grep -E "^test result|FAILED|panicked|^error|^    [a-z_0-9:]+$" $OUT/r2-$name-$t.log | head -60
done
echo "### $name done $(date +%T)"
