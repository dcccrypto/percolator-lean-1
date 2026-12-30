# run inside svm/ : lists of the three separate runs against the one umbrella
set -euo pipefail
T="LeanSVM.Svm.CheckerDeclTest LeanSVM.Svm.CheckerTest LeanSVM.Verify.DslCheckedResultTest"
i=0
for m in $T; do i=$((i+1)); echo "== $m"; lake env lean --run ../closure.lean ../out/sep$i $m; done
echo "== all three in one environment"
lake env lean --run ../closure.lean ../out/one $T
cd ../out
for f in modules names checked; do
  LC_ALL=C sort -u sep?/$f > before.$f
  LC_ALL=C sort -u one/$f > after.$f
  echo "$f: before=$(wc -l < before.$f) after=$(wc -l < after.$f) only-before=$(LC_ALL=C comm -23 before.$f after.$f | wc -l) only-after=$(LC_ALL=C comm -13 before.$f after.$f | wc -l)"
done
echo "names with differing copies, union:"; grep -P '\tDIFFER\t' one/dups | head -40 || true
# the final design: the replay plus the proofs that check_copies.lean hands to the kernel, listed by a copy of it that prints each
cd ../svm
sed 's/^      if let \.error e := env\.toKernelEnv\.addDeclCore.*/      IO.println s!"COPY {t.name}\\t{mixHash t.type.hash t.value.hash}"\n&/' scripts/check_copies.lean > /tmp/list_copies.lean
grep -c 'IO.println s!"COPY' /tmp/list_copies.lean
d=$(mktemp -d); printf 'import %s\n' $T > $d/U.lean; lake env lean -R $d -o $d/U.olean $d/U.lean
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --run /tmp/list_copies.lean U' sh $d > ../out/copies.log
cd ../out; tail -1 copies.log
sed -n 's/^COPY //p' copies.log | LC_ALL=C sort -u - after.checked > final.checked
echo "checked with the second step: before=$(wc -l < before.checked) after=$(wc -l < final.checked) only-before=$(LC_ALL=C comm -23 before.checked final.checked | wc -l) only-after=$(LC_ALL=C comm -13 before.checked final.checked | wc -l)"
[ "$(LC_ALL=C comm -23 before.checked final.checked | wc -l)" = 0 ]
cd ../svm
for m in $T; do lake env leanchecker --fresh --verbose $m; done | tee ../out/before.verbose
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; leanchecker --fresh --verbose U' sh $d | tee ../out/after.verbose
