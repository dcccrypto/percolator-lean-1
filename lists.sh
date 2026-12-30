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
