# dump.sh TREE: (entry, sha, kind, name, type[, value of a def]) of every constant of every passing certificate
set -euo pipefail
t=$1; R=$PWD; mkdir -p out/parts
export ELAN_TOOLCHAIN=$(cat $t/lean-toolchain)
(cd $t && lake build lean-svm > /dev/null && rm -rf .lake/build/cert-cache && bash scripts/check-certify-kernel.sh > ../out/$t.log 2>&1) || { tail -30 out/$t.log; exit 1; }
LP=$(cd $t && lake env printenv LEAN_PATH); BIN=$(cd $t && lake env lean --print-prefix)/bin/lean
n=0
for d in $t/.lake/build/cert-cache/*/*/; do
  d=$(cd $d && pwd); oleans=$(cd $d && ls *.olean 2>/dev/null | sed 's/\.olean$//' | paste -sd, - || true)
  m=$(echo "$oleans" | tr , '\n' | grep -xE 'LsvmKernelCert_[0-9a-f]+' || true); [ -n "$m" ] || continue
  n=$((n+1)); e=$(basename $d | sed 's/_[0-9]*$//'); s=$(basename $(dirname $d))
  LEAN_PATH=$LP $BIN --run ci/v/dump.lean $d $m $e $s $oleans out/parts/$n > out/parts/$n.sum &
  [ $((n % 3)) != 0 ] || wait
done
wait
[ $(ls out/parts/*.sum | wc -l) = $n ] && [ $(cat out/parts/*.sum | grep -c "mods=") = $n ] || { echo "FAIL: a dump did not finish"; exit 1; }
cat out/parts/*.all | LC_ALL=C sort -u | zstd -3 -o out/$t.all.zst
python3 -I ci/v/text.py $t/.lake/build/cert-cache /tmp/$t.text
LC_ALL=C sort /tmp/$t.text | zstd -3 -o out/$t.text.zst
grep -h 'mods=' out/parts/*.sum | awk -F'[\t=]' -v n=$n '{m+=$3; th+=$5; al+=$7} END{printf "certs=%d modules=%d thms=%d decls=%d\n", n, m, th, al}' | tee out/$t.count
rm -rf out/parts
