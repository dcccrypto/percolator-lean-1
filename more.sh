#!/usr/bin/env bash
# the reviewer's programs, each with what it expects; side new or base
set -uo pipefail
side=$1 part=$2 parts=$3 cnt=0; cd svm; cp ../kit/SharedReview.lean LeanSVM/Verify/; cp ../kit/gen/$side.lean LeanSVM/Compiler/MeaningGen.lean
m=LeanSVM.Verify.SharedReview; lake build lean-svm $m > /tmp/b.log 2>&1 || { grep -a "error" -A12 /tmp/b.log | head -80; exit 1; }
mkdir -p out; bad=0
while read -r n want; do cnt=$((cnt + 1)); [ $((cnt % parts)) = $part ] || continue; s=$SECONDS
  timeout 1500 bash ../kit/cap.sh lake env .lake/build/bin/lean-svm certify $m SharedReview.$n --kernel-proof > out/$n.log 2>&1 < /dev/null; c=$?
  got=refused; [ $c = 0 ] && grep -aq "kernel-proof PASS" out/$n.log && got=passes
  w=ok; [ $side = base ] || [ $got = $want ] || { w=UNEXPECTED; bad=1; }
  echo "== $side $n $got want=$want rc=$c $((SECONDS-s)) s ($w)"; grep -a "axioms\|error\|FAIL" out/$n.log | cut -c1-250 | head -4
done < <(python3 - <<'P'
import re
want=None
for l in open('../kit/SharedReview.lean'):
    m=re.match(r'-- expect: (passes|refused)',l)
    if m: want=m[1]
    m=re.match(r'def (\w+) \(input : Ptr\) : SolanaM Unit',l)
    if m and want: print(m[1],want); want=None
P
)
exit $bad
