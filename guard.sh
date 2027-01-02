#!/usr/bin/env bash
# loops guarded by `0 <` and by `= 0`, nothing shared; his main, unchanged
set -uo pipefail; . kit/sha.sh; cd svm; git fetch -q https://github.com/aeyakovenko/lean-svm.git $main; git checkout -q -f $main; git log -1 --format=%H
cp ../kit/Guard.lean LeanSVM/Verify/; lake build lean-svm LeanSVM.Verify.Guard > /tmp/b.log 2>&1 || { grep -a "error" -A12 /tmp/b.log | head -60; exit 1; }
mkdir -p out
for n in cancelEight selfSub plain; do s=$SECONDS; lake env .lake/build/bin/lean-svm certify LeanSVM.Verify.Guard Guard.$n --kernel-proof > out/$n.log 2>&1; c=$?
echo "== main $n rc=$c $((SECONDS-s)) s"; grep -a "axioms\|kernel-proof FAIL" out/$n.log | cut -c1-200; grep -a "error" out/$n.log | cut -c200-420 | head -2; done; true
