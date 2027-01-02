#!/usr/bin/env bash
# which loops together does `certify` (no kernel proof) refuse; his main, unchanged
set -uo pipefail; . kit/sha.sh; cd svm; git fetch -q https://github.com/aeyakovenko/lean-svm.git $main; git checkout -q -f $main; git log -1 --format=%H
cp ../kit/Combo.lean LeanSVM/Verify/; lake build lean-svm LeanSVM.Verify.Combo > /tmp/b.log 2>&1 || { grep -a "error" -A12 /tmp/b.log | head -60; exit 1; }
mkdir -p out; export b=.lake/build/bin/lean-svm
xargs -P 3 -I{} bash -c 'timeout 300 lake env $b certify LeanSVM.Verify.Combo Combo.c_{} > out/{}.log 2>&1; c=$?; echo "== {} rc=$c $(grep -a "error\|rejected\|FAIL" out/{}.log | head -1 | cut -c1-200)"' < ../kit/combo.txt
lake env lean-svm 2>/dev/null | head -5; true
