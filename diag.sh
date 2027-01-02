#!/usr/bin/env bash
# which part of the independent check refuses, and at which node; his main
set -uo pipefail; . kit/sha.sh; cd svm
cp ../kit/Combo.lean ../kit/Ceil.lean LeanSVM/Verify/; lake build LeanSVM.Compiler.LowerTrace LeanSVM.Verify.Combo LeanSVM.Verify.Ceil > /tmp/b.log 2>&1 || { grep -a "error" -A12 /tmp/b.log | head -60; exit 1; }
mkdir -p out; timeout 1500 lake env lean ../kit/Diag.lean 2>&1 | tee out/diag.txt
