#!/usr/bin/env bash
# which programs does each side accept, and which node the independent check refuses; $1 = base, or a pull request put on top
set -uo pipefail; . kit/sha.sh; cd svm
if [ "$1" = own ]; then git apply ../kit/own.patch || exit 1; git status --short
elif [ "$1" != base ]; then git fetch -q https://github.com/aeyakovenko/lean-svm.git "pull/$1/head" main; h=$(git ls-remote https://github.com/aeyakovenko/lean-svm.git "refs/pull/$1/head" | cut -f1); m=$(git merge-base "$h" $base)
  git diff "$m" "$h" -- LeanSVM | git apply -3 || exit 1; git status --short; fi
cp ../kit/Combo.lean ../kit/Ceil.lean LeanSVM/Verify/; cp ../kit/Diag.lean Diag.lean
printf '\n[[lean_exe]]\nname = "diag"\nroot = "Diag"\nsupportInterpreter = true\n' >> lakefile.toml
time lake build LeanSVM.Verify.Combo LeanSVM.Verify.Ceil diag > /tmp/b.log 2>&1 || { grep -a "error" -A12 /tmp/b.log | head -80; exit 1; }
mkdir -p out; for e in Combo.c_Ps Combo.c_P Combo.c_Ms Combo.c_PP Combo.c_Pa Combo.c_pa Combo.c_PM Combo.c_PMatw Combo.c_MM CeilProbe.out CeilProbe.floor CeilProbe.tailValue CeilProbe.nested CeilProbe.flatOut; do timeout 300 .lake/build/bin/diag $e > out/$e.txt 2>&1 & done; wait
grep -h "##\|rror" out/*.txt | sed 's/^/== /' | cut -c1-300; cat out/*.txt
