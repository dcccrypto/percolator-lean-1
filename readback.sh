#!/usr/bin/env bash
# His scripts/check-read-back.sh, without and with the change: the price entry, then all of Core.
set -uo pipefail
W=$GITHUB_WORKSPACE; O=$W/out; mkdir -p $O
cd $W/src
lake build lean-svm:lean-svm LeanSVM Percolator.Core.Program 2>&1 | tail -3
export LEAN_SVM=$PWD/.lake/packages/lean-svm/.lake/build/bin/lean-svm
rb=$PWD/.lake/packages/lean-svm/scripts/check-read-back.sh
one() { # name entry
  local a=$(date +%s)
  READ_BACK_WORK=$PWD/.lake/build/rb-$1 LEAN_NUM_THREADS=4 timeout 3000 bash $rb Percolator.Core.Program $2 > $O/$1.log 2>&1
  local rc=$?
  echo "$1 exit $rc $(( $(date +%s) - a ))s" | tee -a $O/summary.txt
  tail -40 $O/$1.log | cut -c1-260 | tee -a $O/summary.txt
  cp .lake/build/rb-$1/*.log $O/ 2>/dev/null || true
}
one price-old Percolator.Core.Impl.NewPrice.priceEntry
python3 -B $W/kit/change.py .
lake build Percolator.Core.Program 2>&1 | tail -1
one price-new Percolator.Core.Impl.NewPrice.priceEntry
git checkout -q Percolator && lake build Percolator.Core.Program 2>&1 | tail -1
one core-old Percolator.Core.program
python3 -B $W/kit/change.py .
lake build Percolator.Core.Program 2>&1 | tail -1
one core-new Percolator.Core.program
