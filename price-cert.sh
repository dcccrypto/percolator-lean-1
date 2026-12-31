#!/usr/bin/env bash
# His `certify --kernel-proof` on the price entry alone, without and with the change.
set -uo pipefail
W=$GITHUB_WORKSPACE; O=$W/out; mkdir -p $O
cd $W/src
command -v /usr/bin/time >/dev/null || sudo apt-get install -y time
lake build lean-svm:lean-svm Percolator.Core.Program 2>&1 | tail -3
bin=.lake/packages/lean-svm/.lake/build/bin/lean-svm
one() {
  lake build Percolator.Core.Program 2>&1 | tail -1
  /usr/bin/time -o $O/$1.time -f '%es %MkB' timeout 3600 lake env $bin certify Percolator.Core.Program Percolator.Core.Impl.NewPrice.priceEntry --kernel-proof --jobs 4 > $O/$1.log 2>&1
  echo "$1 exit $? $(tail -1 $O/$1.time)" | tee -a $O/summary.txt
  grep -E 'kernel-proof|SHA-256|: error' $O/$1.log | head -8 | cut -c1-300 | tee -a $O/summary.txt
}
one price-old
python3 -B $W/kit/change.py .
one price-new
