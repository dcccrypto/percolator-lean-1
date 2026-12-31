#!/usr/bin/env bash
# Where the time of the slow modules on the long build paths goes. Each is checked alone.
set -uo pipefail
W=$GITHUB_WORKSPACE; O=$W/out; mkdir -p $O
cd $W/src
command -v /usr/bin/time >/dev/null || sudo apt-get install -y time
one() {
  local m=$1 f=${1//.//}.lean
  local imports=$(sed -nE 's/^import ([A-Za-z0-9_.]+).*/\1/p' $f)
  lake build $imports > $O/build-$m.log 2>&1 || { echo "$m imports failed"; tail -5 $O/build-$m.log; return; }
  /usr/bin/time -o $O/$m.time -f '%es wall %Us user %MkB' lake env lean -Dprofiler=true -Dprofiler.threshold=500 $f > $O/$m.prof 2>&1
  echo "== $m exit $? $(cat $O/$m.time)"
  grep -A20 'cumulative profiling' $O/$m.prof | head -25
}
P=Percolator.Core.Proofs; M=Percolator.Matchers.Proofs
for m in $P.TradeSentence8 $P.TradeOp23Answered $P.MakerIsSafeExample $P.StoryCrashEnd $P.StoryEmptySide $M.PropAmmTradeExample $M.LimitBookTradeExample; do one $m; done
