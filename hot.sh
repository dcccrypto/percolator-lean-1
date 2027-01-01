#!/usr/bin/env bash
# which steps of the proofs on the longest import chain the kernel spends its time on (his main as it is)
set -uo pipefail
O=$PWD/out; mkdir -p $O
git clone -q https://github.com/aeyakovenko/percolator-lean.git src; cd src; git checkout -q 01a93dd3
lscpu | grep 'Model name' | tee $O/cpu.txt
P=Percolator
if [ $1 = proofs ]; then mods="$P.Core.Proofs.TradeSentence8 $P.Core.Compiled.Trade $P.Core.Compiled.Takeover $P.Core.Proofs.TradeSentences $P.Core.Proofs.TradeSignedDone"
else mods="$P.Core.Proofs.MakerIsSafeExample $P.Core.Proofs.TradeOp23Answered $P.Matchers.Proofs.PropAmmTradeExample $P.Matchers.Proofs.LimitBookTradeExample $P.Core.Proofs.TradeOp23Example"; fi
s=$(date +%s); lake build $mods; echo "TIME build $(( $(date +%s)-s )) s"
mkdir -p /tmp/h; cp ../kit/Hot.lean /tmp/h/Hot.lean
lake env lean -R /tmp/h -o /tmp/h/Hot.olean /tmp/h/Hot.lean || exit 1
(cd ..; tar -I "zstd -T0 -3" -cf src-$1.tar.zst src) &
run() {
  m=$1
  printf 'import Hot\nimport %s\n#hot %s 700\n' $m $m > /tmp/h/run-$m.lean
  LP=$(lake env printenv LEAN_PATH)
  LEAN_PATH=$LP:/tmp/h timeout 1500 lake env bash -c "LEAN_PATH=$LP:/tmp/h lean -j1 /tmp/h/run-$m.lean" > $O/hot-$m.txt 2>&1
  tail -1 $O/hot-$m.txt
}
export -f run; export O
echo $mods | tr ' ' '\n' | xargs -P 2 -I{} bash -c 'run {}'
wait
[ $(grep -l "^TOTAL" $O/hot-*.txt | wc -l) = $(wc -w <<<"$mods") ] || { echo "a module was not measured"; exit 1; }
