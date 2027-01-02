#!/usr/bin/env bash
# side: new (repair on #341), base (#341 alone), ours (repair on d7907a48's generator), main (repair without #341)
set -uo pipefail
side=$1 part=$2 parts=$3 cnt=0; cd svm; cp ../kit/SharedRepro.lean LeanSVM/Verify/; python3 ../kit/climb.py > LeanSVM/Verify/SharedHand.lean
cp ../kit/gen/$side.lean LeanSVM/Compiler/MeaningGen.lean
l=LeanSVM.Verify.MeaningLoopTest; h=LeanSVM.Verify.StepHandlerTest; r=LeanSVM.Verify.SharedRepro; w=LeanSVM.Verify.SharedHand
s=$SECONDS; lake build lean-svm $l $h $r $w > /tmp/b.log 2>&1 || { grep -a "error" -A12 /tmp/b.log | head -80; exit 1; }; echo "built $((SECONDS-s)) s"
bin=.lake/build/bin/lean-svm; mkdir -p out; bad=0
loops="$r:SharedRepro.plusOne $r:SharedRepro.minusOne $r:SharedRepro.alone $r:SharedRepro.twice $r:SharedRepro.twoArgs $r:SharedRepro.nested $r:SharedRepro.capturedOne $l:$l.plusOne $l:$l.minusOne $l:$l.oneAlone $l:$l.plusTwice $l:$l.sharedArgs $h:$h.marksNextEntry"
hand="$w:SharedHand.climbOnly $w:SharedHand.sinkOnly $w:SharedHand.halveOnly $l:$l.climbEntry"
go() { # expectation, programs
  local want=$1; shift
  for e in "$@"; do cnt=$((cnt + 1)); [ $((cnt % parts)) = "$part" ] || continue; n=${e##*:}; s=$SECONDS
    lake env $bin build ${e%%:*} $n -o out/$n.so > /tmp/so.log 2>&1 || tail -3 /tmp/so.log
    timeout 1500 bash ../kit/cap.sh lake env $bin certify ${e%%:*} $n --kernel-proof > out/$n.log 2>&1; c=$?
    got=refused; [ $c = 0 ] && grep -aq "kernel-proof PASS" out/$n.log && got=passes
    m=ok; [ $want = any ] || [ $got = $want ] || { m=UNEXPECTED; bad=1; }
    echo "== $side $n $got rc=$c $((SECONDS-s)) s ($m) $(sha256sum out/$n.so | cut -c1-16)"
    grep -a "axioms\|error\|FAIL" out/$n.log | cut -c1-220 | head -4; done; }
case $side in new|ours) go passes $loops $hand;; base) go refused $loops $hand;; main) go any $loops; go passes $hand;; esac
if [ $side = ours ]; then go any $l:$l.shiftedEntry; else go $([ $side = main ] && echo refused || echo passes) $l:$l.shiftedEntry $h:$h.marksEntry; fi
go passes $l:$l.loopsEntry $l:$l.searchEntry
go refused $r:SharedRepro.byTwo $l:$l.seekZeroEntry
exit $bad
