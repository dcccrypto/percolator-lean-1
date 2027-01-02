#!/usr/bin/env bash
# side: new (with the repair), base (his main)
set -uo pipefail
side=$1 part=$2 parts=$3 cnt=0; cd svm; cp ../kit/SharedRepro.lean ../kit/SharedReview.lean LeanSVM/Verify/; python3 ../kit/climb.py > LeanSVM/Verify/SharedHand.lean
cp ../kit/gen/$side.lean LeanSVM/Compiler/MeaningGen.lean
l=LeanSVM.Verify.MeaningLoopTest; h=LeanSVM.Verify.StepsArgumentTest; v=LeanSVM.Verify.SharedReview; r=LeanSVM.Verify.SharedRepro; w=LeanSVM.Verify.SharedHand
s=$SECONDS; lake build lean-svm $l $h $r $w $v > /tmp/b.log 2>&1 || { grep -a "error" -A12 /tmp/b.log | head -80; exit 1; }; echo "built $((SECONDS-s)) s"
bin=.lake/build/bin/lean-svm; mkdir -p out; bad=0
loops="$r:SharedRepro.plusOne $r:SharedRepro.minusOne $r:SharedRepro.alone $r:SharedRepro.twice $r:SharedRepro.twoArgs $r:SharedRepro.nested $r:SharedRepro.capturedOne $h:$h.plusOne $h:$h.minusOne $h:$h.oneAlone $h:$h.plusTwice $h:$h.sharedArgs $h:$h.handlerPlusOne"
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
rev="$v:SharedReview.joinEntry $v:SharedReview.recordEntry $v:SharedReview.tallyEntry $v:SharedReview.longEntry $v:SharedReview.answerEntry"
go $([ $side = new ] && echo passes || echo refused) $loops $hand
go $([ $side = new ] && echo passes || echo any) $rev $v:SharedReview.boundOneEntry
# the same with and without the repair
go passes $h:$h.handlerEntry $h:$h.sumEntry $h:$h.differenceEntry $l:$l.loopsEntry $l:$l.searchEntry
go refused $h:$h.productEntry $r:SharedRepro.byTwo $l:$l.seekZeroEntry $v:SharedReview.zeroSharedEntry $v:SharedReview.halfEntry
exit $bad
