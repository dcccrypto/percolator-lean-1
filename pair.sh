#!/usr/bin/env bash
# the issue's program and the new test, with the repair and with the old MeaningGen.lean
. kit/sha.sh; cd svm; cp ../kit/StepsRepro.lean LeanSVM/Verify/StepsRepro.lean; git fetch -q https://github.com/aeyakovenko/lean-svm.git $old
t=LeanSVM.Verify.MeaningLoopTest; r=LeanSVM.Verify.StepsRepro; bad=0
go() { lake build lean-svm $t $r > /tmp/b.log 2>&1 || { tail -30 /tmp/b.log; exit 1; }
  for e in $t:$t.stampAfterEntry $t:$t.loopsEntry $r:StepsRepro.handlerEntry $r:StepsRepro.plainEntry; do
    lake env .lake/build/bin/lean-svm certify ${e%%:*} ${e#*:} --kernel-proof > /tmp/o.log 2>&1; c=$?; echo "== $1 ${e##*.} rc=$c"; grep -a "axioms\|kernel-proof PASS\|FAIL" /tmp/o.log | cut -c1-300
    w=$2; [ ${e##*.} = loopsEntry ] && w=0; [ $c = $w ] || bad=1; done; }
go repair 0; git checkout -q $old -- LeanSVM/Compiler/MeaningGen.lean; go old 1; exit $bad
