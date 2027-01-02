#!/usr/bin/env bash
# a compiled loop that is not the one of the source must not get through
set -uo pipefail; cd svm; cp ../kit/SharedRepro.lean LeanSVM/Verify/; python3 ../kit/tamper.py
r=LeanSVM.Verify.SharedRepro; lake build lean-svm $r > /tmp/b.log 2>&1 || { grep -a error -A12 /tmp/b.log | head -60; exit 1; }
bad=0; mkdir -p out
for e in plusOne minusOne; do for t in 0:fresh 1:fresh 2:fresh 3:fresh 1:stale 2:stale 3:stale; do
  f=out/$e-${t/:/-}; TAMPER=${t%:*} MODE=${t#*:} lake env .lake/build/bin/lean-svm read-back $r SharedRepro.$e $f.lean > $f.unread 2>&1; c=$?
  grep -q "NOT TAMPERED" $f.unread && { echo "== $e $t NOT TAMPERED"; bad=1; continue; }
  l=-; [ -e $f.lean ] && { timeout 1500 lake env lean $f.lean > $f.log 2>&1; l=$?; }
  got=refused; [ $c = 0 ] && [ $l = 0 ] && ! grep -q "not read" $f.unread && grep -q "theorem meaningCorrespondence" $f.lean && got=passes
  want=refused; [ ${t%:*} = 0 ] && want=passes; m=ok; [ $got = $want ] || { m=UNEXPECTED; bad=1; }
  echo "== $e tamper $t $got read=$c lean=$l ($m)"; head -2 $f.unread | cut -c1-250; grep -a error $f.log 2>/dev/null | head -2 | cut -c1-250
done; done; exit $bad
