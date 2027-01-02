#!/usr/bin/env bash
set -uo pipefail
BIN=.lake/packages/lean-svm/.lake/build/bin/lean-svm; R=$PWD; mkdir -p out
for i in 1 2 3; do gh run download 53266964236 -R "$GITHUB_REPOSITORY" -n ptree-main && break; sleep 20; done
tar -I zstd -xf tree-main.tar.zst; rm tree-main.tar.zst; cd main; git -C .lake/packages/lean-svm log -1 --format=%H
cp $R/kit/LoopRepro.lean Percolator/LoopRepro.lean; cp $R/kit/Dump.lean Dump.lean
go() { lake build Percolator.PropAmm Percolator.LoopRepro lean-svm:lean-svm > $R/out/build-$1.log 2>&1 || tail -40 $R/out/build-$1.log
  lake env lean --run Dump.lean Percolator.PropAmm Percolator.PropAmm.entry > $R/out/prop-$1.txt 2>&1
  echo "=== $1 PropAmm"; grep -c DECL $R/out/prop-$1.txt; grep "^DECL" $R/out/prop-$1.txt | grep -i "step\|quote"
  for e in one named plain; do lake env lean --run Dump.lean Percolator.LoopRepro Percolator.LoopRepro.$e > $R/out/$e-$1.txt 2>&1
    timeout 900 lake env $BIN certify Percolator.LoopRepro Percolator.LoopRepro.$e --kernel-proof > $R/out/$e-$1.log 2>&1; echo "== $1 $e rc=$?"; grep -a "kernel-proof PASS\|FAIL\|error" $R/out/$e-$1.log | cut -c1-250; done; }
go after
( cd .lake/packages/lean-svm; sed -i 's/decide := true, instances := true/decide := true/' LeanSVM/Verify/DslEvent.lean LeanSVM/Verify/DslGenericEntry.lean; git diff --stat )
go before
