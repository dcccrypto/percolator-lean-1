#!/usr/bin/env bash
# $1 = repro: the small programs on main with the two lines and without them; $1 = repair: with the repair, tests and PropAmm
set -uo pipefail
. kit/sha.sh; R=$PWD; O=$R/out; mkdir -p $O; git config --global user.name x; git config --global user.email x@users.noreply.github.com
dl() { for i in 1 2 3; do gh run download $1 -R "$GITHUB_REPOSITORY" -n $2 && return; sleep 20; done; exit 1; }
try() { # label module entry...
  l=$1; m=$2; shift 2; for e in "$@"; do s=$SECONDS; timeout 3000 lake env $BIN certify $m $e --kernel-proof > $O/$l-${e##*.}.log 2>&1; r=$?
  echo "== $l ${e##*.} rc=$r $((SECONDS-s)) s $(grep -a 'kernel-proof PASS\|FAIL\|error\|no counter' $O/$l-${e##*.}.log | head -2 | tr '\n' ' ' | cut -c1-420)"; done; }
if [ $1 != prop ]; then
  dl 53278461218 svm-new; tar -I zstd -xf svm.tar.zst; rm svm.tar.zst; cd svm; BIN=.lake/build/bin/lean-svm
  git fetch -q https://github.com/aeyakovenko/lean-svm.git $main; git checkout -q -f FETCH_HEAD; git log --oneline -1
  cp $R/kit/StepsRepro.lean LeanSVM/Verify/StepsRepro.lean
  E="StepsRepro.handlerEntry StepsRepro.prefixEntry StepsRepro.plainEntry"
  b() { lake build lean-svm "$@" > $O/build.log 2>&1 || { grep -a "error" -A12 $O/build.log | head -60; exit 1; }; }
  if [ $1 = repro ]; then
    b LeanSVM.Verify.StepsRepro; try after LeanSVM.Verify.StepsRepro $E
    sed -i 's/decide := true, instances := true/decide := true/' LeanSVM/Verify/DslEvent.lean LeanSVM/Verify/DslGenericEntry.lean; git diff --stat
    b LeanSVM.Verify.StepsRepro; try before LeanSVM.Verify.StepsRepro $E
  else
    git apply $R/kit/loop.patch || exit 1
    b LeanSVM.Verify.StepsRepro LeanSVM.Verify.MeaningLoopTest; try repair LeanSVM.Verify.StepsRepro $E
    try repair LeanSVM.Verify.MeaningLoopTest LeanSVM.Verify.MeaningLoopTest.{stampAfterEntry,loopsEntry,searchEntry,pairsEntry}
  fi
else
  dl 53266964236 ptree-main; tar -I zstd -xf tree-main.tar.zst; rm tree-main.tar.zst; cd main; BIN=.lake/packages/lean-svm/.lake/build/bin/lean-svm
  git -C .lake/packages/lean-svm log -1 --format=%H; git -C .lake/packages/lean-svm apply $R/kit/loop.patch || exit 1
  lake build Percolator.PropAmm lean-svm:lean-svm > $O/build.log 2>&1 || { grep -a error -A12 $O/build.log | head -60; exit 1; }
  try repair Percolator.PropAmm Percolator.PropAmm.entry
fi
