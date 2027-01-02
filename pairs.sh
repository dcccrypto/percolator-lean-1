#!/usr/bin/env bash
# pairs.sh PERC REV MODULES ENTRIES...: programs of percolator-lean PERC with the library of lean-svm REV, compiled by
# the compiler of REV and by the same compiler with the join point order
set -uo pipefail
P=$1 R=$2; shift 2; O=$PWD/out; mkdir -p $O; K=$PWD/kit; B=.lake/packages/lean-svm/.lake/build/bin/lean-svm
git clone -q https://github.com/aeyakovenko/percolator-lean.git p; cd p; git checkout -q $P
pin=$(grep -o '"rev": "[0-9a-f]*"' lake-manifest.json | head -1 | cut -d'"' -f4)
mkdir -p .lake/packages; git clone -q https://github.com/aeyakovenko/lean-svm.git .lake/packages/lean-svm
git -C .lake/packages/lean-svm checkout -q $R; R=$(git -C .lake/packages/lean-svm rev-parse HEAD)
sed -i "s/$pin/$R/g" lakefile.toml lake-manifest.json
mods=$(for x in "$@"; do echo ${x%%:*}; done)
lake build lean-svm:lean-svm $mods > $O/build.log 2>&1; echo "build rc=$? plean=$P pin=$pin lean-svm=$R" | tee $O/hashes.txt; tail -3 $O/build.log
cp $B ../old
(cd .lake/packages/lean-svm && cp $K/JoinOrder.lean LeanSVM/Compiler/ && python3 -I $K/order.py LeanSVM/Compiler/Lower.lean)
lake build lean-svm:lean-svm > $O/build2.log 2>&1; echo "build2 rc=$?" | tee -a $O/hashes.txt; cp $B ../new
cmp ../old ../new && echo SAME-EXE | tee -a $O/hashes.txt
for a in "$@"; do IFS=: read m e n <<<"$a"; for x in old new; do rc=0; lake env ../$x build $m $e -o $O/$n-$x.so > $O/$n-$x.log 2>&1 || rc=$?
  echo "$n $x rc=$rc $(stat -c %s $O/$n-$x.so) $(sha256sum < $O/$n-$x.so | cut -c1-16)" | tee -a $O/hashes.txt; done; done
