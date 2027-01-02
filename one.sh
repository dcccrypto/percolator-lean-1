#!/usr/bin/env bash
# one.sh ARM...: PropAmm with lean-svm at each of these commits, then its kernel proof, in this order, on one machine
set -uo pipefail
. kit/sha.sh; lscpu | grep 'Model name'; mkdir -p out; R=$PWD
for arm in "$@"; do rev=${!arm}; cd $R
  git clone -q https://github.com/aeyakovenko/percolator-lean.git $arm; cd $arm; git checkout -q $PERC
  mkdir -p .lake/packages; git clone -q https://github.com/dcccrypto/lean-svm.git .lake/packages/lean-svm; git -C .lake/packages/lean-svm checkout -q $rev
  git -C .lake/packages/lean-svm remote set-url origin https://github.com/aeyakovenko/lean-svm.git
  sed -i "s/$PIN/$rev/g" lakefile.toml lake-manifest.json
  lake build lean-svm:lean-svm Percolator.PropAmm > $R/out/build-$arm.log 2>&1 || { tail -30 $R/out/build-$arm.log; exit 1; }; done
for arm in "$@" "$@"; do cd $R/$arm
  /usr/bin/time -v lake env $BIN certify Percolator.PropAmm Percolator.PropAmm.entry --kernel-proof --jobs 2 > $R/out/$arm.log 2>&1; echo "== $arm ${!arm} rc=$?"
  grep -a 'kernel-proof PASS\|FAIL\|Elapsed\|Maximum resident\|axioms:' $R/out/$arm.log; done
