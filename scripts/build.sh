#!/bin/bash
# build.sh programs|library V...: each version in a copy of its own, one after the other on this machine; results in got/nine-V
set -euo pipefail
what=$1; shift; R=$PWD; mkdir -p got
for V in "$@"; do
  read -r _ SHA SVM_URL < <(grep "^$V " scripts/shas.txt); export V SHA SVM_URL CERTIFY_JOBS=2
  echo "=== $what $V $SHA"; rm -rf /tmp/w; git clone -q . /tmp/w; cd /tmp/w; python3 -B scripts/pin.py
  if [ $what = library ]; then lake build Percolator; lake env lean -DwarningAsError=true scripts/AxiomAudit.lean
  else
    s=scripts/build-and-test.sh; a=$(grep -n '^LEAN_SVM_DIR=' $s | cut -d: -f1); b=$(grep -n '^echo "=== 2b' $s | cut -d: -f1); mkdir -p build
    lake build Percolator.Core.Program Percolator.PropAmm Percolator.OracleAdapter Percolator.RewardModule Percolator.InsuranceModule Percolator.TestMatcher Percolator.LimitBook Percolator.EwmaOracle Percolator.GovernanceModule Percolator.IncentivesModule Examples.Noop lean-svm:lean-svm
    { echo 'set -euo pipefail'; sed -n "${a},$((b-1))p" $s; } > /tmp/certify.sh
    bash /tmp/certify.sh 2>&1 | tee build/certify.log; sha256sum build/*.so; mkdir -p $R/got/nine-$V; cp build/*.so build/certify.log $R/got/nine-$V/
  fi
  cd $R; df -h / | tail -1
done
