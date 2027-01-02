#!/usr/bin/env bash
# tests.sh ID...: his own test suite (step 3 of his gate) against the programs with each variant; no proofs are built
set -u
W=$PWD/w; mkdir -p out
for id in "$@"; do
  o=/mnt/o-$id; sudo mkdir -p $o/u $o/k $o/m; sudo chown -R $USER $o
  sudo mount -t overlay overlay -o lowerdir=$W,upperdir=$o/u,workdir=$o/k $o/m
  if [ $id != base ]; then python3 -B v.py $id $o/m >out/$id.apply 2>&1 || { echo "$id NOT APPLIED" >>out/summary; sudo umount $o/m; continue; }; fi
  ( cd $o/m
    # steps 1 to 3 of scripts/build-and-test.sh without the proofs, the axiom audit and the recorded hashes
    grep -v -e check_orphans -e check_lines -e check_certified_artifacts -e AxiomAudit scripts/build-and-test.sh |
      sed -e 's/lake build Percolator Percolator.Core.Program/lake build Percolator.Core.Program/' -e 's/ --release$/ --release --no-fail-fast/' >/tmp/t.sh
    timeout 5400 bash /tmp/t.sh ) >out/$id.tests 2>&1; r=$?
  echo "$id tests=$r $(grep -c '^test .*FAILED' out/$id.tests) failed, $(grep -c '^test .* ok$' out/$id.tests) ok" >>out/summary
  sudo umount $o/m; sudo rm -rf $o
done
