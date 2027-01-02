#!/usr/bin/env bash
# PropAmm with the repair on today's main
set -uo pipefail; . kit/sha.sh
for i in 1 2 3; do gh run download 53266964236 -R "$GITHUB_REPOSITORY" -n ptree-main && break; sleep 20; done
tar -I zstd -xf tree-main.tar.zst; rm tree-main.tar.zst; cd main; P=.lake/packages/lean-svm
for c in $new $old; do git -C $P fetch -q https://github.com/dcccrypto/lean-svm.git $new; git -C $P checkout -q -f $c; git -C $P log -1 --oneline
  lake build Percolator.PropAmm lean-svm:lean-svm > /tmp/b.log 2>&1 || { tail -40 /tmp/b.log; exit 1; }
  s=$SECONDS; lake env $P/.lake/build/bin/lean-svm certify Percolator.PropAmm Percolator.PropAmm.entry --kernel-proof > /tmp/o.log 2>&1; echo "== $c rc=$? $((SECONDS-s)) s"; grep -a "axioms\|kernel-proof PASS\|FAIL" /tmp/o.log | cut -c1-300; done
