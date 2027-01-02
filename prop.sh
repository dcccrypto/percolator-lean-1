#!/usr/bin/env bash
# PropAmm on lean-svm $1 = new (with the repair, must pass) or old (main, must be refused)
set -uo pipefail; . kit/sha.sh; c=${!1}
for i in 1 2 3; do gh run download 53266964236 -R "$GITHUB_REPOSITORY" -n ptree-main && break; sleep 20; done
tar -I zstd -xf tree-main.tar.zst; rm tree-main.tar.zst; cd main; P=.lake/packages/lean-svm
was=$(git -C $P rev-parse HEAD); grep -n "$was" lake-manifest.json lakefile* ; echo "was $was"
git -C $P fetch -q https://github.com/dcccrypto/lean-svm.git $new && git -C $P checkout -q -f $c || exit 1
# lake puts a package back to the manifest's commit, so the manifest must name this one
sed -i "s/$was/$c/g" lake-manifest.json; [ -f lakefile.lean ] && sed -i "s/$was/$c/g" lakefile.lean; [ -f lakefile.toml ] && sed -i "s/$was/$c/g" lakefile.toml
lake build Percolator.PropAmm lean-svm:lean-svm > /tmp/b.log 2>&1 || { tail -40 /tmp/b.log; exit 1; }
h=$(git -C $P rev-parse HEAD); echo "built at $h"; [ $h = $c ] || { echo "WRONG COMMIT"; grep -a "lean-svm:" /tmp/b.log | head; exit 1; }
s=$SECONDS; lake env $P/.lake/build/bin/lean-svm certify Percolator.PropAmm Percolator.PropAmm.entry --kernel-proof > /tmp/o.log 2>&1; r=$?; echo "== $1 $h rc=$r $((SECONDS-s)) s"; grep -a "axioms\|kernel-proof PASS\|FAIL" /tmp/o.log | cut -c1-300
[ "$(git -C $P rev-parse HEAD)" = $c ] || { echo "WRONG COMMIT after"; exit 1; }
if [ $1 = new ]; then [ $r = 0 ]; else [ $r != 0 ] && grep -aq "no counter found" /tmp/o.log; fi
