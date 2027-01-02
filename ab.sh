#!/usr/bin/env bash
# PropAmm with the two compilers on one machine, in the order given: the text of the certificate, then the time
set -uo pipefail; . kit/sha.sh
for i in 1 2 3; do gh run download 53266964236 -R "$GITHUB_REPOSITORY" -n ptree-main && break; sleep 20; done
tar -I zstd -xf tree-main.tar.zst; rm tree-main.tar.zst; cd main; P=.lake/packages/lean-svm; git -C $P fetch -q https://github.com/dcccrypto/lean-svm.git $new
use() { local c=${!1} was; was=$(git -C $P rev-parse HEAD); git -C $P checkout -q -f $c || exit 1
  sed -i "s/$was/$c/g" lake-manifest.json; [ -f lakefile.lean ] && sed -i "s/$was/$c/g" lakefile.lean; [ -f lakefile.toml ] && sed -i "s/$was/$c/g" lakefile.toml
  lake build Percolator.PropAmm lean-svm:lean-svm > /tmp/b.log 2>&1 || { tail -40 /tmp/b.log; exit 1; }
  [ "$(git -C $P rev-parse HEAD)" = $c ] || { echo "WRONG COMMIT"; exit 1; }; cp $P/.lake/build/bin/lean-svm /tmp/lean-svm-$1; echo "built $1"; }
use base; use new; cmp /tmp/lean-svm-base /tmp/lean-svm-new && { echo "the same compiler twice"; exit 1; }
for s in base new; do lake env /tmp/lean-svm-$s certify Percolator.PropAmm Percolator.PropAmm.entry --kernel-proof --write-only /tmp/text-$s > /tmp/w-$s.log 2>&1; echo "== text $s rc=$? $(cat /tmp/text-$s/*.lean | wc -lc | tr -s ' ') lines and bytes, $(ls /tmp/text-$s | wc -l) files"; done
diff <(cat /tmp/text-base/*.lean | sed 's/LsvmKernelCert_[0-9a-f]*//g') <(cat /tmp/text-new/*.lean | sed 's/LsvmKernelCert_[0-9a-f]*//g') > /tmp/d.txt; echo "== text lines that differ: $(grep -c '^[<>]' /tmp/d.txt)"; head -6 /tmp/d.txt | cut -c1-260
for s in "$@"; do b=$SECONDS; lake env /tmp/lean-svm-$s certify Percolator.PropAmm Percolator.PropAmm.entry --kernel-proof > /tmp/o.log 2>&1; r=$?; echo "== time $s rc=$r $((SECONDS-b)) s"; grep -a "axioms\|kernel-proof PASS" /tmp/o.log | cut -c1-160; [ $r = 0 ] || exit 1; done
