#!/usr/bin/env bash
# every program of check-certify-kernel.sh, compiled with the repair and with the generator before it: the same ELF files
set -euo pipefail
python3 - <<'P'
import re
s=open('svm/scripts/check-certify-kernel.sh').read()
body=s[s.index('\nsys='):s.index('# `lean-svm#175`')]
body=re.sub(r'(?ms)^(refused|refuses)\(\) \{.*?\}$\n','',body)
open('/tmp/list.sh','w').write('passes() { echo "$1 $2"; }; refused() { echo "$1 $2"; }\nmod=LeanSVM.Svm.RealBytesChainProg\n'+body)
P
bash -eu /tmp/list.sh | sort -u > /tmp/list; wc -l < /tmp/list
cd svm
lake build $(cut -d" " -f1 /tmp/list | sort -u) > /tmp/b.log 2>&1 || { tail -30 /tmp/b.log; exit 1; }
side() { mkdir -p elf/$1; lake build lean-svm > /tmp/b.log 2>&1 || { tail -30 /tmp/b.log; exit 1; }
  xargs -P 2 -L 1 bash -c 'lake env .lake/build/bin/lean-svm build $1 $2 -o elf/$0/$2.so > elf/$0/$2.log 2>&1 || echo "no ELF $2" > elf/$0/$2.so' $1 < /tmp/list; }
side new; cp ../kit/gen/base.lean LeanSVM/Compiler/MeaningGen.lean; side base
for d in new base; do (cd elf/$d; sha256sum *.so) > elf/$d.txt; done
echo "$(wc -l < elf/new.txt) files, without an ELF: $(grep -la '^no ELF' elf/new/*.so | wc -l)"; grep -la '^no ELF' elf/new/*.so || true
cmp elf/new.txt elf/base.txt && echo "the same ELF files before and after"
