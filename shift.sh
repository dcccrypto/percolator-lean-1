#!/usr/bin/env bash
# shift.sh S WHAT: put S unrelated theorems at the top of every file of percolator-lean, build the programs with the
# compiler of main and with the new one, and write down the hashes
set -uo pipefail
. kit/arms.sh
s=$1 what=$2; O=$PWD/out; mkdir -p $O
cd main
python3 -I ../kit/insert.py $s $(git ls-files 'Percolator/*.lean') > $O/inserted.txt; git diff --stat | tail -1 | tee -a $O/inserted.txt
if [ $what = core ]; then P=$(head -1 ../kit/programs.txt); else P=$(tail -n +2 ../kit/programs.txt); fi
t=$(date +%s); lake build $(awk '{print $1}' <<<"$P") > $O/build.log 2>&1; echo "build rc=$? $(( $(date +%s)-t )) s" | tee $O/hashes.txt
cd ..; bash kit/get.sh $GITHUB_RUN_ID exe-new; chmod +x lean-svm-new; cd main
while read -r m e n; do for x in old new; do
  exe=$BIN; [ $x = new ] && exe=../lean-svm-new
  rc=0; lake env $exe build $m $e -o /tmp/$n-$x.so --dump-ir > $O/$n-$x.log 2>&1 || rc=$?
  echo "$n $x rc=$rc $(stat -c %s /tmp/$n-$x.so 2>/dev/null) $(sha256sum < /tmp/$n-$x.so | cut -c1-16)" | tee -a $O/hashes.txt
done; done <<<"$P"
zstd -q --rm $O/*-old.log $O/*-new.log; true
