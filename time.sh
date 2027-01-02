#!/usr/bin/env bash
# time.sh ARM ARM: `build --certify` of each program in this order, Core twice
set -uo pipefail
. kit/sha.sh; O=$PWD/out; mkdir -p $O; lscpu | grep 'Model name' | tee $O/times.txt
for r in 1 2; do while read -r m e n; do [ $r = 2 ] && [ $n != core ] && continue
for a in $1 $2; do cd $a; rc=0
  /usr/bin/time -o /tmp/t -f '%e %U %S %M' lake env $BIN build $m $e -o /tmp/$n-$a.so --certify > $O/$n-$a.log 2>&1 </dev/null || rc=$?
  cd ..; echo "$r $n $a $(tail -1 /tmp/t) rc=$rc $(stat -c %s /tmp/$n-$a.so) $(sha256sum < /tmp/$n-$a.so | cut -c1-16)" | tee -a $O/times.txt
done; done < kit/programs.txt; done
grep -a 'read-bounds' $O/*.log | sort | tee $O/read-bounds.txt
! grep -v rc=0 $O/times.txt | grep rc=
