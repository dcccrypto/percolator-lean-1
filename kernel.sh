#!/usr/bin/env bash
# kernel.sh NAME CAP_SECONDS ARM...: certify --kernel-proof of one program, one arm after the other
set -uo pipefail
. kit/arms.sh
name=$1 cap=$2; shift 2
read -r module entry _ < <(awk -v n=$name '$3==n' <<<"$PROGRAMS")
W=$PWD O=$PWD/out; mkdir -p $O
lscpu | grep 'Model name' | tee $O/cpu.txt; nproc >> $O/cpu.txt
mkdir -p /tmp/shim; install -m755 kit/shim-lake /tmp/shim/lake
( while sleep 10; do echo "$(date +%s) $(free -m | awk '/^Mem/{m=$3} /^Swap/{s=$3} END{print m, s}')"; done ) > $O/mem.txt &
mem=$!
for arm in "$@"; do
  cd $W/$arm
  export SHIM_OUT=$O/$name-$arm REAL_LAKE=$(elan which lake)
  mkdir -p $SHIM_OUT
  date +%s > $SHIM_OUT/start
  rc=0
  /usr/bin/time -o $SHIM_OUT/total -f '%e %U %S %M' timeout --kill-after=30 $cap \
    lake env bash -c 'PATH=/tmp/shim:$PATH exec "$@"' x $BIN certify $module $entry --kernel-proof --jobs 4 \
    > $SHIM_OUT/log 2>&1 </dev/null || rc=$?
  date +%s > $SHIM_OUT/end
  echo "kernel $name $arm $(tail -1 $SHIM_OUT/total) rc=$rc $(grep -c . $SHIM_OUT/modules.txt) modules $(grep -ho 'kernel-proof [A-Z]*' $SHIM_OUT/log | tail -1) $(sed -n 's/^\.so SHA-256 *: *\([0-9a-f]*\).*/\1/p' $SHIM_OUT/log)" | tee -a $O/kernel.txt
  d=$(ls -d .lake/build/cert-cache/*/*/ 2>/dev/null | head -1)
  if [ -n "$d" ]; then
    (cd $d && wc -c *.lean | sort -n) > $SHIM_OUT/sizes.txt
    ls $d | sed -n 's/\.lean$//p' > $SHIM_OUT/all-modules.txt
    [ "$arm" = "$1" ] && tar -I 'zstd -T0 -10' -C $d -cf $O/cert-src.tar.zst $(cd $d && ls *.lean)
    rm -rf .lake/build/cert-cache
  fi
  sleep 15
done
kill $mem
