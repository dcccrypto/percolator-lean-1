#!/usr/bin/env bash
# quick.sh certify|build ROUNDS NAME...: wall, CPU and memory of each program on each arm, arms in rotating order
set -uo pipefail
. kit/arms.sh
what=$1 rounds=$2; shift 2
O=$PWD/out; mkdir -p $O/log $O/so
lscpu | grep 'Model name' | tee $O/cpu.txt; free -g | tee -a $O/cpu.txt
arms=(pin before after main)
for r in $(seq 1 $rounds); do
  while read -r module entry name; do
    case " $* " in *" $name "*) ;; *) continue;; esac
    for i in 0 1 2 3; do
      arm=${arms[$(( (i + r - 1 + ${FIRST:-0}) % 4 ))]}
      cd $arm
      if [ $what = build ]; then cmd=(build $module $entry -o $O/so/$name-$arm.so --certify)
      else cmd=(certify $module $entry); fi
      rc=0
      /usr/bin/time -o /tmp/t -f '%e %U %S %M' lake env $BIN "${cmd[@]}" > $O/log/$what-$name-$arm-$r.log 2>&1 </dev/null || rc=$?
      cd ..
      echo "$what $name $arm $r $(tail -1 /tmp/t) rc=$rc" | tee -a $O/quick.txt
    done
  done <<<"$PROGRAMS"
done
(cd $O/so && sha256sum *.so 2>/dev/null) > $O/so.sha256
