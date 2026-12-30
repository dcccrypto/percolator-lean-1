# mem.sh PROG: before (a) and after (b) in turns, at --jobs 2, 8 and 16 (16 with 16 Lean threads)
set -uo pipefail
P=$1; R=$PWD; O=$R/out; mkdir -p $O
for t in a b; do (cd $t; . ../ci/v/progs.sh; e=$(extra $P); [ -z "$e" ] || lake build $e >/dev/null) || exit 1; done
for rep in 1 2; do for cfg in 8:0 2:0 16:16; do
  j=${cfg%:*}; th=${cfg#*:}; order="a b"; [ $rep = 2 ] && order="b a"
  for t in $order; do
    cd $R/$t; . $R/ci/v/progs.sh >/dev/null
    rm -rf .lake/build/cert-cache
    read m d < <(modof $P)
    envs=(LEAN_PATH=$p); [ $th = 0 ] || envs+=(LEAN_NUM_THREADS=$th)
    env "${envs[@]}" python3 -I $R/ci/v/measure.py /tmp/m.json timeout 3000 lake env .lake/build/bin/lean-svm certify $m $d --kernel-proof --jobs $j > /tmp/c.log 2>&1
    pass=$(grep -c '^kernel-proof PASS' /tmp/c.log)
    dir=$(dirname "$(sed -n 's/^certificate : //p' /tmp/c.log | head -1)")
    mods=$(ls $dir/*.lean 2>/dev/null | wc -l); data=$(ls $dir/*_data_*.lean 2>/dev/null | wc -l)
    big=$(cat $dir/*.lean 2>/dev/null | wc -c)
    echo "$P tree=$t jobs=$j threads=$th rep=$rep pass=$pass modules=$mods datamods=$data text=$big $(cat /tmp/m.json)" | tee -a $O/mem-$P.txt
    [ $pass = 1 ] || { tail -15 /tmp/c.log | cut -c1-200; }
  done
done; done
