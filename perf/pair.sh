# pair.sh SHARD OF: every program of entries.txt whose number is SHARD mod OF, as now and as one module, in turns
mkdir -p out; cd svm; O=$PWD/../out; bin=.lake/build/bin/lean-svm; i=0
printf 'import LeanSVM.Compiler.CertImports\n' > /tmp/imp.lean; for k in 1 2 3; do /usr/bin/time -f 'imports only %e s wall %U user %S sys %M KB' lake env lean /tmp/imp.lean; done
while read -r m e; do i=$((i+1)); [ $((i % $2)) = $1 ] || continue
 for j in 8 1; do
  /usr/bin/time -o /tmp/t -f '%e %U %S %M' lake env $bin certify $m $e --kernel-proof --jobs $j > /tmp/l 2>&1; ok=$(grep -c '^kernel-proof PASS' /tmp/l)
  d=$(dirname "$(sed -n 's/^certificate : //p' /tmp/l)"); n=$(ls $d/*.lean | wc -l); b=$(cat $d/*.lean | wc -c); so=$(sed -n 's/.*(\([0-9]*\) bytes).*/\1/p' /tmp/l | head -1); c=$(cat $d/*.lean | grep -c '^theorem chunkOk')
  echo "$e jobs=$j pass=$ok modules=$n text=$b so=$so chunks=$c wall_user_sys_kb= $(tail -1 /tmp/t)" | tee -a $O/pair-$1.txt
  [ $j = 1 ] && { mkdir -p $O/whole; gzip -c $d/*.lean > $O/whole/$e.lean.gz; }
 done
done < ../perf/entries.txt
