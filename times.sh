# run inside svm/:  times.sh ROUND
set -euo pipefail
T="LeanSVM.Svm.CheckerDeclTest LeanSVM.Svm.CheckerTest LeanSVM.Verify.DslCheckedResultTest"
mkdir -p ../out; git show $BASE:scripts/check-kernel.sh > /tmp/old.sh
lscpu | grep 'Model name'; nproc; free -g | head -2
find .lake "$(lake env lean --print-libdir)" -name '*.olean*' -exec cat {} + > /dev/null
run() { n=$1; shift; /usr/bin/time -f "$n wall=%e user=%U sys=%S maxrss_kb=%M" -o ../out/$n.time "$@" > ../out/$n.log 2>&1 || { tail -30 ../out/$n.log; exit 1; }; cat ../out/$n.time; tail -4 ../out/$n.log; }
if [ $1 = 1 ]; then run before bash /tmp/old.sh $T; run after bash scripts/check-kernel.sh $T
else run after bash scripts/check-kernel.sh $T; run before bash /tmp/old.sh $T; fi
# the second step alone
d=$(mktemp -d); printf 'import %s\n' $T > $d/U.lean; lake env lean -R $d -o $d/U.olean $d/U.lean
run copies lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --run scripts/check_copies.lean U' sh $d
