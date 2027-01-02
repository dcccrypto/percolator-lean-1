# ke.sh MODULE ENTRY... : build, then certify --kernel-proof on each entry; logs in ../out
mod=$1; shift
lake build lean-svm $mod > ../out/build-$mod.log 2>&1 || { grep -A45 "^error" ../out/build-$mod.log | head -c 15000; exit 1; }
for e in "$@"; do s=$SECONDS
  timeout 2400 lake env .lake/build/bin/lean-svm certify $mod $mod.$e --kernel-proof > ../out/$e.log 2>&1; r=$?
  echo "== $e rc=$r $((SECONDS-s)) s"; grep -a "kernel-proof PASS\|FAIL\|statement\|refused\|error\|axioms" ../out/$e.log | cut -c1-700 | head -12; done
