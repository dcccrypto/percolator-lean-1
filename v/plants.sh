set -uo pipefail
R=$PWD; O=$R/out; mkdir -p $O
MOD=Examples.Counter; D=Examples.Counter.entrypoint
for t in a b; do cd $R/$t; python3 -I $R/ci/v/plants.py; lake build LeanSVM.Compiler.CertKernel >/dev/null || exit 1; lake build lean-svm $MOD >/dev/null || exit 1
  for j in 8 2; do
  for k in none side_neighbour side_apart_neighbour false_in_middle false_in_last clash_same_module clash_two_modules clash_with_real late_neighbour unused_sorry; do
    rm -rf .lake/build/cert-cache
    LSVM_PLANT=$k lake env .lake/build/bin/lean-svm certify $MOD $D --kernel-proof --jobs $j > $O/$t-$j-$k.log 2>&1; rc=$?
    why=$(grep -m1 -oE 'unexpected axioms:.*|already (been declared|contains).*|error: .*|kernel-proof PASS.*' $O/$t-$j-$k.log | grep -v 'unknown module prefix' | cut -c1-110)
    ax=$(grep -m1 -oE 'unexpected axioms: .*' $O/$t-$j-$k.log); [ -z "$ax" ] || why=$ax
    echo "tree=$t jobs=$j plant=$k rc=$rc :: $why" | tee -a $O/plants.txt
  done; done
done
