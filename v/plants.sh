set -uo pipefail
R=$PWD; O=$R/out
# plants
for t in a b c; do
  ( cd $t; python3 -I $R/ci/v/plants.py && lake build lean-svm Examples.Counter > /tmp/pl.log 2>&1 || { cp /tmp/pl.log $O/plant-build-$t.log; grep -A12 -E '^(error|✖)' /tmp/pl.log | head -60; exit 1; }
    for k in none sorry_side sorry_chunk sorry_step sorry_late false_side false_chunk clash_two_modules clash_chunk_side clash_with_real dup_statement_one_sorried unused_sorry; do
      rm -rf .lake/build/cert-cache
      LSVM_PLANT=$k lake env .lake/build/bin/lean-svm certify Examples.Counter Examples.Counter.entrypoint --kernel-proof --jobs 8 > $O/plant-$t-$k.log 2>&1; rc=$?
      why=$(grep -m1 -oE 'PLANT NOT APPLIED|unexpected axioms:.*|already (been declared|contains).{0,60}|error: .{0,90}|kernel-proof PASS' $O/plant-$t-$k.log)
      echo "tree=$t plant=$k rc=$rc :: $why" | tee -a $O/plants.txt
    done )
done
