# one machine: cost of `lake env`, small and large program 3 rounds, PropAmm constants, then plants
set -uo pipefail
R=$PWD; O=$R/out
tar --zstd -xf plean-4fa84501.tzst && rm plean-4fa84501.tzst
for t in a b c; do
  cp -a plean plean-$t; rm -rf plean-$t/.lake/packages/lean-svm; cp -a $t plean-$t/.lake/packages/lean-svm
  # as round 8 ran: lake puts the sources of Percolator's own pin back; the built files stay those of the tree
  git -C plean-$t/.lake/packages/lean-svm -c user.name=ci -c user.email=ci@localhost commit -qam tree --allow-empty
  ( cd plean-$t && lake build Percolator.PropAmm > $O/plean-$t-build.log 2>&1 ) || { tail -30 $O/plean-$t-build.log; exit 1; }
  x=.lake/build/bin/lean-svm
  echo "tree=$t built_by_percolator=$(grep -c '] Built ' $O/plean-$t-build.log) exe_same_as_tree=$(cmp -s $t/$x plean-$t/.lake/packages/lean-svm/$x && echo yes || echo no) exe=$(sha256sum plean-$t/.lake/packages/lean-svm/$x | cut -c1-12) head_after=$(git -C plean-$t/.lake/packages/lean-svm rev-parse --short HEAD)" | tee -a $O/plean-trees.txt
done
for d in a plean-a; do ( cd $d; for w in true lean-version; do
  cmd=true; [ $w = lean-version ] && cmd="lean --version"
  /usr/bin/time -o /tmp/l -f '%e %U %S' bash -c "for i in \$(seq 100); do lake env $cmd >/dev/null; done"
  echo "$d 100x lake env $cmd: wall_user_sys=$(cat /tmp/l)" | tee -a $O/lake-env.txt
  B=$(lake env sh -c "command -v ${cmd%% *}"); LP=$(lake env printenv LEAN_PATH)
  /usr/bin/time -o /tmp/l -f '%e %U %S' bash -c "for i in \$(seq 100); do LEAN_PATH=$LP $B ${cmd#"${cmd%% *}"} >/dev/null; done"
  echo "$d 100x direct $cmd: wall_user_sys=$(cat /tmp/l)" | tee -a $O/lake-env.txt
done ); done
run() { # tree round tag dir bin mod decl
  ( cd $4; rm -rf .lake/build/cert-cache
    /usr/bin/time -o /tmp/t -f '%e %U %S %M' lake env $5 certify $6 $7 --kernel-proof --jobs 4 > $O/$3-r$2-$1.log 2>&1; rc=$?
    echo "prog=$3 round=$2 tree=$1 rc=$rc wall_user_sys_kb=$(tail -1 /tmp/t) $(grep 'kernel-proof PASS' $O/$3-r$2-$1.log | sed -E 's/Cert_[0-9a-f]+//')" | tee -a $O/progs.txt )
}
for r in 1 2 3; do
  case $r in 1) o="a b c";; 2) o="c a b";; 3) o="b c a";; esac
  for t in $o; do
    run $t $r Counter $t .lake/build/bin/lean-svm Examples.Counter Examples.Counter.entrypoint
    run $t $r PropAmm plean-$t .lake/packages/lean-svm/.lake/build/bin/lean-svm Percolator.PropAmm Percolator.PropAmm.entry
    [ $r = 3 ] && cp -a plean-$t/.lake/build/cert-cache /tmp/cc-$t
  done
done
# every constant of the PropAmm certificate, by name and 128-bit hash of type and body
export ELAN_TOOLCHAIN=$(cat a/lean-toolchain)
BIN=$(cd a && lake env lean --print-prefix)/bin/lean
for t in a b c; do
  d=$(dirname $(ls /tmp/cc-$t/*/*/LsvmKernelCert_*_base.lean | head -1))
  m=$(ls $d | grep -xE 'LsvmKernelCert_[0-9a-f]+\.lean' | sed 's/\.lean$//')
  o=$(cd $d && ls *.olean | sed 's/\.olean$//' | paste -sd, -)
  LP=$(cd plean-$t && lake env printenv LEAN_PATH)
  LEAN_PATH=$LP $BIN --run ci/v/dump.lean $d $m PropAmm x $o /tmp/dump-$t | tee -a $O/dump.txt
  LC_ALL=C sort -u /tmp/dump-$t.all > /tmp/$t.all
done
for t in b c; do
  echo "PropAmm $t vs a: a=$(wc -l < /tmp/a.all) $t=$(wc -l < /tmp/$t.all) only_a=$(LC_ALL=C comm -23 /tmp/a.all /tmp/$t.all | wc -l) only_$t=$(LC_ALL=C comm -13 /tmp/a.all /tmp/$t.all | wc -l) axiom_rows=$(awk -F'\t' '$3=="axiom"' /tmp/$t.all | wc -l)" | tee -a $O/dump.txt
  LC_ALL=C comm -3 /tmp/a.all /tmp/$t.all | cut -f3,4 | head -30 | tee $O/dump-diff-$t.txt
done
# plants
for t in a b c; do
  ( cd $t; python3 -I $R/ci/v/plants.py && lake build lean-svm Examples.Counter > /tmp/pl.log 2>&1 || { tail -30 /tmp/pl.log; exit 1; }
    for k in none sorry_side sorry_chunk sorry_step sorry_late false_side false_chunk clash_two_modules clash_chunk_side clash_with_real dup_statement_one_sorried unused_sorry; do
      rm -rf .lake/build/cert-cache
      LSVM_PLANT=$k lake env .lake/build/bin/lean-svm certify Examples.Counter Examples.Counter.entrypoint --kernel-proof --jobs 8 > $O/plant-$t-$k.log 2>&1; rc=$?
      why=$(grep -m1 -oE 'PLANT NOT APPLIED|unexpected axioms:.*|already (been declared|contains).{0,60}|error: .{0,90}|kernel-proof PASS' $O/plant-$t-$k.log)
      echo "tree=$t plant=$k rc=$rc :: $why" | tee -a $O/plants.txt
    done )
done
