# suite.sh TREE...: the kernel check script in each tree, in the order given, on this one machine
set -uo pipefail
for t in "$@"; do
  ( cd $t; rm -rf .lake/build/cert-cache
    rc=0; /usr/bin/time -o ../out/$t.time -f '%e %U %S' bash scripts/check-certify-kernel.sh > ../out/$t.log 2>&1 || rc=$?
    mods=0; certs=0
    for d in .lake/build/cert-cache/*/*/; do
      ls $d | grep -qE '^LsvmKernelCert_[0-9a-f]+\.olean$' || continue
      certs=$((certs+1)); mods=$((mods + $(ls $d*.lean | wc -l)))
    done
    echo "tree=$t rc=$rc wall_user_sys=$(tail -1 ../out/$t.time) certs=$certs modules=$mods pass=$(grep -c 'kernel-proof PASS' ../out/$t.log) refused=$(grep -c 'refused: OK' ../out/$t.log) built=$(grep -cE '\] Built ' ../out/$t.log)" | tee -a ../out/suite.txt
    grep -oE 'PASS: LsvmKernelCert_[0-9a-f]*\.[A-Za-z_]* .*' ../out/$t.log | sed -E 's/Cert_[0-9a-f]+//' | sort > ../out/$t.st
    [ $rc = 0 ] || tail -30 ../out/$t.log )
done
for t in "$@"; do echo "statements+.so hashes $t: $(wc -l < out/$t.st) differ_from_a=$(diff out/a.st out/$t.st | grep -c '^[<>]')" | tee -a out/suite.txt; done
