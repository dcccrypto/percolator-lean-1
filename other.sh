#!/usr/bin/env bash
# our entries (CertSyscallProg and CertifySyscalls of 732323fc) against another head
set -uo pipefail
. kit/sha.sh; S=$PWD; mkdir -p out
for i in 1 2 3 4; do gh run download 53278461218 -R "$GITHUB_REPOSITORY" -n svm-new && break; sleep 20; done
tar -I zstd -xf svm.tar.zst; rm svm.tar.zst; cd svm
cp LeanSVM/Svm/CertSyscallProg.lean /tmp/ours.lean
git fetch -q https://github.com/aeyakovenko/lean-svm.git $other; git checkout -q -f FETCH_HEAD; git log --oneline -6
sed 's/CertSyscallProg/OursSyscallProg/g' /tmp/ours.lean > LeanSVM/Svm/OursSyscallProg.lean
bash ../kit/cap.sh lake build lean-svm LeanSVM.Svm.OursSyscallProg LeanSVM.Svm.CertSyscallProg Examples.CertifySyscalls Examples.ZeroFillRepro > $S/out/build.log 2>&1 || { tail -40 $S/out/build.log; exit 1; }
run() { s=$SECONDS; timeout 2400 lake env .lake/build/bin/lean-svm certify $1 $1.$2 --kernel-proof > $S/out/$2.log 2>&1; r=$?; echo "== $2 rc=$r $((SECONDS-s)) s $(grep -a 'kernel-proof PASS\|FAIL\|error' $S/out/$2.log | head -1 | cut -c1-420)"; }
for e in memInputEntry memBufferEntry memHelperEntry memBeforeWalkEntry memCheckedEntry memBranchEntry memMixedEntry logUnitsEntry memcpyInputPointerEntry memcpyCellEntry memcmpInputPointerEntry memcmpInputLengthEntry; do run LeanSVM.Svm.OursSyscallProg $e; done
for e in copy compare units; do run Examples.CertifySyscalls $e; done
for e in entryCopy entryCmp; do run Examples.ZeroFillRepro $e; done
