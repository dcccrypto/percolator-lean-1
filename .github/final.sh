set -euo pipefail
G=Percolator.GovernanceModule; bin=.lake/packages/lean-svm/.lake/build/bin/lean-svm; mkdir -p out
lake env $bin build $G $G.dispatch -o out/governance.so --certify > out/elf.log 2>&1
sha256sum out/governance.so
/usr/bin/time -v lake env $bin certify $G $G.dispatch --so out/governance.so --kernel-proof --jobs 3 > out/cert.log 2>&1 || { tail -c 3000 out/cert.log; exit 6; }
grep -E 'PASS|axioms|Elapsed|Maximum' out/cert.log
M=$(sed -n 's/^kernel-proof PASS: \(LsvmKernelCert_[0-9a-f]*\)\..*/\1/p' out/cert.log)
D=$(dirname "$(find .lake/build/cert-cache -name "$M.olean" | head -1)")
cat > GovFinal.lean <<L
import GovBytes
import $M
namespace BigChain.Gov
open LeanSVM LeanSVM.Verify LeanSVM.Svm Percolator.GovernanceModule Percolator.Governance.Audit
/-- No premise about the program is left. \`suppliedElf\` is the file, byte by byte. -/
theorem the_file_keeps_every_stake (dep : Deployment) (c : Chain) (realm : Pubkey)
    (on : ElfOnChainAlone $M.suppliedElf dep c) (is : IsRealm c dep.progId realm) : VaultHoldsEveryStake dep c realm :=
  vault_holds_every_stake $M.certifiedElf_so dep c realm on is
end BigChain.Gov
#check @$M.so_sha256
#print axioms $M.so_sha256
#print axioms BigChain.Gov.the_file_keeps_every_stake
L
cp GovFinal.lean out/
LEAN_PATH="$PWD:$PWD/$D" lake env lean GovFinal.lean 2>&1 | tee out/final.log
