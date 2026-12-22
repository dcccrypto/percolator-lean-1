import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.AbstractInsuranceSpecs

/- Checked InsuranceModule handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedInsuranceModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WireAuto
open Percolator Percolator.InsuranceModule LeanSVM.Verify.CheckedDispatch
open Percolator.Verify.AbstractInsuranceSpecs (compiled_withdraw_timer_gate compiled_withdraw_consumes_pending
  compiled_withdraw_exact_payout
  compiled_withdraw_live_binds_marketId)
def expectedElfSize : Nat := 32560
def expectedSha256Hex : String := "5a8386fd9892fd3ff569fe930c80f82dab00a0f4406213b54629a34cffa5a727"
def rows : OpcodeRows :=
  [(0, handleInitPool), (1, handleDeposit),
    (2, handleWithdraw), (3, handleCloseReceipt),
    (4, requestEntry), (5, cancelEntry), (6, forfeitEntry)]
checked_dispatch dispatch_eq_of_opcode for InsuranceModule.dispatch with rows else PErr.invalidInstruction
  cursor_replay certified_insuranceModule_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 7 as certified_insuranceModule_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState} (obs : CheckedCursorRuntimeObligations art InsuranceModule.dispatch lowerPriv x s)

/-- Certified-ELF `Withdraw` (Op 2, insurance and buffer pools): a succeeding withdrawal passes the timer
    gate, consumes the pending request, pays the exact pro-rata payout and binds a paying market to the pool's
    `marketId`. -/
theorem certified_insuranceModule_withdraw_sound (hOp : OpcodeInput 2 x.ptr s)
    (hLo : 888 < s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {k : UInt8} (hK : peekPoolKind x.ptr s = .ok k s)
    (hRun : handleWithdraw x.ptr s = .ok () post) :
    HandlerGuarantee InsuranceModule.entrypoint obs post
      (And.intro (compiled_withdraw_timer_gate hLo hHi hK hRun)
        (And.intro (compiled_withdraw_consumes_pending hLo hHi hK hRun)
          (And.intro (compiled_withdraw_exact_payout hLo hHi hK hRun)
            (compiled_withdraw_live_binds_marketId hLo hHi hK hRun)))) :=
  .of_dispatch ((dispatch_eq_of_opcode hOp).trans hRun)

end Percolator.Verify.TypedCertifiedInsuranceModule
#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Verify.TypedCertifiedInsuranceModule."
