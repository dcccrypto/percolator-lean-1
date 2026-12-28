import LeanSVM.Verify.DispatchRows
import Percolator.Oracle.Impl.Ewma
import Percolator.Oracle.Impl.EwmaInit

/-!
# The EWMA oracle, as compiled

Each entry is `Handler.entryPda`, `Handler.entry` or `Handler.entryTimed` of a handler in `Oracle/Impl`: `init_eq` in
`Oracles/Proofs/EwmaInit.lean`, and the cranks in `Proofs/ChecksInsideEwmaOracle.lean`.
-/
set_option autoImplicit false

namespace Percolator.EwmaOracle
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.DslBoundCpiExt

def initOracle (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly 5 (fun input => do
    unroll_entry (Handler.entryPda authority init (input := input))) (input := input)

def crankCustom (input : Ptr) : SolanaM Unit := do
  unroll_entry [CallSigner.write, PdaSpecN.write,
      keyPtrExt] (Handler.entry (crank customRead) getClockSlot PErr.aliasedAccounts input)

def crankChainlink (input : Ptr) : SolanaM Unit := do
  unroll_entry [CallSigner.write, PdaSpecN.write, keyPtrExt] (Handler.entryTimed
    (fun now => crank (chainlinkRead now.unixTime) now.slot) Handler.getClockNow PErr.aliasedAccounts input)

def crankSwitchboard (input : Ptr) : SolanaM Unit := do
  unroll_entry [CallSigner.write, PdaSpecN.write,
      keyPtrExt] (Handler.entry (crank switchboardRead) getClockSlot PErr.aliasedAccounts input)

def crankPyth (input : Ptr) : SolanaM Unit := do
  unroll_entry [CallSigner.write, PdaSpecN.write, keyPtrExt] (Handler.entryTimed
    (fun now => crank (pythRead now.unixTime) now.slot) Handler.getClockNow PErr.aliasedAccounts input)

/-- Op 1 (`Crank`, permissionless). Instruction: `[1, kind]`. -/
@[inline] def handleCrank (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  let kind ← loadU8 ix.ptr 1
  unroll_entry [CheckedDispatch.selectOp] (CheckedDispatch.selectOp
    [(FEED_CUSTOM, crankCustom), (FEED_PYTH_V2, crankPyth), (FEED_CHAINLINK, crankChainlink),
     (FEED_SWITCHBOARD, crankSwitchboard)] OErr.badFeedFormat kind input)

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry [LeanSVM.Verify.CheckedDispatch.dispatchRows, LeanSVM.Verify.CheckedDispatch.selectOp]
    (LeanSVM.Verify.CheckedDispatch.dispatchRows
      [(0, initOracle), (1, handleCrank)]
      PErr.invalidInstruction input)

end Percolator.EwmaOracle
