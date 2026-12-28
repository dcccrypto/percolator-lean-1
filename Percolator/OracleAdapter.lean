import LeanSVM.Verify.DispatchRows
import Percolator.Oracle.Impl.AdapterCrank
import Percolator.Oracle.Impl.AdapterInit
import Percolator.Oracle.Impl.AdapterRecord

/-!
# The oracle adapter, as compiled

Each entry is `Handler.entryPda` or `Handler.entryTimed` of a handler in `Oracle/Impl` (`plain_eq` and `quote_eq` in
`Oracles/Proofs/AdapterInit.lean`, and the entries in `Proofs/ChecksInsideOracleAdapter.lean`).

Instructions: `[0, hasQuote, ..]` Init, `[1]` Crank, `[2, format + 4 * side]` Record.
-/
set_option autoImplicit false

namespace Percolator.Oracle
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.OracleAdapter
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.DslBoundCpiExt

def initAdapterPlain (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly 5 (fun input => do
    unroll_entry (Handler.entryPda plainAuthority initPlain (input := input))) (input := input)

def initAdapterQuote (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly 6 (fun input => do
    unroll_entry (Handler.entryPda quoteAuthority initQuote (input := input))) (input := input)

def crankAdapter (input : Ptr) : SolanaM Unit := do
  unroll_entry [CallSigner.write, PdaSpecN.write, keyPtrExt] (Handler.entryTimed
    (fun now => adapterCrankHandler now.unixTime) Handler.getClockNow PErr.aliasedAccounts input)

def recordCustomBase (input : Ptr) : SolanaM Unit := do
  unroll_entry (Handler.entryTimed
    (fun now => recordHandler false FEED_CUSTOM (judged false (seeCustom 1)) now.unixTime now.slot)
    Handler.getClockNow PErr.aliasedAccounts input)

def recordCustomQuote (input : Ptr) : SolanaM Unit := do
  unroll_entry (Handler.entryTimed
    (fun now => recordHandler true FEED_CUSTOM (judged false (seeCustom 1)) now.unixTime now.slot)
    Handler.getClockNow PErr.aliasedAccounts input)

def recordPythBase (input : Ptr) : SolanaM Unit := do
  unroll_entry (Handler.entryTimed
    (fun now => recordHandler false FEED_PYTH_V2 (fun lim => pythReading lim false) now.unixTime now.slot)
    Handler.getClockNow PErr.aliasedAccounts input)

def recordPythQuote (input : Ptr) : SolanaM Unit := do
  unroll_entry (Handler.entryTimed
    (fun now => recordHandler true FEED_PYTH_V2 (fun lim => pythReading lim true) now.unixTime now.slot)
    Handler.getClockNow PErr.aliasedAccounts input)

def recordChainlinkBase (input : Ptr) : SolanaM Unit := do
  unroll_entry (Handler.entryTimed
    (fun now => recordHandler false FEED_CHAINLINK (judged false (seeChainlink 1)) now.unixTime now.slot)
    Handler.getClockNow PErr.aliasedAccounts input)

def recordChainlinkQuote (input : Ptr) : SolanaM Unit := do
  unroll_entry (Handler.entryTimed
    (fun now => recordHandler true FEED_CHAINLINK (judged false (seeChainlink 1)) now.unixTime now.slot)
    Handler.getClockNow PErr.aliasedAccounts input)

def recordSwitchboardBase (input : Ptr) : SolanaM Unit := do
  unroll_entry (Handler.entryTimed
    (fun now => recordHandler false FEED_SWITCHBOARD (judged false (seeSwitchboard 1)) now.unixTime now.slot)
    Handler.getClockNow PErr.aliasedAccounts input)

def recordSwitchboardQuote (input : Ptr) : SolanaM Unit := do
  unroll_entry (Handler.entryTimed
    (fun now => recordHandler true FEED_SWITCHBOARD (judged false (seeSwitchboard 1)) now.unixTime now.slot)
    Handler.getClockNow PErr.aliasedAccounts input)

end Percolator.Oracle

namespace Percolator.Oracle.Adapter
open LeanSVM LeanSVM.Input LeanSVM.Verify Percolator Percolator.OracleAdapter

def init (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  let kind ← loadU8 ix.ptr 1
  unroll_entry [CheckedDispatch.selectOp] (CheckedDispatch.selectOp
    [((0 : UInt8), initAdapterPlain), (1, initAdapterQuote)] Err.invalidInstructionData kind input)

def record (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  let kind ← loadU8 ix.ptr 1
  unroll_entry [CheckedDispatch.selectOp] (CheckedDispatch.selectOp
    [((0 : UInt8), recordCustomBase), (1, recordPythBase), (2, recordChainlinkBase),
     (3, recordSwitchboardBase), (4, recordCustomQuote), (5, recordPythQuote),
     (6, recordChainlinkQuote), (7, recordSwitchboardQuote)] OErr.badFeedFormat kind input)

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  unroll_entry [CheckedDispatch.selectOp] (CheckedDispatch.selectOp
    [((0 : UInt8), init), (1, crankAdapter), (2, record)] PErr.invalidInstruction op input)

end Percolator.Oracle.Adapter
