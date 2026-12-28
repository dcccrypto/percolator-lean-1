import Percolator.Audit.ChecksInside
import Percolator.Oracles.Proofs.EwmaInit
import Percolator.Oracles.Proofs.EwmaCrankHandler

set_option autoImplicit false

namespace Percolator
open LeanSVM LeanSVM.Input LeanSVM.Verify Percolator.EwmaOracle Percolator.Oracle Percolator.OracleAdapter

private theorem ewmaInit : ChecksInside initOracle := by
  rw [Oracles.Proofs.EwmaInit.init_eq]
  exact .exactly _ _ (.signed _ _ _ _ fun signer _ => Oracles.Proofs.EwmaInit.initBounded signer)

private theorem ewmaCrank : ChecksInside handleCrank := by
  open Oracles.Proofs.EwmaCrankHandler in
  have shape : handleCrank = bySecondByte
      [(FEED_CUSTOM, crankCustom), (FEED_PYTH_V2, crankPyth), (FEED_CHAINLINK, crankChainlink),
       (FEED_SWITCHBOARD, crankSwitchboard)]
      Err.invalidInstructionData OErr.badFeedFormat := rfl
  rw [shape]
  refine .second _ _ _ fun r member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · have run : crankCustom = Handler.entry (crank customRead) getClockSlot PErr.aliasedAccounts :=
      funext fun _ => DslEvent.verifiedBody_eq _ _
    rw [run]
    exact .handler _ _ fun now => Oracles.Proofs.EwmaCrankHandler.custom_bounded now
  · have run : crankPyth = Handler.entryTimed (fun now => crank (pythRead now.unixTime) now.slot)
        Handler.getClockNow PErr.aliasedAccounts :=
      funext fun _ => DslEvent.verifiedBody_eq _ _
    rw [run]
    exact .timed _ _ fun now => Oracles.Proofs.EwmaCrankHandler.pyth_bounded _ _
  · have run : crankChainlink = Handler.entryTimed (fun now => crank (chainlinkRead now.unixTime) now.slot)
        Handler.getClockNow PErr.aliasedAccounts :=
      funext fun _ => DslEvent.verifiedBody_eq _ _
    rw [run]
    exact .timed _ _ fun now => Oracles.Proofs.EwmaCrankHandler.chainlink_bounded _ _
  · have run : crankSwitchboard = Handler.entry (crank switchboardRead) getClockSlot PErr.aliasedAccounts :=
      funext fun _ => DslEvent.verifiedBody_eq _ _
    rw [run]
    exact .handler _ _ fun now => Oracles.Proofs.EwmaCrankHandler.switchboard_bounded now

theorem ewmaOracleChecksInside : EwmaOracleChecksInside := by
  have table : EwmaOracle.dispatch = CheckedDispatch.dispatchRows
      [((0 : UInt8), initOracle), (1, handleCrank)] PErr.invalidInstruction := rfl
  unfold EwmaOracleChecksInside
  rw [table]
  refine .table _ _ fun r member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ewmaInit
  · exact ewmaCrank

end Percolator
