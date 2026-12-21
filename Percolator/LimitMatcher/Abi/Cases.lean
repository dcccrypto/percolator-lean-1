import Percolator.LimitMatcher.Abi.Fixtures

/-!
# Percolator.LimitMatcher.Abi.Cases

`#guard` cases run against the deployed `Percolator.LimitMatcher.dispatch` on the fixtures.
-/
namespace Percolator.LimitMatcher.Abi

open LeanSVM LeanSVM.Verify Percolator Percolator.LimitMatcher Percolator.LimitMatcher.Audit

-- Owner edits succeed only when signed by the recorded owner.
#guard lmOk editChain lmPid editMetas [ownerKey] placeIx
#guard !lmOk editChain lmPid editMetas [] placeIx
#guard lmOk editChain lmPid editMetas [ownerKey] cancelIx
#guard lmOk editChain lmPid editMetas [ownerKey] cancelAllIx
#guard !lmOk (WitnessAuto.mkChain 105 [mkBook otherKey, mkWallet ownerKey]) lmPid editMetas [ownerKey] cancelAllIx
-- InitBook needs both signatures and a fresh account.
#guard lmOk initChain lmPid initMetas [ctxKey, ownerKey] initIx
#guard !lmOk initChain lmPid initMetas [ownerKey] initIx
#guard !lmOk (WitnessAuto.mkChain 105 [mkBook ownerKey, mkWallet ownerKey, percProgAcct, mkDex]) lmPid initMetas
    [ctxKey, ownerKey] initIx
-- FillOrders only for the owner's portfolio bound to this book.
#guard lmOk (fillChain ownerKey) lmPid fillMetas [] fillIx
#guard !lmOk (fillChain otherKey) lmPid fillMetas [] fillIx
#guard !lmOk (WitnessAuto.mkChain 105 [mkBook ownerKey 1, sysvarAcct, mkPfl ownerKey]) lmPid fillMetas [] fillIx
-- The fill writes quote 0 = (100.0, 4) and leaves the resting order with 6.
#guard
  let d := ((runLm (fillChain ownerKey) lmPid fillMetas [] fillIx).acctOrEmpty ctxKey).data
  byteArrayReadU64 d 16 == 100_000_000 && byteArrayReadU64 d 24 == 4 && byteArrayReadU64 d (256 + 32) == 6
-- CrankTrailing: fresh mark ratchets, stale mark fails.
#guard lmOk (crankChain 110) lmPid crankMetas [] crankIx
#guard !lmOk (crankChain 111) lmPid crankMetas [] crankIx
#guard
  let d := ((runLm (crankChain 110) lmPid crankMetas [] crankIx).acctOrEmpty ctxKey).data
  byteArrayReadU64 d (256 + 80 + 24) == 100_000_000
-- Unknown opcode.
#guard !lmOk editChain lmPid editMetas [ownerKey] ⟨#[6]⟩

end Percolator.LimitMatcher.Abi
