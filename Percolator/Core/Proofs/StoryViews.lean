import Percolator.Core.Proofs.StoryPaid

/-!
# One history of Core: the records of its stages, read once

The sentences ask about positions and markets. Here they are numbers.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

/-! ### Positions -/

/-- A position in the market, with nothing unpaid. -/
def held (side : UInt8) (units index mm im lock : UInt64) : Rec.Leg :=
  ⟨1, side, 0, 0, 1, market, units, index, 0, mm, im, lock⟩

theorem positions_of (w : World) (who : Who) : positions (chain w) who.place =
    ((List.range 8).map (positionIn (w.of who).data)).filter (·.active ≠ 0) := by
  unfold positions
  rw [show (chain w).acctOrEmpty who.place = (w.of who).at_ who.place from holds (of_in who)]
  rfl

theorem same_positions {w w' : World} (who : Who) (same : w.of who = w'.of who) :
    positions (chain w) who.place = positions (chain w') who.place := by
  rw [positions_of, positions_of, same]

/-- The positions of a stage, from the list of the account. -/
macro "positions_seen" : tactic => `(tactic| (
  simp only [World.of]
  looked_up))

def annHeld : Rec.Leg := held SIDE_LONG 1000000000 4611686028427387904 500000000 600000000 500000000
def bobHeld : Rec.Leg := held SIDE_SHORT 1000000000 4611686008427387904 500000000 600000000 500000000
def annSettled : Rec.Leg := held SIDE_LONG 1000000000 4611686029227387904 540000000 648000000 540000000
def bobSettled : Rec.Leg := held SIDE_SHORT 1000000000 4611686007627387904 540000000 648000000 529000000
def bobLess : Rec.Leg := held SIDE_SHORT 979423856 4611686007627387904 528888883 634666659 528888883
def cleoHeld : Rec.Leg := held SIDE_SHORT 20576144 4611686007627387904 11111118 13333342 11111118

theorem traded_ann : positions (chain traded) ann = [annHeld] :=
  (positions_of traded .one).trans (by positions_seen)
theorem traded_bob : positions (chain traded) bob = [bobHeld] :=
  (positions_of traded .two).trans (by positions_seen)
theorem nudged_ann : positions (chain nudged) ann = [annHeld] :=
  (same_positions (w := nudged) (w' := traded) .one (show nudged.ann = traded.ann from rfl)).trans traded_ann
theorem moved_ann : positions (chain moved) ann = [annHeld] :=
  (same_positions (w := moved) (w' := traded) .one (show moved.ann = traded.ann from rfl)).trans traded_ann
theorem moved_bob : positions (chain moved) bob = [bobHeld] :=
  (same_positions (w := moved) (w' := traded) .two (show moved.bob = traded.bob from rfl)).trans traded_bob
theorem annFresh_ann : positions (chain annFresh) ann = [annSettled] :=
  (positions_of annFresh .one).trans (by positions_seen)
theorem annFresh_bob : positions (chain annFresh) bob = [bobHeld] :=
  (same_positions (w := annFresh) (w' := traded) .two (show annFresh.bob = traded.bob from rfl)).trans traded_bob
theorem bobFresh_ann : positions (chain bobFresh) ann = [annSettled] :=
  (same_positions (w := bobFresh) (w' := annFresh) .one (show bobFresh.ann = annFresh.ann from rfl)).trans annFresh_ann
theorem bobFresh_bob : positions (chain bobFresh) bob = [bobSettled] :=
  (positions_of bobFresh .two).trans (by positions_seen)
theorem taken_ann : positions (chain taken) ann = [annSettled] :=
  (same_positions (w := taken) (w' := annFresh) .one (show taken.ann = annFresh.ann from rfl)).trans annFresh_ann
theorem taken_bob : positions (chain taken) bob = [bobLess] :=
  (positions_of taken .two).trans (by positions_seen)
theorem taken_cleo : positions (chain taken) cleo = [cleoHeld] :=
  (positions_of taken .three).trans (by positions_seen)
theorem helped_ann : positions (chain helped) ann = [annSettled] :=
  (positions_of helped .one).trans (by positions_seen)
theorem helped_bob : positions (chain helped) bob = [bobLess] :=
  (same_positions (w := helped) (w' := taken) .two (show helped.bob = taken.bob from rfl)).trans taken_bob
theorem helped_cleo : positions (chain helped) cleo = [cleoHeld] :=
  (same_positions (w := helped) (w' := taken) .three (show helped.cleo = taken.cleo from rfl)).trans taken_cleo
theorem annOut_ann : positions (chain annOut) ann = [annSettled] :=
  (positions_of annOut .one).trans (by positions_seen)
theorem annOut_bob : positions (chain annOut) bob = [bobLess] :=
  (same_positions (w := annOut) (w' := taken) .two (show annOut.bob = taken.bob from rfl)).trans taken_bob
theorem annOut_cleo : positions (chain annOut) cleo = [cleoHeld] :=
  (same_positions (w := annOut) (w' := taken) .three (show annOut.cleo = taken.cleo from rfl)).trans taken_cleo

def annSecond : Rec.Leg :=
  { held SIDE_LONG 10000000 4611686028427387904 5000000 6000000 5000000 with marketId := 2, market := second }
def cleoSecond : Rec.Leg :=
  { held SIDE_SHORT 10000000 4611686008427387904 5000000 6000000 5000000 with marketId := 2, market := second }

theorem crossed_ann : positions (chain crossed) ann = [annSettled, annSecond] :=
  (positions_of crossed .one).trans (by positions_seen)
theorem crossed_cleo : positions (chain crossed) cleo = [cleoHeld, cleoSecond] :=
  (positions_of crossed .three).trans (by positions_seen)
theorem crossed_bob : positions (chain crossed) bob = [bobLess] :=
  (same_positions (w := crossed) (w' := taken) .two (show crossed.bob = taken.bob from rfl)).trans taken_bob
theorem priced_cleo : positions (chain priced) cleo = [] :=
  (positions_of priced .three).trans (by positions_seen)

/-! ### The market -/

/-- The market while Ann and Bob hold 1000 coins each. -/
def live (price slot long short legs crossMarginBuffer lent : UInt64) : Rec.Market :=
  { Rec.Market.readBytes ByteArray.empty with
    status := STATUS_ACTIVE, maxFrontBps := 5000, marketId := 1, dex := dex, oracleAuth := priceKey
    rewardRecipient := rewardKey, crossMarginBufferAuth := crossMarginBufferKey,
        bankruptcyBufferAuth := bankruptcyBufferKey, rentTo := payer, minBankruptcyBufferBps := 0
    imBps := 6000, mmBps := 5000, liqFeeBps := 50, tradeFeeBps := 10, maxMoveBps := 600, maxOi := 1000000000000
    minMm := 1, maxStaleness := 100, markPrice := price, lastOracleSlot := slot, premiumEwma := 4611686018427387904, fundingOwed := 4611686018427387904
    kLong := long, kShort := short, oiLong := 1000000000, oiShort := 1000000000, rawBasisLong := 1000000000
    rawBasisShort := 1000000000, activeLegs := legs, crossMarginBuffer := crossMarginBuffer, crossMarginLent := lent
    bankruptcyBuffer := 100000000, rewardAccrued := 2000000, premiumSlot := 1001 }

theorem market_of (w : World) : marketAt (chain w) market = Rec.Market.readBytes w.market.data :=
  congrArg (fun a : ChainAcct => Rec.Market.readBytes a.data) (holds market_in)

/-- One market is read in the list of its account. -/
macro "market_seen" : tactic => `(tactic| (
  rw [market_of]
  simp only [traded, between, nudged, later, moved, annFresh, bobFresh, taken, helped, annOut, risen, marketOf, marketWith, poolWords]
  rw [market_read]
  exact of_numbers (by decide +kernel)))

theorem traded_market : marketAt (chain traded) market =
    live 1000000 1001 4611686028427387904 4611686008427387904 2 1600000000 0 := by market_seen
theorem nudged_market : marketAt (chain nudged) market =
    live 1040000 1005 4611686028827387904 4611686008027387904 2 1600000000 0 := by market_seen
theorem moved_market : marketAt (chain moved) market =
    live 1080000 1010 4611686029227387904 4611686007627387904 2 1600000000 0 := by market_seen
theorem annFresh_market : marketAt (chain annFresh) market =
    live 1080000 1010 4611686029227387904 4611686007627387904 2 1520000000 80000000 := by market_seen
theorem bobFresh_market : marketAt (chain bobFresh) market =
    live 1080000 1010 4611686029227387904 4611686007627387904 2 1600000000 0 := by market_seen
theorem taken_market : marketAt (chain taken) market =
    live 1080000 1010 4611686029227387904 4611686007627387904 3 1600000000 0 := by market_seen
theorem helped_market : marketAt (chain helped) market = marketAt (chain taken) market :=
  (market_of helped).trans (market_of taken).symm
theorem risen_market : marketAt (chain risen) market =
    live 1100000 1020 4611686029427387904 4611686007427387904 3 1600000000 0 := by market_seen
/-- After the takeover the first market stays as it is, until its last price. -/
theorem still_market {w : World} (same : w.market = taken.market) : marketAt (chain w) market =
    live 1080000 1010 4611686029227387904 4611686007627387904 3 1600000000 0 := by
  rw [← taken_market, market_of, market_of, same]

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
