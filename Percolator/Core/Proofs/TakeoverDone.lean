import Percolator.Core.Audit.TakeoverWords
import Percolator.Core.Proofs.TakeoverPiece
import Percolator.Core.Proofs.TradeDone

/-!
# What an accepted takeover did, as one statement

The shape between the program and the sentences, as `TradeDone` is for the trades. Whoever proves the program shows
`Done h` for every accepted call; the sentences are proved from `Done h` alone.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.TakeoverText (Hit)
open Percolator.Core.Impl.TradeFill (Book Position Purse)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith read purseOf SameAccount Stored)

/-- One portfolio after the takeover: its purse `w`, and its position `y` in the market. -/
structure Side (h : Hit) (p : Pubkey) (w : Purse) (y : Position) : Prop where
  account : SameAccount h.before h.after p
  header : portfolioAt h.after p = { portfolioAt h.before p with
    capital := w.free, totalLockedMm := w.locked, totalMm := w.allMm, totalIm := w.allIm }
  here : Stored h.after p h.market h.m.marketId y
  /-- The other positions, record for record. -/
  others : ∀ k, k ≠ h.market → legsIn h.after p k = legsIn h.before p k
  /-- A free place is all zeros, and the header's sums are those of the positions. -/
  sound : (∀ j < 8, (positionIn (h.after.acctOrEmpty p).data j).active = 0 →
    positionIn (h.after.acctOrEmpty p).data j = noPosition) ∧ SumsExact (h.after.acctOrEmpty p).data

open Classical in
/-- **What an accepted takeover did.** The checks passed, the plain calculation succeeds on the numbers read from the
    records before, the records after hold its results, and nothing else changed. -/
structure Done (h : Hit) : Prop where
  two : h.loser ≠ h.taker
  /-- A call does not move the clock. -/
  slot : h.after.slot = h.before.slot
  records : PortfolioOf h.before h.pid h.dex h.loser ∧ PortfolioOf h.before h.pid h.dex h.taker ∧
    MarketOf h.before h.pid h.dex h.market
  active : h.m.status = STATUS_ACTIVE ∧ h.asks ≠ 0
  /-- A refresh would change nothing. So the fill inside the takeover settles nothing. -/
  upToDate : UpToDate h.before h.loser ∧ UpToDate h.before h.taker
  calculation : ∃ (gains : UInt64) (m' : Book) (x' y' : Position) (p' q' : Purse),
    gains.toNat = min (h.gains h.loser) (2 ^ 64 - 1) ∧
    (Impl.Takeover.takeOver (termsOf h.m) h.m.liqFeeBps h.asks gains
      (decide (Young h.before h.m ∧ Priced h.before h.taker)) (bookOf h.m)
      (read h.before h.loser h.market) (read h.before h.taker h.market)
      (purseOf h.before h.loser) (purseOf h.before h.taker)).eval = .ok (m', (x', p'), (y', q')) ∧
    SameAccount h.before h.after h.market ∧ marketAt h.after h.market = marketWith h.m m' ∧
    Side h h.loser p' x' ∧ Side h h.taker q' y' ∧
    ∀ k, k ∉ [h.market, h.loser, h.taker] → h.after.acctOrEmpty k = h.before.acctOrEmpty k

end Percolator.Core.Proofs.TakeoverDone
