import Percolator.Core.Proofs.StoryPaid

/-!
# One history of Core: the first three prices
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

theorem small_nextSlot : Small nextSlot := small_of (by decide +kernel)
theorem small_between : Small between := small_of (by decide +kernel)
theorem small_later : Small later := small_of (by decide +kernel)

/-- The market with a new price, and what follows from it. -/
def repriced (slot price owed long short : UInt64) (m : Rec.Market) : Rec.Market :=
  { m with
    markPrice := price, lastOracleSlot := slot, fundingOwed := owed, kLong := long, kShort := short,
    remLong := 0, remShort := 0 }

theorem first_record : repriced 1001 1000000 4611686018427387904 4611686028427387904 4611686008427387904
    (Rec.Market.readBytes nextSlot.market.data) = Rec.Market.readBytes priced.market.data := by market_record

theorem nudge_record : repriced 1005 1040000 4611686018427387904 4611686028827387904 4611686008027387904
    (Rec.Market.readBytes between.market.data) = Rec.Market.readBytes nudged.market.data := by market_record

theorem second_record : repriced 1010 1080000 4611686018427387904 4611686029227387904 4611686007627387904
    (Rec.Market.readBytes later.market.data) = Rec.Market.readBytes moved.market.data := by market_record

theorem price_numbers {w : World} (small : Small w) (x : Which) (new : UInt64) {owed long short : UInt64}
    (h1 : UInt64.ofNat (PREM_ZERO.toNat + (priceCall small x new).left).toNat = owed)
    (h2 : UInt64.ofNat (priceCall small x new).kLong.toNat = long)
    (h3 : UInt64.ofNat (priceCall small x new).kShort.toNat = short)
    (h4 : (priceCall small x new).new = new)
    (h5 : UInt64.ofNat (priceCall small x new).remLong.toNat = 0)
    (h6 : UInt64.ofNat (priceCall small x new).remShort.toNat = 0) {b : Body}
    (record : repriced w.slot new owed long short (Rec.Market.readBytes (w.mkt x).data) =
      Rec.Market.readBytes b.data) : let d := priceCall small x new
    { d.mkt.before with
      markPrice := d.new, lastOracleSlot := d.c.slot
      fundingOwed := UInt64.ofNat (PREM_ZERO.toNat + d.left).toNat
      kLong := UInt64.ofNat d.kLong.toNat, kShort := UInt64.ofNat d.kShort.toNat
      remLong := UInt64.ofNat d.remLong.toNat, remShort := UInt64.ofNat d.remShort.toNat } =
      Rec.Market.readBytes b.data := by
  subst h1 h2 h3
  dsimp only
  rw [h4, h5, h6]
  have was : (priceCall small x new).mkt.before = Rec.Market.readBytes (w.mkt x).data :=
    congrArg (fun a : ChainAcct => Rec.Market.readBytes a.data) (holds (mkt_in x))
  rw [was]
  exact record

instance (n : Nat) : Decidable (Audit.Fits n) := inferInstanceAs (Decidable (n < 2 ^ 64))

/-- The market that the price call finds. -/
theorem price_before {w : World} (small : Small w) (x : Which) (new : UInt64) :
    (priceCall small x new).mkt.before = Rec.Market.readBytes (w.mkt x).data :=
  congrArg (fun a : ChainAcct => Rec.Market.readBytes a.data) (holds (mkt_in x))

/-- Unfolds the words of a price call down to the market, and reads it from the list of its words, each word once.
`defs` are the definitions of the stage. -/
syntax "price_words" (" [" ident,* "]")? : tactic

open Percolator.Core.Audit.Cranks in
macro_rules
  | `(tactic| price_words) => `(tactic| price_words [withMarket, withAnn, withBob, withCleo, annPaid, bobPaid,
      cleoPaid, receiptsBlank, crossMarginBufferMarked, crossMarginBufferMade, bankruptcyBufferMarked,
          bankruptcyBufferMade, crossMarginBufferShared, crossMarginBacked,
      bankruptcyBufferShared, bankruptcyBacked, nextSlot, priced, traded, between, nudged, later, moved, taken, helped, annOut,
          withSecond, soon,
      bothPriced, crossed, idle, risen, silent, old])
  | `(tactic| price_words [$defs,*]) => do
    let own ← defs.getElems.mapM fun d => `(Lean.Parser.Tactic.simpLemma| $d:ident)
    `(tactic| simp only [Positions.Limits, Positions.Lending, Price.left, Price.kLong, Price.kShort, Price.remLong,
      Price.remShort, Price.long, Price.short, Price.exact, Price.step, Price.gain, Price.funding, Price.charged,
      Price.owed, Price.budget, Price.diff, Price.empty, Price.dt, price_before, World.mkt, marketOf, marketWith,
      poolWords, market_read, $own,*])

/-- A fact about a price call, computed. -/
macro "price_facts" : tactic => `(tactic| (
  price_words
  decide +kernel))

theorem first_allowed : (priceCall small_nextSlot .one 1000000).Allowed := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | price_facts
    | decided

theorem nudge_allowed : (priceCall small_between .one 1040000).Allowed := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | price_facts
    | decided

theorem second_allowed : (priceCall small_later .one 1080000).Allowed := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | price_facts
    | decided

theorem to_priced : Leads nextSlot (priceMetas .one) [priceKey] (priceData 1000000) priced :=
  price_step small_nextSlot .one priced.market ⟨by decide +kernel, by decide +kernel⟩ ⟨rfl, rfl, by decide⟩ 1000000
    (by price_facts) first_allowed (price_numbers _ _ _ (by price_facts) (by price_facts) (by price_facts)
      (by decide +kernel) (by price_facts) (by price_facts) first_record)

theorem to_nudged : Leads between (priceMetas .one) [priceKey] (priceData 1040000) nudged :=
  price_step small_between .one nudged.market ⟨by decide +kernel, by decide +kernel⟩ ⟨rfl, rfl, by decide⟩ 1040000
    (by price_facts) nudge_allowed (price_numbers _ _ _ (by price_facts) (by price_facts) (by price_facts)
      (by decide +kernel) (by price_facts) (by price_facts) nudge_record)

theorem to_moved : Leads later (priceMetas .one) [priceKey] (priceData 1080000) moved :=
  price_step small_later .one moved.market ⟨by decide +kernel, by decide +kernel⟩ ⟨rfl, rfl, by decide⟩ 1080000
    (by price_facts) second_allowed (price_numbers _ _ _ (by price_facts) (by price_facts) (by price_facts)
      (by decide +kernel) (by price_facts) (by price_facts) second_record)

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
