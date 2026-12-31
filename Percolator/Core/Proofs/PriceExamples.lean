import Percolator.Core.Proofs.PriceSums

/-! # Accepted calls of Op 4, built from record values -/

set_option autoImplicit false

namespace Percolator.Core.Audit.Cranks
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslLifecycle
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Impl

/-- The bytes of a market whose record is `r`. -/
def marketBytes (r : Rec.Market) : ByteArray :=
  applyWordsBytes ⟨Array.replicate Rec.Market.size.toNat 0⟩ r.init.words

private theorem zeros_size : (⟨Array.replicate Rec.Market.size.toNat 0⟩ : ByteArray).size = Rec.Market.size.toNat :=
  Array.size_replicate

private theorem marketBytes_size (r : Rec.Market) : (marketBytes r).size = Rec.Market.size.toNat :=
  (applyWordsBytes_size _ _).trans zeros_size

private theorem marketBytes_read (r : Rec.Market) : Rec.Market.readBytes (marketBytes r) = r :=
  Rec.Market.readBytes_init _ r (by rw [zeros_size]; decide)

private theorem marketBytes_marker (r : Rec.Market) : byteArrayReadU32 (marketBytes r) 0 = Rec.Market.marker :=
  Rec.Market.init_marker _ r (by rw [zeros_size]; decide)

private def priceChain (data : ByteArray) (slot : UInt64 := 77) : Chain :=
  { slot := slot
    accts := fun k => [(⟨key 11, key 1, 7, data, false⟩ : ChainAcct)].find? (·.key == k)
    keysConsistent := fun k a found => beq_iff_eq.mp (by have := List.find?_some found; exact this) }

private def priceMetas := [({ key := key 11, isWritable := true } : TxAccMeta), { key := key 12, isWritable := false }]

private theorem price_bounds (data : ByteArray) (size : data.size = Rec.Market.size.toNat) (ix : ByteArray)
    (short : ix.size = 9) (slot : UInt64) : AgaveTxBounds (priceChain data slot) priceMetas [key 12] ix := by
  have held : (priceChain data slot).acctOrEmpty (key 11) = ⟨key 11, key 1, 7, data, false⟩ := rfl
  have other : (priceChain data slot).acctOrEmpty (key 12) = emptyChainAcct (key 12) := rfl
  unfold AgaveTxBounds
  simp only [priceMetas, List.length_cons, List.length_nil, List.forall_mem_cons, List.not_mem_nil, held, other,
    txAccSpecs, totalAccsBytes, size, short]
  simp [txAccSpecsAux, accOffsetNat, held, other, size]
  decide +kernel

private def priceCall (data : ByteArray) (size : data.size = Rec.Market.size.toNat) (ix : ByteArray)
    (isOp : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.updateOracle) (short : ix.size = 9) (slot : UInt64 := 77) :
    Price where
  c := priceChain data slot
  pid := key 1
  sg := [key 12]
  ix := ix
  metas := priceMetas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := price_bounds data size ix short slot
  opcode := isOp
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- Some bytes hold the record `r`. The calls below only know that, so nothing has to run the bytes. -/
private theorem some_market (r : Rec.Market) : ∃ data : ByteArray, data.size = Rec.Market.size.toNat ∧
    Rec.Market.readBytes data = r ∧ byteArrayReadU32 data 0 = Rec.Market.marker :=
  ⟨marketBytes r, marketBytes_size r, marketBytes_read r, marketBytes_marker r⟩

/-- An active market with the price key `12`, both indices at their start, and no premium. -/
private def fresh : Rec.Market :=
  { (default : Rec.Market) with
    status := STATUS_ACTIVE, oracleAuth := key 12, crossMarginBufferAuth := key 13, marketId := 1, minMm := 1,
    kLong := K_ZERO, kShort := K_ZERO, premiumEwma := PREM_ZERO, fundingOwed := PREM_ZERO }

/-- One contract on each side at price 1000000, ten percent budget, funding up to 100. -/
private def held : Rec.Market :=
  { fresh with markPrice := 1000000, maxMoveBps := 1000, mmBps := 6200, imBps := 7200, oiLong := 1, oiShort := 1,
               rawBasisLong := 1,
               rawBasisShort := 1, fundingCfg := (100 : UInt64) <<< 32 }

/-- `held`, with the long side cut to one contract of three units. -/
private def cut : Rec.Market := { held with rawBasisLong := 3 }

/-- `held`, with a premium that longs pay. -/
private def dear : Rec.Market := { held with premiumEwma := PREM_ZERO + 1000000000 }

private theorem fresh_limits : Limits fresh := by
  unfold Limits Lending
  decide +kernel

private theorem cut_limits : Limits cut := by
  unfold Limits Lending
  decide +kernel

private theorem dear_limits : Limits dear := by
  unfold Limits Lending
  decide +kernel

/-- The instruction that gives the price `p`. -/
private def priceIx (p : UInt64) : ByteArray := ⟨(IxOp.updateOracle :: u64ToLeBytes p).toArray⟩

/-- An accepted-looking call: the market holds `r`, the slot is `slot` and the price `p`. -/
private structure Made (r : Rec.Market) (slot p : UInt64) (d : Price) : Prop where
  before : d.mkt.before = r
  slot : d.c.slot = slot
  new : d.new = p
  record : MarketAt d.mkt.old d.pid
  oracle : d.oracle.key = key 12
  metas : d.metas = priceMetas
  signed : d.oracle.signed
  writable : d.mkt.writable
  size : d.ix.size = 9

private theorem made (r : Rec.Market) (slot p : UInt64) (read : byteArrayReadU64 (priceIx p) 1 = p) :
    ∃ d : Price, Made r slot p d := by
  obtain ⟨data, size, holds, marker⟩ := some_market r
  refine ⟨priceCall data size (priceIx p) ⟨by exact Nat.succ_pos _, rfl⟩ rfl slot,
    holds, rfl, read, ⟨show (7 : UInt64) ≠ 0 by decide, rfl, size, marker⟩, rfl, rfl, List.mem_cons_self, rfl, rfl⟩

/-- The arithmetic of a call that was made, on the numbers it was made with. -/
local macro "numbers" h:ident : tactic =>
  `(tactic| (
    simp only [Price.kLong, Price.kShort, Price.remLong, Price.remShort, Price.long, Price.short, Price.exact,
      Price.step, Price.gain, Price.took, Price.left, Price.charged, Price.funding, Price.owed, Price.diff,
      Price.budget, Price.dt, Price.empty, Made.before $h, Made.slot $h, Made.new $h]
    decide +kernel))

private theorem accepted {r : Rec.Market} {slot p : UInt64} {d : Price} (h : Made r slot p d) (lim : Limits r)
    (active : r.status = STATUS_ACTIVE) (auth : r.oracleAuth = key 12)
    (rest : r.lastOracleSlot < slot ∧ 0 < p ∧ p ≤ MAX_PRICE ∧ (d.empty ∨ Fits d.budget ∧ d.diff ≤ d.budget ∧
      Fits (d.budget * K_SCALE.toNat)) ∧
      (max r.oiLong.toNat r.oiShort.toNat * p.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤
        MAX_MKT_NOTIONAL.toNat ∧ Fits d.step ∧ 0 ≤ d.kLong ∧ 0 ≤ d.kShort ∧ Fits d.kLong.toNat ∧
      Fits d.kShort.toNat) : d.ok := by
  refine (price_works d (h.before ▸ lim)).mpr ?_
  unfold Price.Allowed
  dsimp only
  rw [h.before, h.slot, h.new, h.oracle]
  refine ⟨h.metas ▸ rfl, ?_, h.size, h.writable, h.signed, h.record, active, auth, rest⟩
  show (d.metas.map (·.key)).Nodup
  rw [h.metas]
  decide

/-- The premise of Op 4's sentences and an accepted call hold together: each call below that the page's examples
speak of has a market within the limits. The last part is two updates against one. -/
theorem price_examples_within : (∃ d : Price, Positions.Limits d.mkt.before ∧ d.ok ∧ d.mkt.before.markPrice = 0) ∧
  (∃ d : Price, Positions.Limits d.mkt.before ∧ d.ok ∧ ¬ d.empty ∧ d.funding ≠ 0) ∧
  -- a move and the same move back on a side that was cut, where something is left over
  (∃ d e : Price, Positions.Limits d.mkt.before ∧ Positions.Limits e.mkt.before ∧ d.ok ∧ e.ok ∧ e.gain = -d.gain ∧
    e.mkt.before = d.mkt.after ∧ d.mkt.before.oiLong < d.mkt.before.rawBasisLong ∧
    d.mkt.after.remLong ≠ d.mkt.before.remLong) ∧
  -- two updates against one, with something charged
  ∃ d e f : Price, Positions.Limits d.mkt.before ∧ d.ok ∧ e.ok ∧ f.ok ∧ ¬ d.empty ∧
    f.mkt.before = d.mkt.before ∧ d.new = d.mkt.before.markPrice ∧ e.mkt.before = d.mkt.after ∧
    e.c.slot = f.c.slot ∧ e.new = f.new ∧
    f.c.slot.toNat ≤ d.mkt.before.lastOracleSlot.toNat + SLOTS_PER_8H.toNat * 10 ∧
    d.owed.natAbs ≤ Funding.top d.mkt.before * (SLOTS_PER_8H.toNat * 10) ∧
    f.owed.natAbs ≤ Funding.top d.mkt.before * (SLOTS_PER_8H.toNat * 10) ∧ d.took ≠ 0 := by
  -- a first price
  obtain ⟨first, m1⟩ := made fresh 77 100 (by decide +kernel)
  have firstOk : first.ok := accepted m1 fresh_limits rfl rfl (by
    unfold Fits
    refine ⟨by decide, by decide, by decide, .inl ?_, by decide +kernel, ?_⟩
    · unfold Price.empty
      rw [m1.before]
      decide
    · refine ⟨by numbers m1, by numbers m1, by numbers m1, by numbers m1, by numbers m1⟩)
  -- a price with funding
  obtain ⟨paid, m2⟩ := made dear 77 1000000 (by decide +kernel)
  have paidOk : paid.ok := accepted m2 dear_limits rfl rfl (by
    unfold Fits
    refine ⟨by decide, by decide, by decide, .inr ⟨by numbers m2, by numbers m2, by numbers m2⟩,
      by decide +kernel, by numbers m2, by numbers m2, by numbers m2, by numbers m2, by numbers m2⟩)
  have full : ¬ paid.empty := by
    unfold Price.empty
    rw [m2.before]
    decide
  have funding : paid.funding = 10694 := by numbers m2
  have charged : paid.took = 76996800000 := by numbers m2
  -- a price down and up again, with one contract of three units
  obtain ⟨down, m3⟩ := made cut 77 999999 (by decide +kernel)
  have downOk : down.ok := accepted m3 cut_limits rfl rfl (by
    unfold Fits
    refine ⟨by decide, by decide, by decide, .inr ⟨by numbers m3, by numbers m3, by numbers m3⟩,
      by decide +kernel, by numbers m3, by numbers m3, by numbers m3, by numbers m3, by numbers m3⟩)
  have downLimits : Limits down.mkt.before := m3.before ▸ cut_limits
  have afterDown := (price_effect down downLimits downOk).1
  have values : down.left = 0 ∧ down.kLong.toNat = 4611686018427384570 ∧ down.kShort.toNat = 4611686018427397904 ∧
      down.remLong.toNat = 2 ∧ down.remShort.toNat = 0 ∧ down.gain = -10000 := by
    refine ⟨by numbers m3, by numbers m3, by numbers m3, by numbers m3, by numbers m3, by numbers m3⟩
  have upMarket : down.mkt.after = { cut with
      markPrice := 999999, lastOracleSlot := 77, kLong := 4611686018427384570, kShort := 4611686018427397904,
      remLong := 2, remShort := 0 } := by
    rw [afterDown, m3.before, m3.new, m3.slot, values.1, values.2.1, values.2.2.1, values.2.2.2.1,
      values.2.2.2.2.1]
    rfl
  have upLimits : Limits down.mkt.after := limits_after down downLimits downOk
  obtain ⟨up, m4⟩ := made down.mkt.after 78 1000000 (by decide +kernel)
  have m4' := upMarket ▸ m4
  have upOk : up.ok := accepted m4' (upMarket ▸ upLimits) rfl rfl (by
    unfold Fits
    refine ⟨by decide, by decide, by decide, .inr ⟨by numbers m4', by numbers m4', by numbers m4'⟩,
      by decide +kernel, by numbers m4', by numbers m4', by numbers m4', by numbers m4', by numbers m4'⟩)
  have opposite : up.gain = -down.gain := by
    rw [values.2.2.2.2.2]
    numbers m4'
  -- two updates against one
  have paidLimits : Limits paid.mkt.before := m2.before ▸ dear_limits
  have afterPaid := (price_effect paid paidLimits paidOk).1
  have paidValues : paid.left = 3200000 ∧ paid.kLong.toNat = 4611686018427377210 ∧
      paid.kShort.toNat = 4611686018427398598 ∧ paid.remLong.toNat = 0 ∧ paid.remShort.toNat = 0 := by
    refine ⟨by numbers m2, by numbers m2, by numbers m2, by numbers m2, by numbers m2⟩
  have midMarket : paid.mkt.after = { dear with
      lastOracleSlot := 77, fundingOwed := PREM_ZERO + 3200000, kLong := 4611686018427377210,
      kShort := 4611686018427398598 } := by
    rw [afterPaid, m2.before, m2.new, m2.slot, paidValues.1, paidValues.2.1, paidValues.2.2.1, paidValues.2.2.2.1,
      paidValues.2.2.2.2]
    rfl
  have midLimits : Limits paid.mkt.after := limits_after paid paidLimits paidOk
  obtain ⟨second, m5⟩ := made paid.mkt.after 150 1000000 (by decide +kernel)
  have m5' := midMarket ▸ m5
  have secondOk : second.ok := accepted m5' (midMarket ▸ midLimits) rfl rfl (by
    unfold Fits
    refine ⟨by decide, by decide, by decide, .inr ⟨by numbers m5', by numbers m5', by numbers m5'⟩,
      by decide +kernel, by numbers m5', by numbers m5', by numbers m5', by numbers m5', by numbers m5'⟩)
  obtain ⟨once, m6⟩ := made dear 150 1000000 (by decide +kernel)
  have onceOk : once.ok := accepted m6 dear_limits rfl rfl (by
    unfold Fits
    refine ⟨by decide, by decide, by decide, .inr ⟨by numbers m6, by numbers m6, by numbers m6⟩,
      by decide +kernel, by numbers m6, by numbers m6, by numbers m6, by numbers m6, by numbers m6⟩)
  refine ⟨⟨first, m1.before ▸ fresh_limits, firstOk, by rw [m1.before]; rfl⟩,
    ⟨paid, paidLimits, paidOk, full, by rw [funding]; decide⟩,
    ⟨down, up, downLimits, m4.before ▸ upLimits, downOk, upOk, opposite, m4.before, ?_, ?_⟩,
    paid, second, once, paidLimits, paidOk, secondOk, onceOk, full, ?_, ?_, m5.before, ?_, ?_, ?_, ?_, ?_,
    by rw [charged]; decide⟩
  · rw [m3.before]
    decide
  · rw [upMarket, m3.before]
    decide
  · rw [m6.before, m2.before]
  · rw [m2.new, m2.before]
    rfl
  · rw [m5.slot, m6.slot]
  · rw [m5.new, m6.new]
  · rw [m6.slot, m2.before]
    decide
  · rw [m2.before]
    numbers m2
  · rw [m2.before]
    numbers m6

theorem price_examples : Price.Examples := by
  obtain ⟨⟨a, -, ha⟩, ⟨b, -, hb⟩, ⟨d, e, -, -, hd⟩, -⟩ := price_examples_within
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, d, e, hd⟩

end Percolator.Core.Audit.Cranks
