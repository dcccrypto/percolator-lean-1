import Percolator.Matchers.Proofs.PropAmmQuote

/-!
# The PropAMM answers every request of Percolator

`accepted` puts the quote's sentences together for one request: it goes through, and the answer is one that
Percolator takes. It is a theorem about the matcher's own instruction; how Percolator calls it is Percolator's side.

The PropAMM does not use the taker's limit: Core does not pass it on, though a matcher can read
it in the instructions sysvar. What it promises is a price inside the band of the request, so a limit at or beyond the
band's far edge is kept.
-/
set_option autoImplicit false

namespace Percolator.PropAmm.Proofs
open LeanSVM LeanSVM.Verify Percolator Percolator.PropAmm Percolator.PropAmm.Audit

/-- **The account** is set up and ready: three different accounts, the context is one of this program's, can be
written, is not paused, and has settings that `UpdatePropAmm` accepts. -/
def SetUp (d : Quote) : Prop :=
  d.metas.length = QuoteAcc.count ∧ d.Distinct ∧ d.context.writable ∧ IsContext d.context.old d.pid ∧
  d.settings.paused = 0 ∧ 0 < d.settings.maxFillQty ∧ d.settings.allowedCount.toNat ≤ 8 ∧
  d.settings.halfSpreadBps ≤ BPS_DEN ∧
  NeverOverflows d.settings.halfSpreadBps d.settings.impactBps d.settings.maxFillQty d.settings.maxAge
    d.settings.staleCentiBps

/-- The largest distance that the settings ask for at this mark, for a price of this age. -/
def widest (d : Quote) (a : MatcherRow) (age : Nat) : Nat :=
  a.mark.toNat * (100 * (d.settings.halfSpreadBps.toNat +
    d.settings.maxFillQty.toNat * d.settings.impactBps.toNat / POS_SCALE.toNat) +
      d.settings.staleCentiBps.toNat * age) / 1000000

/-- **A row of Percolator** that this matcher can serve: something is asked, the mark is above 0 and the far edge of
the band is not above the largest price, the band is under 100%, and the market has a young enough noted price that is
so close to the mark that even the widest spread stays inside the band. -/
def CanServe (d : Quote) (a : MatcherRow) : Prop :=
  a.oldPrice = 0 ∧ a.takerBuys ≤ 1 ∧ 0 < a.qty ∧ 0 < a.mark ∧
  a.mark.toNat + a.mark.toNat * a.bandBps.toNat / BPS_DEN.toNat ≤ MAX_PRICE.toNat ∧ a.bandBps < BPS_DEN ∧
  ∃ real age, Noted d.context.old.data d.now a.marketId real age ∧
    (real.toNat - a.mark.toNat) + (a.mark.toNat - real.toNat) + widest d a age ≤
      a.mark.toNat * a.bandBps.toNat / BPS_DEN.toNat

/-- The request has 1 to 8 rows, all there, and each one is served. -/
def CoreRequest (d : Quote) : Prop :=
  1 ≤ d.count ∧ d.count ≤ 8 ∧ 16 + d.count * 48 ≤ d.ix.size ∧ ∀ j < d.count, CanServe d (d.ask j)

theorem distance_le (d : Quote) (a : MatcherRow) (age : Nat) : d.distance a age ≤ widest d a age := by
  have halved : d.half a ≤ d.settings.halfSpreadBps.toNat := by
    unfold Quote.half
    dsimp only
    split
    · exact Nat.le_refl _
    · exact Nat.sub_le _ _
  have filled : d.impact a ≤ d.settings.maxFillQty.toNat * d.settings.impactBps.toNat / POS_SCALE.toNat := by
    refine Nat.div_le_div_right (Nat.mul_le_mul_right _ ?_)
    refine UInt64.le_iff_toNat_le.mp ?_
    unfold Quote.filled
    change (if a.qty ≤ d.settings.maxFillQty then a.qty else d.settings.maxFillQty) ≤ _
    split
    · assumption
    · exact UInt64.le_refl _
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add halved filled)) _))

/-- A noted price that serves is at most `maxAge` old, so its distance is at most the widest one. -/
theorem distance_le_widest (d : Quote) (a : MatcherRow) (table : ByteArray) (now : Oracle.Now)
    (market real : UInt64) (age : Nat) (noted : Noted table now market real age)
    (same : view table = d.settings) : d.distance a age ≤ widestDistance d.settings a.mark.toNat := by
  obtain ⟨i, -, -, -, young, aged⟩ := noted
  have old : age ≤ d.settings.maxAge.toNat := by
    rw [aged, ← same]
    unfold Percolator.Oracles.Audit.AdapterRead.Young at young
    unfold Audit.age
    split at young <;> rename_i pyth
    · rw [ite_eq_left pyth]
      omega
    · rw [ite_eq_right pyth]
      omega
  exact Nat.le_trans (distance_le d a age)
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ old) _)))

theorem takerPaysAtMostTheWidestDistance : TakerPaysAtMostTheWidestDistance := by
  intro d ok j small
  obtain ⟨⟨-, -, -, quotes, -⟩, -⟩ := quoteEffect d ok
  obtain ⟨⟨real, age, noted, price⟩, -⟩ := quotes j small
  have most := distance_le_widest d (d.ask j) _ _ _ _ _ noted rfl
  refine ⟨real, age, noted, fun buys => ?_, fun sells => ?_⟩
  · rw [price]
    unfold Quote.price
    rw [ite_eq_left buys]
    omega
  · rw [price]
    unfold Quote.price
    rw [ite_eq_right (fun h => h sells)]
    omega

theorem allowed_of (d : Quote) (ready : SetUp d) (asked : CoreRequest d) : d.Allowed := by
  obtain ⟨metas, distinct, writable, isContext, paused, fill, listed, half, fits⟩ := ready
  obtain ⟨some_, few, long, served⟩ := asked
  refine ⟨metas, distinct, by omega, writable, isContext, paused, some_, few, long, fill, listed, half, fits,
    fun j small => ?_⟩
  obtain ⟨old, side, qty, mark, edge, band, real, age, noted, close⟩ := served j small
  have markMost : (d.ask j).mark ≤ MAX_PRICE := UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_add_right _ _) edge)
  refine ⟨old, side, qty, mark, markMost, UInt64.le_of_lt band, real, age, noted, ?_⟩
  have far := distance_le d (d.ask j) age
  have positive : 0 < (d.ask j).mark.toNat := UInt64.lt_iff_toNat_lt.mp mark
  have under : (d.ask j).mark.toNat * (d.ask j).bandBps.toNat / BPS_DEN.toNat < (d.ask j).mark.toNat :=
    (Nat.div_lt_iff_lt_mul (show 0 < BPS_DEN.toNat by decide)).mpr
      (Nat.mul_lt_mul_of_pos_left (UInt64.lt_iff_toNat_lt.mp band) positive)
  unfold Quote.Fits Quote.price
  split <;> omega

/-- **Percolator takes the answer.** For a ready context and a request of served rows the quote succeeds; the answer
is good (number, no error, every price above 0 and every size from 1 to the one asked); every price is inside the
band, so a taker whose limit is at or beyond the band's edge gets it; and only the context changes. -/
theorem accepted (d : Quote) (ready : SetUp d) (asked : CoreRequest d) :
    d.ok ∧
    MatcherRequest.GoodAnswer d.context.new.data d.number d.count d.ask ∧
    (∀ j < d.count,
      let a := d.ask j
      let price := (quotePrice d.context.new.data j).toNat
      let edge := a.mark.toNat * a.bandBps.toNat / BPS_DEN.toNat
      ∀ limit : Nat, (a.takerBuys ≠ 0 → a.mark.toNat + edge ≤ limit → price ≤ limit) ∧
        (a.takerBuys = 0 → limit + edge ≤ a.mark.toNat → limit ≤ price)) ∧
    d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = [] := by
  have ok : d.ok := (quoteExactlyWhenAllowed.2 d).mpr (allowed_of d ready asked)
  obtain ⟨-, data, only, calls⟩ := quoteEffect d ok
  refine ⟨ok, quoteGoodAnswer d ok, fun j small => ?_, data, only, calls⟩
  have good := quoteGood d ok j small
  dsimp only at good ⊢
  obtain ⟨-, -, -, -, -, ⟨-, -, inBand⟩, -, -⟩ := good
  intro limit
  exact ⟨fun _ _ => by omega, fun _ _ => by omega⟩

/-- **The same in Percolator's words**, for the data that it sends: `r.bytes`. The answer is a good one for the number
and the rows of `r`. -/
theorem takes_request (d : Quote) (ready : SetUp d) (r : MatcherRequest) (sent : d.ix = ⟨r.bytes.toArray⟩)
    (some_ : 1 ≤ r.asks.length) (few : r.asks.length ≤ 8) (served : ∀ a ∈ r.asks, CanServe d a.asRow) :
    d.ok ∧ MatcherRequest.GoodAnswer d.context.new.data r.number r.asks.length
      (MatcherRequest.row ⟨r.bytes.toArray⟩) := by
  have count : d.count = r.asks.length := by
    unfold Quote.count
    rw [sent, r.count_bytes, UInt8.toNat_ofNat_of_lt' (show r.asks.length < UInt8.size by
      simp only [UInt8.size]; omega)]
  have number : d.number = r.number := by
    unfold Quote.number
    rw [sent, r.number_bytes]
  have ask : d.ask = MatcherRequest.row ⟨r.bytes.toArray⟩ := by
    funext j
    unfold Quote.ask
    rw [sent]
  have asked : CoreRequest d := by
    refine ⟨count ▸ some_, count ▸ few, ?_, fun j small => ?_⟩
    · rw [sent, r.size_bytes, count]
      omega
    · rw [count] at small
      rw [ask, r.row_bytes j small]
      exact served _ (List.getElem_mem small)
  obtain ⟨ok, good, -⟩ := accepted d ready asked
  rw [number, count, ask] at good
  exact ⟨ok, good⟩

end Percolator.PropAmm.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.PropAmm.Proofs."
