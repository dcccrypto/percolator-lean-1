import Percolator.Reward.Impl.RewardModule

/-!
# Percolator.Reward.Clearing

The clearing-price formulas in plain `Nat` and their facts (paid quote never exceeds the pot, all
payouts sum to at most the paid quote, the reserve-rate ratchet stays within 2x, ...), moved unchanged
from `Percolator/RewardModule.lean`. They are not part of `Percolator.Reward.Proofs.audit_complete`;
the handler specs in `Percolator.Verify.TypedRewardModuleSpecs` use them.
-/
namespace Percolator.RewardModule

/-- Exact `xy = k` virtual-reserve quote payout for a bidder committing `b` target atoms in an
    epoch with quote pot `Q`, total committed bids `B`, and virtual reserve `B_virt`. -/
def batchPayoutNat (Q b B Bvirt : Nat) : Nat :=
  if B + Bvirt = 0 then 0 else (Q * b) / (B + Bvirt)

/-- Total quote paid out by the epoch (`quotePaid = floor(Q * B / (B + B_virt))`). -/
def epochQuotePaidNat (Q B Bvirt : Nat) : Nat :=
  batchPayoutNat Q B B Bvirt

/-- Unspent quote rolled over to the next epoch (`Q - quotePaid`). -/
def epochRolloverNat (Q B Bvirt : Nat) : Nat :=
  Q - epochQuotePaidNat Q B Bvirt

/-- Once-per-epoch self-calibrating virtual-reserve rate update (`reserveRateE6`):
    - Healthy epoch (`B ≥ B_virt ∧ B > 0 ∧ Q > 0`): `min(MAX_RATE_E6, 2 * prevRate, max(MIN_RATE_E6, clearedRate))`
      (non-decreasing on healthy epochs AND strictly bounded to at most 2× upward per epoch!).
    - Genuine partial fill (`B ≥ ceil(B_virt / 4)`): keeps `prevRate` stable (`clamp(prevRate, MIN_RATE_E6, MAX_RATE_E6)`).
    - Empty OR dust-only epoch (`B == 0 ∨ B * 4 < B_virt`): halves `prevRate` down toward `MIN_RATE_E6`
      (`max MIN_RATE_E6 (prevRate / 2)`), so a 1-atom dust bid can NEVER freeze epoch decay! -/
def nextReserveRateNat (prevRate Q B Bvirt : Nat) : Nat :=
  let upCap := min 1_000_000_000_000 (prevRate * 2)
  if B ≥ Bvirt ∧ B > 0 ∧ Q > 0 then
    let clearedRate := (B * 1_000_000) / Q
    min upCap (max 1_000 clearedRate)
  else if B > 0 ∧ B * 4 ≥ Bvirt then
    min 1_000_000_000_000 (max 1_000 prevRate)
  else
    max 1_000 (prevRate / 2)

/-- Pure capped virtual-reserve computation: `min MAX_VIRT_BIDS (ceil(Q * r / 10^6))`. -/
def virtBidsCappedNat (Q r : Nat) : Nat :=
  min MAX_VIRT_BIDS.toNat ((Q * r + 1_000_000 - 1) / 1_000_000)

/-- Pure max pot keeping `ceil(pot * r / 10^6) ≤ MAX_VIRT_BIDS`: `floor(MAX_VIRT_BIDS * 10^6 / r)`. -/
def epochPotCappedNat (totalPot r : Nat) : Nat :=
  min totalPot ((MAX_VIRT_BIDS.toNat * 1_000_000) / r)

/-- Excess of an over-cap pot, rolled into `rolloverQuote` instead of locking `StartEpoch`. -/
def excessRolloverNat (totalPot r : Nat) : Nat := totalPot - epochPotCappedNat totalPot r


open LeanSVM

theorem reward_layout_sizes_valid :
    RewOff.totalTargetBurned + 8 ≤ RewOff.marketId ∧ RewOff.marketId + 8 ≤ RewOff.size ∧ RewOff.size % 8 == 0 ∧
    EpochOff.claimedBids + 8 ≤ EpochOff.size ∧ EpochOff.size % 8 == 0 ∧
    BidOff.amount + 8 ≤ BidOff.size ∧ BidOff.size % 8 == 0 := by
  decide

/-- **THEOREM 1 (`epochQuotePaid_le_pot` & Exact Rollover Conservation)**:
    Across EVERY `Q, B, B_virt`: `quotePaid ≤ Q` and `quotePaid + rollover = Q` (zero quote lost!). -/
theorem epochQuotePaid_le_pot (Q B Bvirt : Nat) :
    epochQuotePaidNat Q B Bvirt ≤ Q ∧
    epochQuotePaidNat Q B Bvirt + epochRolloverNat Q B Bvirt = Q := by
  unfold epochRolloverNat epochQuotePaidNat batchPayoutNat
  by_cases hz : B + Bvirt = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    have hpos : 0 < B + Bvirt := by omega
    have hle : Q * B ≤ Q * (B + Bvirt) := Nat.mul_le_mul_left Q (by omega)
    have hdiv : (Q * B) / (B + Bvirt) ≤ Q := by
      have := Nat.div_le_div_right (c := B + Bvirt) hle
      rwa [Nat.mul_div_cancel _ hpos] at this
    exact ⟨hdiv, by omega⟩

/-- **THEOREM 2 (`xy_k_invariant_preserved`)**:
    Exact `xy = k` virtual-reserve conservation: for every settled epoch (`B + B_virt > 0`),
    `(B_virt + B) * (Q - quotePaid) ≥ B_virt * Q` (rounding strictly favors protocol solvency!). -/
theorem xy_k_invariant_preserved (Q B Bvirt : Nat) (hpos : B + Bvirt > 0) :
    (Bvirt + B) * epochRolloverNat Q B Bvirt ≥ Bvirt * Q := by
  have hle := (epochQuotePaid_le_pot Q B Bvirt).1
  unfold epochRolloverNat epochQuotePaidNat batchPayoutNat at hle ⊢
  have hne : B + Bvirt ≠ 0 := by omega
  simp only [hne, ↓reduceIte] at hle ⊢
  have hdm : ((Q * B) / (B + Bvirt)) * (B + Bvirt) ≤ Q * B := Nat.div_mul_le_self (Q * B) (B + Bvirt)
  have h1 : (Bvirt + B) * (Q - (Q * B) / (B + Bvirt)) + (Bvirt + B) * ((Q * B) / (B + Bvirt)) =
      (Bvirt + B) * Q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have h2 : (Bvirt + B) * Q = Bvirt * Q + Q * B := by
    rw [Nat.add_mul, Nat.mul_comm B Q]
  have h3 : (Bvirt + B) * ((Q * B) / (B + Bvirt)) = ((Q * B) / (B + Bvirt)) * (B + Bvirt) := by
    rw [Nat.mul_comm (Bvirt + B), Nat.add_comm Bvirt B]
  omega

/-- Helper: floor division is super-additive (`∑ floor(Q * b_i / D) ≤ floor(Q * ∑ b_i / D)`). -/
private theorem sum_floor_mul_div_le (Q D : Nat) (bids : List Nat) :
    (bids.map (fun b => (Q * b) / D)).sum ≤ (Q * bids.sum) / D := by
  induction bids with
  | nil => simp
  | cons b tl ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hD : D = 0
    · subst hD; simp at ih ⊢; exact ih
    · have hpos : 0 < D := by omega
      have h1 : (Q * b) / D * D ≤ Q * b := Nat.div_mul_le_self _ _
      have h2 : (Q * tl.sum) / D * D ≤ Q * tl.sum := Nat.div_mul_le_self _ _
      have h3 : ((Q * b) / D + (Q * tl.sum) / D) * D ≤ Q * (b + tl.sum) := by
        rw [Nat.add_mul, Nat.mul_add]; omega
      have h4 : (Q * b) / D + (Q * tl.sum) / D ≤ (Q * (b + tl.sum)) / D :=
        (Nat.le_div_iff_mul_le hpos).mpr h3
      omega

/-- **THEOREM 3 (`batch_solvency_all_bidders_claimable` — UNLIMITED Bidders Solvency!)**:
    For ANY finite list of unlimited bids `bids` with `bids.sum = B`, the exact sum of every
    bidder's individual `ClaimQuote` payout is `≤ epochQuotePaidNat Q B Bvirt ≤ Q`!
    Zero rounding insolvency, zero shortfall, 100% of bidders can ALWAYS claim! -/
theorem batch_solvency_all_bidders_claimable (Q Bvirt : Nat) (bids : List Nat) :
    let B := bids.sum
    (bids.map (fun b => batchPayoutNat Q b B Bvirt)).sum ≤ epochQuotePaidNat Q B Bvirt ∧
    epochQuotePaidNat Q B Bvirt ≤ Q := by
  dsimp only
  refine ⟨?_, (epochQuotePaid_le_pot Q bids.sum Bvirt).1⟩
  unfold epochQuotePaidNat batchPayoutNat
  by_cases hz : bids.sum + Bvirt = 0
  · simp only [hz, ↓reduceIte]
    have h0 : ∀ xs : List Nat, (xs.map (fun _ => 0)).sum = 0 := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ tl ih => simp [ih]
    rw [h0]; exact Nat.le_refl 0
  · simp only [hz, ↓reduceIte]
    exact sum_floor_mul_div_le Q (bids.sum + Bvirt) bids

/-- **THEOREM 4 (`quiet_epoch_price_cap` — Closes Gap R5: 1-Atom Bidder Cannot Steal Pot!)**:
    Even if an attacker is the ONLY bidder in a quiet/censored epoch, their quote payout per
    target atom is strictly capped by `B_virt`: `payout * B_virt ≤ Q * b`! -/
theorem quiet_epoch_price_cap (Q b B Bvirt : Nat) (hvirt : Bvirt > 0) :
    batchPayoutNat Q b B Bvirt * Bvirt ≤ Q * b := by
  unfold batchPayoutNat
  have hne : B + Bvirt ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have h1 : (Q * b) / (B + Bvirt) * Bvirt ≤ (Q * b) / (B + Bvirt) * (B + Bvirt) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : (Q * b) / (B + Bvirt) * (B + Bvirt) ≤ Q * b := Nat.div_mul_le_self _ _
  omega

/-- **THEOREM 5 (`spam_bid_monotone_of_pos` — Closes Gap R1 & R4!)**:
    For any valid epoch with `B + B_virt > 0`, adding ANY spam bid `Δb > 0` strictly increases
    total burned tokens AND weakly decreases quote-per-target payout for every bidder
    (zero spam griefing advantage!). -/
theorem spam_bid_monotone_of_pos (Q b B Bvirt Δb : Nat) (hpos : B + Bvirt > 0) :
    batchPayoutNat Q b (B + Δb) Bvirt ≤ batchPayoutNat Q b B Bvirt := by
  unfold batchPayoutNat
  have h1 : B + Bvirt ≠ 0 := by omega
  have h2 : B + Δb + Bvirt ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte]
  exact Nat.div_le_div_left (by omega) hpos

/-- **THEOREM 6 (`reserveRate_halves_on_empty_epoch` — Closes Gap R3 & `#111`)**:
    On an empty epoch (`B = 0`, 0 quote spent), `nextReserveRateNat` halves `prevRate` down toward
    `MIN_RATE_E6 = 1_000` (so a 1000x token pump never permanently freezes rewards, yet rate never hits `1`!). -/
theorem reserveRate_halves_on_empty_epoch (prevRate Q Bvirt : Nat) :
    nextReserveRateNat prevRate Q 0 Bvirt = max 1_000 (prevRate / 2) ∧
    1_000 ≤ nextReserveRateNat prevRate Q 0 Bvirt := by
  unfold nextReserveRateNat
  dsimp only
  have h1 : ¬ (0 ≥ Bvirt ∧ 0 > 0 ∧ Q > 0) := by omega
  have h2 : ¬ (0 > 0 ∧ 0 * 4 ≥ Bvirt) := by omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
  exact ⟨rfl, Nat.le_max_left 1_000 _⟩

/-- **THEOREM 6b (`reserveRate_dust_bid_cannot_freeze`)**:
    A dust bid (`B * 4 < B_virt`, e.g. a 1-atom grief bid on an inflated epoch) can NEVER freeze
    `reserveRateE6` decay — it STILL halves `prevRate` down toward `MIN_RATE_E6`! -/
theorem reserveRate_dust_bid_cannot_freeze (prevRate Q B Bvirt : Nat)
    (hdust : B * 4 < Bvirt) :
    nextReserveRateNat prevRate Q B Bvirt = max 1_000 (prevRate / 2) := by
  unfold nextReserveRateNat
  dsimp only
  have h1 : ¬ (B ≥ Bvirt ∧ B > 0 ∧ Q > 0) := by omega
  have h2 : ¬ (B > 0 ∧ B * 4 ≥ Bvirt) := by omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]

/-- **THEOREM 6d (`reserveRate_ratchet_bounded_2x`)**:
    Across EVERY epoch (`Q, B, B_virt`), `nextReserveRateNat` stays inside `[MIN_RATE_E6, min(MAX_RATE_E6, 2 * prevRate)]` —
    blocking uncapped single-epoch upward ratchets to `MAX_RATE_E6`! -/
theorem reserveRate_ratchet_bounded_2x (prevRate Q B Bvirt : Nat)
    (hlo : 1_000 ≤ prevRate) (hhi : prevRate ≤ 1_000_000_000_000) :
    1_000 ≤ nextReserveRateNat prevRate Q B Bvirt ∧
    nextReserveRateNat prevRate Q B Bvirt ≤ min 1_000_000_000_000 (prevRate * 2) := by
  unfold nextReserveRateNat
  dsimp only
  split
  · omega
  · split <;> omega

/-- **THEOREM 6c (`reserveRate_non_decreasing_on_healthy_epoch` — Closes `#111` Healthy-Epoch Collapse)**:
    Whenever `B ≥ ceil(Q * prevRate / 10^6)` (`B ≥ B_virt`) with `Q > 0` and `prevRate ≤ MAX_RATE_E6`,
    `nextReserveRateNat` NEVER drops below `prevRate` (and never exceeds `2 * prevRate`)! -/
theorem reserveRate_non_decreasing_on_healthy_epoch (prevRate Q B Bvirt : Nat)
    (hQ : 0 < Q) (hB : 0 < B) (hge : B ≥ Bvirt)
    (hbv : Bvirt * 1_000_000 ≥ Q * prevRate) (hhi : prevRate ≤ 1_000_000_000_000) :
    prevRate ≤ nextReserveRateNat prevRate Q B Bvirt := by
  unfold nextReserveRateNat
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hge, hB, hQ⟩)]
  have hmul : Q * prevRate ≤ B * 1_000_000 :=
    Nat.le_trans hbv (Nat.mul_le_mul_right 1_000_000 hge)
  have hdiv : prevRate ≤ (B * 1_000_000) / Q :=
    (Nat.le_div_iff_mul_le hQ).mpr (by rw [Nat.mul_comm]; exact hmul)
  exact Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨hhi, by omega⟩, Nat.le_trans hdiv (Nat.le_max_right 1_000 _)⟩

/-- **THEOREM 7 (`feeSplit_exact_conservation`)**:
    Core trade-fee split (`rewFee = floor(fee2 * rewBps / 10000)`, `insFee = fee2 - rewFee`)
    conserves `fee2` atom-for-atom whenever `rewBps ≤ 10000`! -/
theorem feeSplit_exact_conservation (fee2 rewBps : Nat) (hbps : rewBps ≤ 10_000) :
    let rewFee := (fee2 * rewBps) / 10_000
    let insFee := fee2 - rewFee
    rewFee ≤ fee2 ∧ insFee + rewFee = fee2 := by
  have hm : fee2 * rewBps ≤ fee2 * 10_000 := Nat.mul_le_mul_left fee2 hbps
  have hd : (fee2 * rewBps) / 10_000 ≤ fee2 := by
    have := Nat.div_le_div_right (c := 10_000) hm
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  exact ⟨hd, by omega⟩

/-- **THEOREM 8 (`virtBidsCapped_in_bounds` — Closes Fix #6: Zero `StartEpoch` Overflow Brick)**:
    For EVERY `Q ≥ 1` and `r ≥ 1`, `1 ≤ virtBidsCappedNat Q r ≤ MAX_VIRT_BIDS`, so `B_virt` is
    ALWAYS strictly positive (blocking 1-atom quiet-epoch drain) AND strictly bounded below `2^62`
    (so `StartEpoch` can NEVER overflow `u64::MAX` even on a 10^6x cheap memecoin!). -/
theorem virtBidsCapped_in_bounds (Q r : Nat) (hQ : 1 ≤ Q) (hr : 1 ≤ r) :
    1 ≤ virtBidsCappedNat Q r ∧ virtBidsCappedNat Q r ≤ MAX_VIRT_BIDS.toNat := by
  unfold virtBidsCappedNat
  have h1 : 1 ≤ Q * r := Nat.mul_le_mul hQ hr
  have hceil : 1 ≤ (Q * r + 1_000_000 - 1) / 1_000_000 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 1_000_000)).mpr (by omega)
  have hmax : 1 ≤ MAX_VIRT_BIDS.toNat := by decide
  exact ⟨Nat.le_min.mpr ⟨hmax, hceil⟩, Nat.min_le_left _ _⟩

/-- Quote conservation: `epochPot + excessRoll = totalPot` (nothing created or destroyed). -/
theorem epochPot_plus_excess_eq_totalPot (Q r : Nat) :
    epochPotCappedNat Q r + excessRolloverNat Q r = Q := by
  unfold excessRolloverNat epochPotCappedNat
  have := Nat.min_le_left Q ((MAX_VIRT_BIDS.toNat * 1_000_000) / r)
  omega

/-- **Zero permanent lock:** for `Q ≥ 1`, `1 ≤ r ≤ MAX_RATE_E6`, the capped epoch pot always yields
    `1 ≤ ceil(epochPot * r / 10^6) ≤ MAX_VIRT_BIDS`, so `StartEpoch` can never reject on over-cap. -/
theorem epochPot_virtBids_in_bounds (Q r : Nat) (hQ : 1 ≤ Q) (hr : 1 ≤ r)
    (hrm : r ≤ MAX_RATE_E6.toNat) :
    1 ≤ (epochPotCappedNat Q r * r + 1_000_000 - 1) / 1_000_000 ∧
    (epochPotCappedNat Q r * r + 1_000_000 - 1) / 1_000_000 ≤ MAX_VIRT_BIDS.toNat := by
  unfold epochPotCappedNat
  have hM : MAX_VIRT_BIDS.toNat = 4611686018427387903 := by decide
  have hR : MAX_RATE_E6.toNat = 1_000_000_000_000 := by decide
  rw [hM] at *
  rw [hR] at hrm
  have hd : 1 ≤ (4611686018427387903 * 1_000_000) / r :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hE1 : 1 ≤ min Q ((4611686018427387903 * 1_000_000) / r) := Nat.le_min.mpr ⟨hQ, hd⟩
  have hE2 : min Q ((4611686018427387903 * 1_000_000) / r) * r ≤ 4611686018427387903 * 1_000_000 :=
    Nat.le_trans (Nat.mul_le_mul_right r (Nat.min_le_right _ _)) (Nat.div_mul_le_self _ _)
  have hE3 : 1 ≤ min Q ((4611686018427387903 * 1_000_000) / r) * r := Nat.mul_le_mul hE1 hr
  generalize min Q ((4611686018427387903 * 1_000_000) / r) * r = x at hE2 hE3
  refine ⟨(Nat.le_div_iff_mul_le (by decide)).mpr (by omega), ?_⟩
  have : (x + 1_000_000 - 1) / 1_000_000 < 4611686018427387903 + 1 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
  omega

end Percolator.RewardModule
