import Percolator.Core.Audit.LiquidateDsl

/-!
# Witness: gaps left in the Op 12 (`Liquidate`) Audit promises after the #259 fix (HEAD 73a8384b)

`Percolator/Core/Audit/LiquidateDsl.lean`.

1. `winner_gate_admits_healthy`: the Mode 1 health gate `liqSettledEquityMinNat m0 p0 l0 < MM`
   ignores an unsettled K gain, and on a full close the post clause drops `posPnl`. Alice (long 1,
   capital 1,600, MM 2,000 at mark 40,000, unbacked K gain 10,000) passes the gate and the
   full-close post clause, while the handler's own equity `freeCap + legLock + posPnl`
   (`Impl/LiquidateDsl.lean:150-152`, gain kept in `posPnl` when `realizedPool < totalPosPnl`,
   `Kernels.lean:805-807, 663-688`) is 11,600 ≥ MM, so the code returns 116.
   `LiquidateRejectsHealthyOrStale`'s healthy arm does not cover her either.
2. `mode1_victim_post_congr`: on a full close, the Mode 1 conclusion still holds when the
   victim's post-state portfolio is replaced by any account whose legs are equal and whose header
   `capital` is lower; the header `owner` / `dex` / `magic` are never read.
   `victim_owner_and_capital_free` instantiates it: the victim keeps capital 950 (what the code
   leaves) or ends with capital 0 and `owner = liquidator`; both images have the same legs.
3. `fee_clause_no_victim_link`: the fee clause `fee = min(maxFee, postAvail + fee)` holds for
   every `fee ≤ maxFee` once `postAvail = 0`, so a victim with no collateral can be charged
   `maxFee` out of the vault, where the code pays `min(maxFee, availCap) = 0`
   (`Impl/LiquidateDsl.lean:157`).
4. `taker_leg_entryK_free`: the taker leg is constrained only through `active`, `side`,
   `rawBasis`; any `entryK` satisfies the same clauses.
-/
namespace Percolator.Witness.Op12Fix

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open LeanSVM.Svm.WitnessKit

/-! ### 1. Healthy winner passes the Mode 1 gate -/

/-- Market: long side, mark 40,000 (6 dp), MM 5%, liq fee 1%, OI = raw basis (no ADL),
    `kLong` moved by 10,000 · K_SCALE per unit since Alice's entry. -/
def mA : Market :=
  { (default : Market) with
    markPrice := 40_000_000_000, mmBps := 500, liqFeeBps := 100, minMm := 1_000_000,
    oiLong := 1_000_000, rawBasisLong := 1_000_000,
    kLong := K_ZERO + 100_000_000_000_000 }

/-- Alice's portfolio header: capital 1,600. -/
def pA : PortfolioHeader := { (default : PortfolioHeader) with capital := 1_600_000_000 }

/-- Alice's leg: long 1 unit (`rawBasis = POS_SCALE`), entered at `K_ZERO`, nothing locked or pending. -/
def lA : Leg :=
  Leg.mk 1 SIDE_LONG 0 0 0 (default : Pubkey) 1_000_000 K_ZERO 0 0 0 0 0

/-- The handler's settled gain for a winning leg (`Kernels.lean:805-807`, unsaturated here). -/
def implGainNat (m : Market) (l : Leg) : Nat :=
  let kSide := if l.side = SIDE_LONG then m.kLong else m.kShort
  l.rawBasis.toNat * (kSide - l.entryK).toNat / (POS_SCALE.toNat * K_SCALE.toNat)

/-- The handler's health equity when the gain stays in `posPnl` (`Impl/LiquidateDsl.lean:150-152`). -/
def implEqUnbackedNat (m : Market) (p : PortfolioHeader) (l : Leg) : Nat :=
  p.capital.toNat + l.lockedMm.toNat + l.posPnl.toNat + implGainNat m l

theorem winner_gate_admits_healthy :
    -- Mode 1 pre-state gate (`Audit/LiquidateDsl.lean:197`) holds
    liqSettledEquityMinNat mA pA lA < liqLegMmNat mA lA.side lA.rawBasis ∧
    -- full-close post clause (`:198-199`, `l1.rawBasis = 0`) and fee clause (`:207`) hold with the
    -- capped fee 400 taken from capital: postAvail = 1,200
    (1_200_000_000 + liqMaxFeeNat mA lA.side lA.rawBasis < liqLegMmNat mA lA.side lA.rawBasis) ∧
    liqMaxFeeNat mA lA.side lA.rawBasis =
      Nat.min (liqMaxFeeNat mA lA.side lA.rawBasis) (1_200_000_000 + liqMaxFeeNat mA lA.side lA.rawBasis) ∧
    -- but the handler's own equity at this mark is far above MM (code returns 116)
    liqLegMmNat mA lA.side lA.rawBasis ≤ implEqUnbackedNat mA pA lA ∧
    implEqUnbackedNat mA pA lA = 11_600_000_000 ∧
    liqLegMmNat mA lA.side lA.rawBasis = 2_000_000_000 ∧
    -- and `LiquidateRejectsHealthyOrStale`'s healthy arm (`:250-256`) does not apply to her
    ¬ (lA.entryK ≤ (if lA.side = SIDE_LONG then mA.kLong else mA.kShort) ∧
        liqLegMmNat mA lA.side lA.rawBasis ≤ pA.capital.toNat + lA.lockedMm.toNat + lA.posPnl.toNat) := by
  decide +kernel

/-! ### 2. Victim post-state: header owner free, capital only upper-bounded on a full close -/

/-- Mode 1 conclusion (`Audit/LiquidateDsl.lean:162-219`), verbatim, with `runCore ..` abstracted
    to a post-chain `c'`. -/
def Mode1At (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (c' : Chain) : Prop :=
    ∃ dex mkt pfl liqTok mint vault tok liqPfl liqOwner tail d' m' p' lp',
      ms = dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: liqPfl :: liqOwner :: tail ∧
      liqBaseLinked c dex mkt pfl liqTok mint vault tok ∧
      liqPfl.key ≠ pfl.key ∧ metaIsWritable ms liqPfl.key = true ∧ liqOwner.key ∈ sg ∧
      (PortfolioHeader.readBytes (c.acctOrEmpty liqPfl.key).data).dex = dex.key ∧
      (PortfolioHeader.readBytes (c.acctOrEmpty liqPfl.key).data).owner = liqOwner.key ∧
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let p0 := PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data
      c.slot.toNat - m0.lastOracleSlot.toNat ≤ m0.maxStaleness.toNat ∧
      c'.accts dex.key = some d' ∧
      let d1 := Dex.readBytes d'.data
      d1.vaultBalance ≤ d0.vaultBalance ∧
      liqSplFlow c c' vault.key liqTok.key (d0.vaultBalance - d1.vaultBalance) ∧
      (dexSolvent d0 → (dexLiabilityLedger dex.key).total c'.accts ≤ d1.vaultBalance.toNat) ∧
      c'.accts mkt.key = some m' ∧
      let m1 := Market.readBytes m'.data
      m1.oiLong = m0.oiLong ∧ m1.oiShort = m0.oiShort ∧
      m1.rawBasisLong = m0.rawBasisLong ∧ m1.rawBasisShort = m0.rawBasisShort ∧
      m1.adlLong = m0.adlLong ∧ m1.adlShort = m0.adlShort ∧ mktRulesFrozen m0 m1 ∧
      c'.accts pfl.key = some p' ∧
      c'.accts liqPfl.key = some lp' ∧
      liqLegsFreshAt c.slot p'.data ∧
      let p1 := PortfolioHeader.readBytes p'.data
      let lp1 := PortfolioHeader.readBytes lp'.data
      lp1.totalIm.toNat ≤ lp1.capital.toNat + lp1.totalLockedMm.toNat ∧
      (∃ j < MAX_LEGS.toNat, ∃ tSlot < MAX_LEGS.toNat, ∃ closeQty,
        let l0 := legAt (c.acctOrEmpty pfl.key).data j
        let l1 := legAt p'.data j
        let tl0 := legAt (c.acctOrEmpty liqPfl.key).data tSlot
        let tl1 := legAt lp'.data tSlot
        let fee := d0.vaultBalance - d1.vaultBalance
        let postAvail := p1.capital.toNat + l1.lockedMm.toNat
        l0.active ≠ 0 ∧ l0.marketId = m0.marketId ∧
        0 < closeQty ∧ closeQty ≤ l0.rawBasis ∧
        liqSettledEquityMinNat m0 p0 l0 < liqLegMmNat m0 l0.side l0.rawBasis ∧
        postAvail + fee.toNat + (if 0 < l1.rawBasis then l1.posPnl.toNat else 0) <
          liqLegMmNat m0 l0.side l0.rawBasis ∧
        l1.rawBasis = l0.rawBasis - closeQty ∧
        (∀ k < MAX_LEGS.toNat, k ≠ j →
          legAt p'.data k = legAt (c.acctOrEmpty pfl.key).data k) ∧
        (∀ k < MAX_LEGS.toNat, k ≠ tSlot →
          legAt lp'.data k = legAt (c.acctOrEmpty liqPfl.key).data k) ∧
        tl1.active ≠ 0 ∧ tl1.side = l0.side ∧
        tl1.rawBasis.toNat = (if tl0.active = 0 then 0 else tl0.rawBasis.toNat) + closeQty.toNat ∧
        fee.toNat = Nat.min (liqMaxFeeNat m0 l0.side closeQty) (postAvail + fee.toNat) ∧
        (10 ≤ ix.size → 0 < byteArrayReadU64 ix 2 → 0 < l1.rawBasis →
          closeQty = byteArrayReadU64 ix 2) ∧
        (0 < l1.rawBasis →
          0 < liqLegCloseCapNat m0 l0.side l1.rawBasis ∧
          0 < liqEffQtyCeilNat m0 l0.side l1.rawBasis ∧
          0 < postAvail ∧
          l1.cachedMm.toNat ≤ postAvail + l1.posPnl.toNat ∧
          m0.minMm ≤ l1.cachedMm)) ∧
      (∀ k a, k ≠ dex.key → k ≠ mkt.key → k ≠ pfl.key →
        k ≠ liqTok.key → k ≠ vault.key → k ≠ liqPfl.key →
        c.accts k = some a →
        ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)

theorem mode1_iff : LiquidateMode1TakeoverAndPartial ↔
    ∀ c pid ms sg ix,
      LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
      2 ≤ ix.size → byteArrayRead ix 0 = IxOp.liquidate → byteArrayRead ix 1 = 1 →
      coreOk c pid ms sg ix = true →
      Mode1At c ms sg ix (runCore c pid ms sg ix) := Iff.rfl

/-- The DEX liability ledger reads only the DEX account. -/
theorem ledger_total_congr (dexKey : Pubkey) (A B : Pubkey → Option ChainAcct)
    (h : B dexKey = A dexKey) :
    (dexLiabilityLedger dexKey).total B = (dexLiabilityLedger dexKey).total A := by
  simp only [LeanSVM.Verify.DslLedger.KeyedLedger.total, dexLiabilityLedger,
    LeanSVM.Verify.DslLedger.sumKeys, h]

theorem acctOrEmpty_congr {c c₂ : Chain} {k : Pubkey} (h : c₂.accts k = c.accts k) :
    c₂.acctOrEmpty k = c.acctOrEmpty k := by
  unfold Chain.acctOrEmpty; rw [h]

theorem liqSplFlow_congr (c c₁ c₂ : Chain) (vault liqTok : Pubkey) (fee : UInt64)
    (hv : c₂.accts vault = c₁.accts vault) (hl : c₂.accts liqTok = c₁.accts liqTok)
    (h : liqSplFlow c c₁ vault liqTok fee) : liqSplFlow c c₂ vault liqTok fee := by
  simp only [liqSplFlow] at h ⊢
  rw [hv, hl, acctOrEmpty_congr hv, acctOrEmpty_congr hl]
  exact h

/-- Full close: if the victim ends with every leg at `rawBasis = 0`, the Mode 1 conclusion holds
    for ANY post-state of the victim account with the same legs and no more header capital.
    Header `owner` / `dex` / `magic` / `totalLockedMm` are unconstrained. -/
theorem mode1_victim_post_congr (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (c₁ c₂ : Chain) (pflKey : Pubkey) (p' q' : ChainAcct)
    (hp : c₁.accts pflKey = some p') (hq : c₂.accts pflKey = some q')
    (hrest : ∀ k, k ≠ pflKey → c₂.accts k = c₁.accts k)
    (hlegs : ∀ k < MAX_LEGS.toNat, legAt q'.data k = legAt p'.data k)
    (hflat : ∀ k < MAX_LEGS.toNat, (legAt p'.data k).rawBasis = 0)
    (hcap : (PortfolioHeader.readBytes q'.data).capital.toNat ≤
      (PortfolioHeader.readBytes p'.data).capital.toNat)
    (hms3 : ∀ dex mkt pfl liqTok mint vault tok liqPfl liqOwner tail,
      ms = dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: liqPfl :: liqOwner :: tail →
      pfl.key = pflKey ∧ dex.key ≠ pflKey ∧ mkt.key ≠ pflKey ∧ liqTok.key ≠ pflKey ∧
      vault.key ≠ pflKey ∧ liqPfl.key ≠ pflKey)
    (h : Mode1At c ms sg ix c₁) : Mode1At c ms sg ix c₂ := by
  obtain ⟨dex, mkt, pfl, liqTok, mint, vault, tok, liqPfl, liqOwner, tail, d', m', p₀, lp',
    hms, hlink, hne, hw, hsg, hld, hlo, hstale, hd, hvb, hspl, hsolv, hm, e1, e2, e3, e4, e5, e6,
    hfr, hp₀, hlp, hfresh, him, hex, hframe⟩ := h
  obtain ⟨rfl, hdx, hmx, hlt, hvt, hlpx⟩ := hms3 _ _ _ _ _ _ _ _ _ _ hms
  have hpp : p₀ = p' := by rw [hp] at hp₀; exact (Option.some.inj hp₀).symm
  rw [← hpp] at hlegs hflat hcap
  have hdB : c₂.accts dex.key = c₁.accts dex.key := hrest _ hdx
  refine ⟨dex, mkt, pfl, liqTok, mint, vault, tok, liqPfl, liqOwner, tail, d', m', q', lp',
    hms, hlink, hne, hw, hsg, hld, hlo, hstale, ?_, hvb, ?_, ?_, ?_, e1, e2, e3, e4, e5, e6,
    hfr, hq, ?_, ?_, him, ?_, ?_⟩
  · rw [hdB]; exact hd
  · exact liqSplFlow_congr c c₁ c₂ vault.key liqTok.key _ (hrest _ hvt) (hrest _ hlt) hspl
  · intro hs; rw [ledger_total_congr _ c₁.accts c₂.accts hdB]; exact hsolv hs
  · rw [hrest _ hmx]; exact hm
  · rw [hrest _ hlpx]; exact hlp
  · intro k hk; simp only [liqLegsFreshAt] at hfresh ⊢; rw [hlegs k hk]; exact hfresh k hk
  · obtain ⟨j, hj, tSlot, htS, closeQty, ha, hmid, hcq, hcq2, hgate, hpost, hl1, hoth, hlo2,
      ht1, ht2, ht3, hfee, hix, hpart⟩ := hex
    have hr0 : (legAt p₀.data j).rawBasis = 0 := hflat j hj
    have hlj := hlegs j hj
    refine ⟨j, hj, tSlot, htS, closeQty, ha, hmid, hcq, hcq2, hgate, ?_, ?_, ?_, hlo2,
      ht1, ht2, ht3, ?_, ?_, ?_⟩
    · rw [hlj]; simp only [hr0] at hpost ⊢; omega
    · rw [hlj]; exact hl1
    · intro k hk hkj; rw [hlegs k hk]; exact hoth k hk hkj
    · rw [hlj]
      -- fee ≤ maxFee follows from the original clause; the new min is still `fee`
      have hfm := hfee
      generalize ((Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance -
        (Dex.readBytes d'.data).vaultBalance).toNat = f at hfm ⊢
      generalize liqMaxFeeNat _ _ closeQty = mf at hfm ⊢
      unfold Nat.min at hfm ⊢
      omega
    · intro _ _ h3; rw [hlj, hr0] at h3; exact absurd h3 (by decide)
    · intro h3; rw [hlj, hr0] at h3; exact absurd h3 (by decide)
  · intro k a k1 k2 k3 k4 k5 k6 hk
    rw [hrest k (by rintro rfl; exact k3 rfl)]; exact hframe k a k1 k2 k3 k4 k5 k6 hk

/-! ### 3. Fee clause has no link to the victim's collateral -/

theorem fee_clause_no_victim_link (maxFee fee : Nat) (h : fee ≤ maxFee) :
    fee = Nat.min maxFee (0 + fee) := by
  unfold Nat.min; omega

/-- Victim with no collateral (`capital = lockedMm = 0`, unbacked `posPnl = 100`): the code's fee is
    `min(maxFee, availCap) = 0`, yet `fee = maxFee` satisfies the promise's fee and post clauses. -/
theorem zero_collateral_victim_charged :
    let maxFee := liqMaxFeeNat mA SIDE_LONG 1_000_000
    let availCap := 0
    Nat.min maxFee availCap = 0 ∧ 0 < maxFee ∧
    maxFee = Nat.min maxFee (0 + maxFee) ∧
    0 + maxFee < liqLegMmNat mA SIDE_LONG 1_000_000 := by
  decide +kernel

/-! ### 4. Taker leg `entryK` unconstrained -/

/-- The three clauses that mention the taker leg (`:205-206`). -/
def TakerLegClauses (tl0 tl1 l0 : Leg) (closeQty : UInt64) : Prop :=
  tl1.active ≠ 0 ∧ tl1.side = l0.side ∧
  tl1.rawBasis.toNat = (if tl0.active = 0 then 0 else tl0.rawBasis.toNat) + closeQty.toNat

theorem taker_leg_entryK_free (tl0 tl1 l0 : Leg) (closeQty e : UInt64) :
    TakerLegClauses tl0 tl1 l0 closeQty ↔ TakerLegClauses tl0 { tl1 with entryK := e } l0 closeQty :=
  Iff.rfl

#print axioms winner_gate_admits_healthy
#print axioms mode1_victim_post_congr
#print axioms zero_collateral_victim_charged
#print axioms taker_leg_entryK_free

end Percolator.Witness.Op12Fix

namespace Percolator.Witness.Op12Fix

open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit

/-! ### 5. Market post-state: K, mark, oracle slot and PnL pools are never constrained -/

/-- Every clause of the Mode 1 conclusion that reads the post-state market `m1` (`:178-181`). -/
def Mode1MktClauses (m0 m1 : Market) : Prop :=
  m1.oiLong = m0.oiLong ∧ m1.oiShort = m0.oiShort ∧
  m1.rawBasisLong = m0.rawBasisLong ∧ m1.rawBasisShort = m0.rawBasisShort ∧
  m1.adlLong = m0.adlLong ∧ m1.adlShort = m0.adlShort ∧ mktRulesFrozen m0 m1

/-- Every clause of the Mode 0 conclusion that reads `m1` and not the victim leg (`:121-127`, `:142-145`). -/
def Mode0MktClauses (m0 m1 : Market) (sfNat : Nat) : Prop :=
  (m1.status = STATUS_ACTIVE ∨ m1.status = STATUS_WINDDOWN) ∧
  (m1.status = STATUS_ACTIVE → 0 < m1.oiLong ∧ 0 < m1.oiShort →
    ADL_MIN ≤ m1.adlLong ∧ ADL_MIN ≤ m1.adlShort) ∧
  (m0.oiLong ≤ m0.rawBasisLong ∧ m0.oiShort ≤ m0.rawBasisShort →
    m1.oiLong ≤ m1.rawBasisLong ∧ m1.oiShort ≤ m1.rawBasisShort) ∧
  mktRulesFrozen m0 m1 ∧
  m1.buffer.toNat = m0.buffer.toNat - Nat.min sfNat m0.buffer.toNat ∧
  m0.insurance ≤ m1.insurance ∧ (m0.insFronted = 0 → m1.insurance = m0.insurance)

/-- Op 12 Mode 1 may move both K indices, the mark, the oracle slot and the PnL pools. -/
theorem mode1_market_K_mark_free (m0 m1 : Market) (kL kS mark slot tot pool bad : UInt64) :
    Mode1MktClauses m0 m1 ↔
    Mode1MktClauses m0 { m1 with
      kLong := kL, kShort := kS, markPrice := mark,
      lastOracleSlot := slot, totalPosPnl := tot, realizedPool := pool, cumBadDebtPaid := bad } :=
  Iff.rfl

/-- Op 12 Mode 0 may additionally leave `rawBasisLong` / `oiLong` where they were (the closed
    victim leg's basis is never removed from the side totals) and move K / mark. -/
theorem mode0_market_K_mark_free (m0 m1 : Market) (sfNat : Nat) (kL kS mark slot : UInt64) :
    Mode0MktClauses m0 m1 sfNat ↔
    Mode0MktClauses m0 { m1 with
      kLong := kL, kShort := kS, markPrice := mark, lastOracleSlot := slot } sfNat :=
  Iff.rfl

/-- Concrete: a Mode 1 market post-state that doubles `kLong` satisfies every market clause. -/
theorem mode1_kLong_doubled (m0 : Market) :
    Mode1MktClauses m0 { m0 with kLong := m0.kLong + m0.kLong } := by
  simp [Mode1MktClauses, mktRulesFrozen]

#print axioms mode1_market_K_mark_free
#print axioms mode0_market_K_mark_free
#print axioms mode1_kLong_doubled

end Percolator.Witness.Op12Fix
