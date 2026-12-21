import Percolator.Core.Audit.LiquidateDsl

/-!
# Witness: what the Op 12 (`Liquidate`) Audit promises do not constrain

`Percolator/Core/Audit/LiquidateDsl.lean` states Mode 0 and Mode 1 over the real
`Core.dispatch`. This file restates each conclusion as a predicate of the post-state account map
(`*_iff` below are `Iff.rfl`, so the restatement is the promise itself), then proves:

* `mode0_blind_to_victim_and_tokens`: the Mode 0 conclusion holds for ANY post-state of the victim
  portfolio, the liquidator token account and the DEX vault token account. Wiping the victim or
  moving every token out of the vault into `liqTok` keeps the promise true.
* `mode1_blind_to_tokens`: the Mode 1 conclusion holds for ANY post-state of `liqTok` and `vault`.
  The capped fee is stated on the `Dex.vaultBalance` book only, never on SPL token amounts.
* `mode0_blind_to_victim_health`, `mode1_blind_to_victim_health`: the conclusion reads the victim's
  pre-state only through its header `dex` field (Mode 0) or `dex` plus its legs (Mode 1). A victim
  whose header capital is large (healthy, above MM) and a bankrupt one give the same promise, so
  neither mode promises "only below MM", and neither mentions oracle freshness.
-/
namespace Percolator.Witness.Op12

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslEvent
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit

/-- Mode 0 conclusion, verbatim, with `(runCore ..).accts` abstracted to `A`. -/
def Mode0At (c : Chain) (ms : List TxAccMeta) (A : Pubkey → Option ChainAcct) : Prop :=
    ∃ dex mkt pfl liqTok mint vault tok rest d' m',
      ms = dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest ∧
      liqBaseLinked c dex mkt pfl liqTok mint vault tok ∧
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      A dex.key = some d' ∧
      let d1 := Dex.readBytes d'.data
      d1.vaultBalance ≤ d0.vaultBalance ∧
      (dexSolvent d0 → (dexLiabilityLedger dex.key).total A ≤ d1.vaultBalance.toNat) ∧
      A mkt.key = some m' ∧
      let m1 := Market.readBytes m'.data
      (m1.status = STATUS_ACTIVE ∨ m1.status = STATUS_WINDDOWN) ∧
      (m0.oiLong ≤ m0.rawBasisLong ∧ m0.oiShort ≤ m0.rawBasisShort →
        m1.oiLong ≤ m1.rawBasisLong ∧ m1.oiShort ≤ m1.rawBasisShort) ∧
      mktRulesFrozen m0 m1 ∧
      (∀ k a, k ≠ dex.key → k ≠ mkt.key → k ≠ pfl.key → k ≠ liqTok.key → k ≠ vault.key →
        c.accts k = some a →
        ∃ a', A k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)

theorem mode0_iff : LiquidateMode0BankruptcySafety ↔
    ∀ c pid ms sg ix,
      LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
      0 < ix.size → byteArrayRead ix 0 = IxOp.liquidate →
      (ix.size < 2 ∨ byteArrayRead ix 1 = 0) →
      coreOk c pid ms sg ix = true →
      Mode0At c ms (runCore c pid ms sg ix).accts := Iff.rfl

/-- Mode 1 conclusion, verbatim, with `(runCore ..).accts` abstracted to `A`. -/
def Mode1At (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (A : Pubkey → Option ChainAcct) : Prop :=
    ∃ dex mkt pfl liqTok mint vault tok liqPfl liqOwner tail d' m' p' lp',
      ms = dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: liqPfl :: liqOwner :: tail ∧
      liqBaseLinked c dex mkt pfl liqTok mint vault tok ∧
      liqPfl.key ≠ pfl.key ∧ metaIsWritable ms liqPfl.key = true ∧ liqOwner.key ∈ sg ∧
      (PortfolioHeader.readBytes (c.acctOrEmpty liqPfl.key).data).dex = dex.key ∧
      (PortfolioHeader.readBytes (c.acctOrEmpty liqPfl.key).data).owner = liqOwner.key ∧
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      A dex.key = some d' ∧
      let d1 := Dex.readBytes d'.data
      d1.vaultBalance ≤ d0.vaultBalance ∧
      (dexSolvent d0 → (dexLiabilityLedger dex.key).total A ≤ d1.vaultBalance.toNat) ∧
      A mkt.key = some m' ∧
      let m1 := Market.readBytes m'.data
      m1.oiLong = m0.oiLong ∧ m1.oiShort = m0.oiShort ∧
      m1.rawBasisLong = m0.rawBasisLong ∧ m1.rawBasisShort = m0.rawBasisShort ∧
      m1.adlLong = m0.adlLong ∧ m1.adlShort = m0.adlShort ∧ mktRulesFrozen m0 m1 ∧
      A pfl.key = some p' ∧
      A liqPfl.key = some lp' ∧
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
        l1.rawBasis = l0.rawBasis - closeQty ∧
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
        ∃ a', A k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)

theorem mode1_iff : LiquidateMode1TakeoverAndPartial ↔
    ∀ c pid ms sg ix,
      LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
      2 ≤ ix.size → byteArrayRead ix 0 = IxOp.liquidate → byteArrayRead ix 1 = 1 →
      coreOk c pid ms sg ix = true →
      Mode1At c ms sg ix (runCore c pid ms sg ix).accts := Iff.rfl

/-- The DEX liability ledger reads only the DEX account. -/
theorem ledger_total_congr (dexKey : Pubkey) (A B : Pubkey → Option ChainAcct)
    (h : B dexKey = A dexKey) :
    (dexLiabilityLedger dexKey).total B = (dexLiabilityLedger dexKey).total A := by
  simp only [LeanSVM.Verify.DslLedger.KeyedLedger.total, dexLiabilityLedger,
    LeanSVM.Verify.DslLedger.sumKeys, h]

/-! ### Custody / victim post-state -/

theorem mode0_blind_to_victim_and_tokens (c : Chain)
    (dex mkt pfl liqTok mint vault tok : TxAccMeta) (rest : List TxAccMeta)
    (A B : Pubkey → Option ChainAcct)
    (hd1 : dex.key ≠ pfl.key) (hd2 : dex.key ≠ liqTok.key) (hd3 : dex.key ≠ vault.key)
    (hm1 : mkt.key ≠ pfl.key) (hm2 : mkt.key ≠ liqTok.key) (hm3 : mkt.key ≠ vault.key)
    (hAB : ∀ k, k ≠ pfl.key → k ≠ liqTok.key → k ≠ vault.key → B k = A k)
    (h : Mode0At c (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) A) :
    Mode0At c (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) B := by
  obtain ⟨dex', mkt', pfl', liqTok', mint', vault', tok', rest', d', m', hms, hlink, hd, hvb,
    hsolv, hm, hst, hoi, hfr, hframe⟩ := h
  simp only [List.cons.injEq] at hms
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hms
  have hdB : B dex.key = A dex.key := hAB _ hd1 hd2 hd3
  have hmB : B mkt.key = A mkt.key := hAB _ hm1 hm2 hm3
  refine ⟨dex, mkt, pfl, liqTok, mint, vault, tok, rest, d', m', rfl, hlink, ?_, hvb, ?_, ?_,
    hst, hoi, hfr, ?_⟩
  · rw [hdB]; exact hd
  · intro hs; rw [ledger_total_congr _ A B hdB]; exact hsolv hs
  · rw [hmB]; exact hm
  · intro k a k1 k2 k3 k4 k5 hk
    rw [hAB k k3 k4 k5]; exact hframe k a k1 k2 k3 k4 k5 hk

theorem mode1_blind_to_tokens (c : Chain) (sg : List Pubkey) (ix : ByteArray)
    (dex mkt pfl liqTok mint vault tok liqPfl liqOwner : TxAccMeta) (tail : List TxAccMeta)
    (A B : Pubkey → Option ChainAcct)
    (hd2 : dex.key ≠ liqTok.key) (hd3 : dex.key ≠ vault.key)
    (hm2 : mkt.key ≠ liqTok.key) (hm3 : mkt.key ≠ vault.key)
    (hp2 : pfl.key ≠ liqTok.key) (hp3 : pfl.key ≠ vault.key)
    (hl2 : liqPfl.key ≠ liqTok.key) (hl3 : liqPfl.key ≠ vault.key)
    (hAB : ∀ k, k ≠ liqTok.key → k ≠ vault.key → B k = A k)
    (h : Mode1At c (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: liqPfl :: liqOwner :: tail)
      sg ix A) :
    Mode1At c (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: liqPfl :: liqOwner :: tail)
      sg ix B := by
  obtain ⟨dex', mkt', pfl', liqTok', mint', vault', tok', liqPfl', liqOwner', tail', d', m', p', lp',
    hms, hlink, hne, hw, hsg, hld, hlo, hd, hvb, hsolv, hm, e1, e2, e3, e4, e5, e6, hfr, hp, hlp,
    him, hex, hframe⟩ := h
  simp only [List.cons.injEq] at hms
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hms
  have hdB : B dex.key = A dex.key := hAB _ hd2 hd3
  refine ⟨dex, mkt, pfl, liqTok, mint, vault, tok, liqPfl, liqOwner, tail, d', m', p', lp', rfl,
    hlink, hne, hw, hsg, hld, hlo, ?_, hvb, ?_, ?_, e1, e2, e3, e4, e5, e6, hfr, ?_, ?_, him, hex, ?_⟩
  · rw [hdB]; exact hd
  · intro hs; rw [ledger_total_congr _ A B hdB]; exact hsolv hs
  · rw [hAB _ hm2 hm3]; exact hm
  · rw [hAB _ hp2 hp3]; exact hp
  · rw [hAB _ hl2 hl3]; exact hlp
  · intro k a k1 k2 k3 k4 k5 k6 hk
    rw [hAB k k4 k5]; exact hframe k a k1 k2 k3 k4 k5 k6 hk

/-! ### Victim health: the conclusion reads the victim's pre-state only through `dex` (+ legs) -/

theorem acctOrEmpty_congr {c c₂ : Chain} {k : Pubkey} (h : c₂.accts k = c.accts k) :
    c₂.acctOrEmpty k = c.acctOrEmpty k := by
  unfold Chain.acctOrEmpty; rw [h]

theorem mode0_blind_to_victim_health (c c₂ : Chain)
    (dex mkt pfl liqTok mint vault tok : TxAccMeta) (rest : List TxAccMeta)
    (A : Pubkey → Option ChainAcct)
    (hd1 : dex.key ≠ pfl.key) (hm1 : mkt.key ≠ pfl.key)
    (hcc : ∀ k, k ≠ pfl.key → c₂.accts k = c.accts k)
    (hdexf : (PortfolioHeader.readBytes (c₂.acctOrEmpty pfl.key).data).dex =
      (PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data).dex)
    (h : Mode0At c (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) A) :
    Mode0At c₂ (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) A := by
  obtain ⟨dex', mkt', pfl', liqTok', mint', vault', tok', rest', d', m', hms, hlink, hd, hvb,
    hsolv, hm, hst, hoi, hfr, hframe⟩ := h
  simp only [List.cons.injEq] at hms
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hms
  have eD : c₂.acctOrEmpty dex.key = c.acctOrEmpty dex.key := acctOrEmpty_congr (hcc _ hd1)
  have eM : c₂.acctOrEmpty mkt.key = c.acctOrEmpty mkt.key := acctOrEmpty_congr (hcc _ hm1)
  refine ⟨dex, mkt, pfl, liqTok, mint, vault, tok, rest, d', m', rfl, ?_, hd, ?_, ?_, hm,
    hst, ?_, ?_, ?_⟩
  · simp only [liqBaseLinked] at hlink ⊢
    rw [eD, eM, hdexf]; exact hlink
  · rw [eD]; exact hvb
  · rw [eD]; exact hsolv
  · rw [eM]; exact hoi
  · rw [eM]; exact hfr
  · intro k a k1 k2 k3 k4 k5 hk
    rw [hcc k k3] at hk; exact hframe k a k1 k2 k3 k4 k5 hk

theorem mode1_blind_to_victim_health (c c₂ : Chain) (sg : List Pubkey) (ix : ByteArray)
    (dex mkt pfl liqTok mint vault tok liqPfl liqOwner : TxAccMeta) (tail : List TxAccMeta)
    (A : Pubkey → Option ChainAcct)
    (hd1 : dex.key ≠ pfl.key) (hm1 : mkt.key ≠ pfl.key) (hl1 : liqPfl.key ≠ pfl.key)
    (hcc : ∀ k, k ≠ pfl.key → c₂.accts k = c.accts k)
    (hdexf : (PortfolioHeader.readBytes (c₂.acctOrEmpty pfl.key).data).dex =
      (PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data).dex)
    (hlegs : ∀ j, legAt (c₂.acctOrEmpty pfl.key).data j = legAt (c.acctOrEmpty pfl.key).data j)
    (h : Mode1At c (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: liqPfl :: liqOwner :: tail)
      sg ix A) :
    Mode1At c₂ (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: liqPfl :: liqOwner :: tail)
      sg ix A := by
  obtain ⟨dex', mkt', pfl', liqTok', mint', vault', tok', liqPfl', liqOwner', tail', d', m', p', lp',
    hms, hlink, hne, hw, hsg, hld, hlo, hd, hvb, hsolv, hm, e1, e2, e3, e4, e5, e6, hfr, hp, hlp,
    him, hex, hframe⟩ := h
  simp only [List.cons.injEq] at hms
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hms
  have eD : c₂.acctOrEmpty dex.key = c.acctOrEmpty dex.key := acctOrEmpty_congr (hcc _ hd1)
  have eM : c₂.acctOrEmpty mkt.key = c.acctOrEmpty mkt.key := acctOrEmpty_congr (hcc _ hm1)
  have eL : c₂.acctOrEmpty liqPfl.key = c.acctOrEmpty liqPfl.key := acctOrEmpty_congr (hcc _ hl1)
  refine ⟨dex, mkt, pfl, liqTok, mint, vault, tok, liqPfl, liqOwner, tail, d', m', p', lp', rfl,
    ?_, hne, hw, hsg, ?_, ?_, hd, ?_, ?_, hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp, hlp, him, ?_, ?_⟩
  · simp only [liqBaseLinked] at hlink ⊢
    rw [eD, eM, hdexf]; exact hlink
  · rw [eL]; exact hld
  · rw [eL]; exact hlo
  · rw [eD]; exact hvb
  · rw [eD]; exact hsolv
  · rw [eM]; exact e1
  · rw [eM]; exact e2
  · rw [eM]; exact e3
  · rw [eM]; exact e4
  · rw [eM]; exact e5
  · rw [eM]; exact e6
  · rw [eM]; exact hfr
  · rw [eD, eM, eL]; simp only [hlegs]; exact hex
  · intro k a k1 k2 k3 k4 k5 k6 hk
    rw [hcc k k3] at hk; exact hframe k a k1 k2 k3 k4 k5 k6 hk

#print axioms mode0_blind_to_victim_and_tokens
#print axioms mode1_blind_to_tokens
#print axioms mode0_blind_to_victim_health
#print axioms mode1_blind_to_victim_health

end Percolator.Witness.Op12
