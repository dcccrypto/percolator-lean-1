import Percolator.Incentives.Audit.Incentives

/-!
# Witness: the Incentives Op 2 (`SubmitReceipt`) promise does not bind checkpoint / pool / target identity

`Percolator/Incentives/Audit/Incentives.lean` states `Op2SubmitReceipt` over the real
`IncentivesModule.dispatch`. The first conjunct is restated below as `Op2At c c' ..` over a free
post-chain `c'` (`op2_iff` is `Iff.rfl`, so the restatement is the promise). Then:

* `op2_blind_post_chk_binding`: the conclusion holds unchanged if the checkpoint's recorded `cfg` and
  `receiptKey` are anything. Nothing says the checkpoint belongs to this receipt or this config.
* `op0_blind_mint_authority` + `mint_authority_key_is_not_read`: Op 0 reads the reward mint only as "has some
  mint authority" (`splMintAuthOpt = 1`); two mint images with different authority keys give the same
  conclusion, so "authority = PDA [incm, cfg]" is not promised.
* `op2_blind_pre_pool_target_binding`: the conclusion holds unchanged if the pre-state pool's
  `cfg` / `target` and the target's `cfg` / `targetKey` are anything. Nothing says the pool belongs to
  this target or this config, or that the target belongs to this config.
-/
namespace Percolator.Witness.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule Percolator.Incentives.Audit

/-- Op 2 positive conclusion, verbatim, with `runInc c pid ms sg ix` abstracted to `c'`. -/
def Op2At (c c' : Chain) (cfg target pool chk receipt owner : TxAccMeta) (sg : List Pubkey)
    (_ix : ByteArray) : Prop :=
    let c0 := cfgOf c cfg.key
    let t0 := tgtOf c target.key
    let p0 := poolOf c pool.key
    let k0 := chkOf c chk.key
    let rA := c.acctOrEmpty receipt.key
    let p' := poolOf c' pool.key
    let k' := chkOf c' chk.key
    let isVault := t0.targetKind == 0
    let shares := byteArrayReadU64 rA.data (if isVault then 72 else 8)
    let pendingShares := byteArrayReadU64 rA.data 88
    let startSlot := byteArrayReadU64 rA.data 104
    let reqSlot := byteArrayReadU64 rA.data 112
    let isNew := k0.magic == 0
    let rolls := isNew || k0.lastEpoch < p0.epoch
    let prevCounted := if isNew then 0 else k0.lastCountedSlot
    let epochStart := c0.genesisSlot + p0.epoch * c0.epochLenSlots
    let epochEnd := epochStart + c0.epochLenSlots
    let dt := uncountedSlots startSlot epochStart prevCounted c.slot epochEnd reqSlot
    let delta := (activeShares shares pendingShares).toNat * dt.toNat / c0.epochLenSlots.toNat
    owner.key ∈ sg ∧ rA.owner = t0.receiptProgram ∧ t0.targetKind ≤ 2 ∧
    rA.data.size = (if t0.targetKind = 0 then 152 else 136) ∧
    owner.key = byteArrayReadPubkey rA.data (if t0.targetKind = 0 then 40 else 48) ∧
    c.slot.toNat < incClaimOpenSlot c0.genesisSlot.toNat c0.epochLenSlots.toNat p0.epoch.toNat ∧
    0 < p0.epochMintCap.toNat ∧ k'.magic = INC_CHK_MAGIC ∧ k'.hasClaimed = 0 ∧
    k'.lastEpoch = p0.epoch ∧ k'.target = target.key ∧
    (k0.magic = 0 ∨ k0.lastEpoch.toNat ≤ p0.epoch.toNat) ∧
    p'.totalScore.toNat = p0.totalScore.toNat + delta ∧
    k'.epochScore.toNat = (if rolls then 0 else k0.epochScore.toNat) + delta ∧
    k'.lastCountedSlot =
      (if 0 < delta then maxU64 (minU64 c.slot epochEnd) prevCounted else prevCounted) ∧
    prevCounted.toNat ≤ k'.lastCountedSlot.toNat ∧
    (0 < delta → prevCounted.toNat < k'.lastCountedSlot.toNat ∧
      ∀ start later req, uncountedSlots start later k'.lastCountedSlot c.slot epochEnd req = 0) ∧
    (∀ k, k ≠ pool.key → k ≠ chk.key → c'.accts k = c.accts k)

theorem op2_iff : Op2SubmitReceipt ↔
    ((∀ c pid cfg target pool chk receipt owner rest sg ix,
      let ms := cfg :: target :: pool :: chk :: receipt :: owner :: rest
      LocalTxSetup c ms sg ix pid → IncLive c ms → 2 ≤ ix.size → byteArrayRead ix 0 = 2 →
      incOk c pid ms sg ix = true →
      Op2At c (runInc c pid ms sg ix) cfg target pool chk receipt owner sg ix) ∧
    (∀ c pid cfg target pool chk receipt owner rest sg ix,
      let ms := cfg :: target :: pool :: chk :: receipt :: owner :: rest
      LocalTxSetup c ms sg ix pid → 2 ≤ ix.size → byteArrayRead ix 0 = 2 →
      let c0 := cfgOf c cfg.key
      let p0 := poolOf c pool.key
      (owner.key ∉ sg ∨ incClaimOpenSlot c0.genesisSlot.toNat c0.epochLenSlots.toNat p0.epoch.toNat ≤ c.slot.toNat) →
      incRejects c pid ms sg ix)) := Iff.rfl

theorem acctOrEmpty_congr {c c₂ : Chain} {k : Pubkey} (h : c₂.accts k = c.accts k) :
    c₂.acctOrEmpty k = c.acctOrEmpty k := by
  unfold Chain.acctOrEmpty; rw [h]

/-- The promise holds unchanged for any `cfg` / `receiptKey` recorded in the post-state checkpoint. -/
theorem op2_blind_post_chk_binding (c c' c'' : Chain)
    (cfg target pool chk receipt owner : TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (X Y : Pubkey) (hne : pool.key ≠ chk.key)
    (hk : ∀ k, k ≠ chk.key → c''.accts k = c'.accts k)
    (hchk : chkOf c'' chk.key = { chkOf c' chk.key with cfg := X, receiptKey := Y })
    (h : Op2At c c' cfg target pool chk receipt owner sg ix) :
    Op2At c c'' cfg target pool chk receipt owner sg ix := by
  have hp : poolOf c'' pool.key = poolOf c' pool.key := by
    simp only [poolOf, acctOrEmpty_congr (hk _ hne)]
  dsimp only [Op2At] at h ⊢
  rw [hchk, hp]
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, hf⟩
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, ?_⟩
  intro k hk1 hk2
  rw [hk k hk2]; exact hf k hk1 hk2

/-- The promise holds unchanged when the pre-state pool belongs to another `cfg` / `target` and the
    pre-state target belongs to another `cfg` / has another `targetKey`. -/
theorem op2_blind_pre_pool_target_binding (c c₂ c' : Chain)
    (cfg target pool chk receipt owner : TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (X Y Z W : Pubkey)
    (hcp : cfg.key ≠ pool.key) (hct : cfg.key ≠ target.key)
    (hkp : chk.key ≠ pool.key) (hkt : chk.key ≠ target.key)
    (hrp : receipt.key ≠ pool.key) (hrt : receipt.key ≠ target.key)
    (hs : c₂.slot = c.slot)
    (hsame : ∀ k, k ≠ pool.key → k ≠ target.key → c₂.accts k = c.accts k)
    (hpool : poolOf c₂ pool.key = { poolOf c pool.key with cfg := X, target := Y })
    (htgt : tgtOf c₂ target.key = { tgtOf c target.key with cfg := Z, targetKey := W })
    (hT : c'.accts target.key = c₂.accts target.key)
    (h : Op2At c c' cfg target pool chk receipt owner sg ix) :
    Op2At c₂ c' cfg target pool chk receipt owner sg ix := by
  have hc : cfgOf c₂ cfg.key = cfgOf c cfg.key := by
    simp only [cfgOf, acctOrEmpty_congr (hsame _ hcp hct)]
  have hk0 : chkOf c₂ chk.key = chkOf c chk.key := by
    simp only [chkOf, acctOrEmpty_congr (hsame _ hkp hkt)]
  have hr : c₂.acctOrEmpty receipt.key = c.acctOrEmpty receipt.key :=
    acctOrEmpty_congr (hsame _ hrp hrt)
  dsimp only [Op2At] at h ⊢
  rw [hc, hk0, hr, hpool, htgt, hs]
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, hf⟩
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, ?_⟩
  intro k hk1 hk2
  by_cases hkT : k = target.key
  · subst hkT; rw [hT]
  · rw [hsame k hk1 hkT]; exact hf k hk1 hk2

/-! ### Op 0: the reward mint's authority KEY is never read (only "has some authority") -/

/-- Op 0 positive conclusion, verbatim, with `runInc c pid ms sg ix` abstracted to `c'`. -/
def Op0At (c c' : Chain) (cfg mint tokProg : TxAccMeta) (sg : List Pubkey) : Prop :=
    let m0 := c.acctOrEmpty mint.key
    let cfg' := cfgOf c' cfg.key
    cfg.key ∈ sg ∧ tokProg.key = splTokenProgId ∧ m0.owner = splTokenProgId ∧ m0.data.size = 82 ∧
    splMintInit m0 = 1 ∧ splMintAuthOpt m0 = 1 ∧ splMintFreezeOpt m0 = 0 ∧
    cfg'.magic = INC_CFG_MAGIC ∧ cfg'.mint = mint.key ∧ cfg'.targetCount = 0 ∧
    1 ≤ cfg'.maxTargets.toNat ∧ cfg'.maxTargets.toNat ≤ MAX_TARGETS.toNat ∧
    1 ≤ cfg'.activationDelayEpochs.toNat ∧ 2 ≤ cfg'.epochLenSlots.toNat ∧
    cfg'.activeMintBps = BPS_DEN ∧ cfg'.pendingMintBps = 0 ∧ cfg'.pendingMintActivateEpoch = 0 ∧
    cfg'.weightReserve = 0 ∧ (∀ k, k ≠ cfg.key → c'.accts k = c.accts k)

theorem op0_iff : Op0InitIncentives ↔
    ((∀ c pid cfg mint tokProg rest sg ix,
      let ms := cfg :: mint :: tokProg :: rest
      LocalTxSetup c ms sg ix pid → IncLive c ms → ix.size = 113 → byteArrayRead ix 0 = 0 →
      incOk c pid ms sg ix = true →
      Op0At c (runInc c pid ms sg ix) cfg mint tokProg sg) ∧
    (∀ c pid cfg mint tokProg rest sg ix,
      let ms := cfg :: mint :: tokProg :: rest
      LocalTxSetup c ms sg ix pid → 113 ≤ ix.size → byteArrayRead ix 0 = 0 →
      (cfg.key ∉ sg ∨ byteArrayReadU32 (c.acctOrEmpty cfg.key).data 0 ≠ 0 ∨
        byteArrayReadU64 ix 1 = 0 ∨ byteArrayReadU64 ix 1 > byteArrayReadU64 ix 17 ∨
        byteArrayReadU64 ix 25 < 2 ∨ byteArrayReadU64 ix 33 = 0 ∨
        byteArrayReadU64 ix 41 = 0 ∨ byteArrayReadU64 ix 41 > MAX_TARGETS) → incRejects c pid ms sg ix)) :=
  Iff.rfl

/-- The Op 0 conclusion reads the mint account only through `owner`, `data.size` and the four readers
    `splMintInit / splMintAuthOpt / splMintFreezeOpt`. So it is unchanged for any other mint image
    with the same readings. -/
theorem op0_blind_mint_authority (c c₂ c' c₂' : Chain) (cfg mint tokProg : TxAccMeta)
    (sg : List Pubkey)
    (ho : (c₂.acctOrEmpty mint.key).owner = (c.acctOrEmpty mint.key).owner)
    (hs : (c₂.acctOrEmpty mint.key).data.size = (c.acctOrEmpty mint.key).data.size)
    (hi : splMintInit (c₂.acctOrEmpty mint.key) = splMintInit (c.acctOrEmpty mint.key))
    (ha : splMintAuthOpt (c₂.acctOrEmpty mint.key) = splMintAuthOpt (c.acctOrEmpty mint.key))
    (hf : splMintFreezeOpt (c₂.acctOrEmpty mint.key) = splMintFreezeOpt (c.acctOrEmpty mint.key))
    (hcfg : cfgOf c₂' cfg.key = cfgOf c' cfg.key)
    (hframe : ∀ k, k ≠ cfg.key → c₂'.accts k = c₂.accts k)
    (h : Op0At c c' cfg mint tokProg sg) : Op0At c₂ c₂' cfg mint tokProg sg := by
  dsimp only [Op0At] at h ⊢
  rw [ho, hs, hi, ha, hf, hcfg]
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, _⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, hframe⟩

/-- Two 82-byte SPL mint images with identical Op 0 readings and different authority keys. -/
def mintImg (b : UInt8) : ByteArray :=
  ⟨((List.replicate 82 (0 : UInt8)).set 0 1 |>.set 45 1 |>.set 5 b).toArray⟩

theorem mint_authority_key_is_not_read :
    (mintImg 0).size = 82 ∧ (mintImg 7).size = 82 ∧
    byteArrayReadU32 (mintImg 0) 0 = byteArrayReadU32 (mintImg 7) 0 ∧
    byteArrayRead (mintImg 0) 45 = byteArrayRead (mintImg 7) 45 ∧
    byteArrayReadU32 (mintImg 0) 46 = byteArrayReadU32 (mintImg 7) 46 ∧
    byteArrayReadPubkey (mintImg 0) 4 ≠ byteArrayReadPubkey (mintImg 7) 4 := by
  decide +kernel

#print axioms op2_blind_post_chk_binding
#print axioms op2_blind_pre_pool_target_binding
#print axioms op0_blind_mint_authority
#print axioms mint_authority_key_is_not_read

end Percolator.Witness.Incentives
