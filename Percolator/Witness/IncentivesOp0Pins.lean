import Percolator.Incentives.Audit.Incentives

/-!
# Witness: `Op0InitIncentives` never states the governance authority or the issuance schedule

`Percolator/Incentives/Audit/Incentives.lean:58-79`. The success half reads the post-state config
`cfg'` only through `magic`, `mint`, `targetCount`, bounds on `maxTargets` /
`activationDelayEpochs` / `epochLenSlots`, `activeMintBps`, `pendingMintBps`,
`pendingMintActivateEpoch` and `weightReserve`. It never mentions `govProgram`, `govRealm`,
`initEpochMint`, `rampStep`, `terminalEpochMint`, `genesisSlot` or `pdaBump`, and it never says
`maxTargets` / `epochLenSlots` / `activationDelayEpochs` equal the signed instruction values.
AUDIT.md "Bootstrap (Op 0)" says Op 0 "pins ... `govProgram`, `govRealm`, and birth schedule".
Every later governance promise (Ops 4 / 7 / 8) is relative to `c0.govProgram` / `c0.govRealm`,
and the issuance caps are relative to `cfg.terminalEpochMint`.

`op0_iff` restates the promise with the `cfg'` clauses factored into `Op0CfgFacts` (`Iff.rfl`);
`op0_blind_to_authority_and_schedule` shows `Op0CfgFacts` is unchanged by arbitrary values of
those fields (`Iff.rfl`), and `op0_blind_to_sizing` the same for any in-bound sizing values.
-/
namespace Percolator.Witness.IncentivesOp0

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule Percolator.Incentives.Audit

/-- The success-half clauses that read `cfg'`, with the trailing frame `R`. -/
def Op0CfgFacts (cfg' : IncentiveConfig) (mintKey : Pubkey) (R : Prop) : Prop :=
  cfg'.magic = INC_CFG_MAGIC ∧ cfg'.mint = mintKey ∧ cfg'.targetCount = 0 ∧
  1 ≤ cfg'.maxTargets.toNat ∧ cfg'.maxTargets.toNat ≤ MAX_TARGETS.toNat ∧
  1 ≤ cfg'.activationDelayEpochs.toNat ∧ 2 ≤ cfg'.epochLenSlots.toNat ∧
  cfg'.activeMintBps = BPS_DEN ∧ cfg'.pendingMintBps = 0 ∧ cfg'.pendingMintActivateEpoch = 0 ∧
  cfg'.weightReserve = 0 ∧ R

theorem op0_iff : Op0InitIncentives ↔
    ((∀ c pid cfg mint tokProg rest sg ix,
      let ms := cfg :: mint :: tokProg :: rest
      LocalTxSetup c ms sg ix pid → IncLive c ms → ix.size = 113 → byteArrayRead ix 0 = 0 →
      incOk c pid ms sg ix = true →
      let m0 := c.acctOrEmpty mint.key
      let cfg' := cfgOf (runInc c pid ms sg ix) cfg.key
      cfg.key ∈ sg ∧ tokProg.key = splTokenProgId ∧ m0.owner = splTokenProgId ∧ m0.data.size = 82 ∧
      splMintInit m0 = 1 ∧ splMintAuthOpt m0 = 1 ∧
      isCanonicalIncPda TAG_INC_MINT cfg.key [] pid (splMintAuth m0) ∧ splMintFreezeOpt m0 = 0 ∧
      Op0CfgFacts cfg' mint.key (∀ k, k ≠ cfg.key → (runInc c pid ms sg ix).accts k = c.accts k)) ∧
    (∀ c pid cfg mint tokProg rest sg ix,
      let ms := cfg :: mint :: tokProg :: rest
      LocalTxSetup c ms sg ix pid → 113 ≤ ix.size → byteArrayRead ix 0 = 0 →
      (cfg.key ∉ sg ∨ byteArrayReadU32 (c.acctOrEmpty cfg.key).data 0 ≠ 0 ∨
        byteArrayReadU64 ix 1 = 0 ∨ byteArrayReadU64 ix 1 > byteArrayReadU64 ix 17 ∨
        byteArrayReadU64 ix 25 < 2 ∨ byteArrayReadU64 ix 33 = 0 ∨
        byteArrayReadU64 ix 41 = 0 ∨ byteArrayReadU64 ix 41 > MAX_TARGETS) → incRejects c pid ms sg ix)) :=
  Iff.rfl

/-- Any governance program / realm, schedule, genesis slot and PDA bump satisfy the same clauses. -/
theorem op0_blind_to_authority_and_schedule (cfg' : IncentiveConfig) (mintKey : Pubkey) (R : Prop)
    (gov realm : Pubkey) (init ramp terminal genesis : UInt64) (bump : UInt8) :
    Op0CfgFacts cfg' mintKey R ↔
    Op0CfgFacts { cfg' with
      govProgram := gov, govRealm := realm, initEpochMint := init,
      rampStep := ramp, terminalEpochMint := terminal, genesisSlot := genesis, pdaBump := bump }
      mintKey R :=
  Iff.rfl

/-- Sizing fields are only bounded: any in-bound `maxTargets` / `epochLenSlots` /
    `activationDelayEpochs` satisfies the clauses, whatever the instruction said. -/
theorem op0_blind_to_sizing (cfg' : IncentiveConfig) (mintKey : Pubkey) (R : Prop)
    (h : Op0CfgFacts cfg' mintKey R) :
    Op0CfgFacts { cfg' with
      maxTargets := 1, epochLenSlots := 2, activationDelayEpochs := 1 } mintKey R := by
  obtain ⟨h1, h2, h3, _, _, _, _, h8, h9, h10, h11, hR⟩ := h
  exact ⟨h1, h2, h3, (by dsimp only; decide), (by dsimp only; decide), (by dsimp only; decide),
    (by dsimp only; decide), h8, h9, h10, h11, hR⟩

#print axioms op0_iff
#print axioms op0_blind_to_authority_and_schedule
#print axioms op0_blind_to_sizing

end Percolator.Witness.IncentivesOp0
