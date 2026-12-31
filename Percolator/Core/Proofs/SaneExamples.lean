import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Proofs.OwnerExamples
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.ResolveExamples
import Percolator.Core.Proofs.ClearPositionExamples
import Percolator.Core.Proofs.StoryShown
import Percolator.Core.Abi.Fixtures

/-!
# The payments out of a `Sane` DEX that has money

What `Headline.KeepsSane` assumes of a payout of a pot and of a claim on a resolved market, met together
for the DEX of the call. The three pots are paid out of the history after Ann has taken out money. The
signature of a pot's key is given here by hand: it is an address of the BufferPools program, which signs by calling.
The claim is on a market made by hand, with a gain of 5 and a pool of 4.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.SaneExamples

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Abi
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Proofs.Story

theorem small_annOut : Small annOut := small_of (by decide +kernel)

theorem sane_annOut : Sane (chain annOut) Story.program dex := sane_at way_annOut (by decide +kernel)

/-! ### All of the reward, with amount 0 -/

def payoutMetas (key : Pubkey) : List TxAccMeta :=
  [⟨dex, false⟩, ⟨market, true⟩, ⟨key, false⟩, ⟨annTokens, true⟩, ⟨mint, false⟩, ⟨vault, true⟩,
    ⟨splTokenProgId, false⟩]

def reward : PotPayout.Call .reward :=
  call annOut (payoutMetas rewardKey) [rewardKey] (amountIx IxOp.claimReward 0) (Nat.le_refl 7) ⟨by decide, rfl⟩
    (setup small_annOut (by decide) (by decide) (by decide +kernel))

theorem reward_allowed : reward.Allowed := by
  unfold PotPayout.Call.Allowed Attempt.Distinct IsRecord
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  all_goals
    first
      | decide +kernel
      | exact List.mem_singleton_self _
      | (change metaIsWritable _ _ = true
         decide +kernel)
      | (intro h
         first
         | (cases h; done)
         | (unfold PotPayout.Countable; decide +kernel)
         | exact ⟨by decide +kernel, by decide +kernel⟩)

theorem reward_ready : reward.TokensReady := by
  refine ⟨?_, show ed25519IsOffCurve vault = true by decide +kernel, by decide +kernel⟩
  constructor
  all_goals decide +kernel

/-- The fees of the first market are paid, out of the DEX of the history. -/
theorem reward_paid : reward.ok ∧ Sane reward.c reward.pid reward.dex.key ∧ 0 < reward.amount := by
  have is : reward.dex.key = dex := by decide +kernel
  refine ⟨PotPayout.works .reward reward reward_allowed reward_ready
    (setup small_annOut (by decide) (by decide) (by decide +kernel)), is ▸ sane_annOut, by decide +kernel⟩

/-! ### A part of each pot -/

def potKey : PotPayout.Pot → Pubkey
  | .crossMarginBuffer => crossMarginBufferKey
  | .bankruptcyBuffer => bankruptcyBufferKey
  | .reward => rewardKey

def payout (pot : PotPayout.Pot) : PotPayout.Call pot :=
  call annOut (payoutMetas (potKey pot)) [potKey pot] (amountIx pot.op 40000) (Nat.le_refl 7)
    (by cases pot <;> exact ⟨by decide, rfl⟩)
    (setup small_annOut (by cases pot <;> decide) (by cases pot <;> decide) (by cases pot <;> decide +kernel))

theorem payout_allowed (pot : PotPayout.Pot) : (payout pot).Allowed := by
  cases pot
  all_goals
    unfold PotPayout.Call.Allowed Attempt.Distinct IsRecord
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    all_goals
      first
        | decide +kernel
        | exact List.mem_singleton_self _
        | (change metaIsWritable _ _ = true
           decide +kernel)
        | (intro h
           first
           | (cases h; done)
           | (unfold PotPayout.Countable; decide +kernel)
           | exact ⟨by decide +kernel, by decide +kernel⟩)

theorem payout_ready (pot : PotPayout.Pot) : (payout pot).TokensReady := by
  cases pot
  all_goals
    refine ⟨?_, show ed25519IsOffCurve vault = true by decide +kernel, by decide +kernel⟩
    constructor
    all_goals decide +kernel

/-- Each pot of the first market pays, out of the DEX of the history. -/
theorem pot_paid (pot : PotPayout.Pot) :
    (payout pot).ok ∧ Sane (payout pot).c (payout pot).pid (payout pot).dex.key := by
  have is : (payout pot).dex.key = dex := by cases pot <;> decide +kernel
  refine ⟨PotPayout.works pot _ (payout_allowed pot) (payout_ready pot)
    (setup small_annOut (by cases pot <;> decide) (by cases pot <;> decide) (by cases pot <;> decide +kernel)),
    is ▸ sane_annOut⟩

/-! ### A claim on a resolved market -/

section Resolved

open Percolator.Core.Proofs.ResolveExamples
open Percolator.Core.Proofs.OwnerExamples (meta_)
open Percolator.Core.Proofs.ClearPosition.Examples (key bytes fast)

/-- Resolved: it owes a gain of 5 and has 4 for it. -/
def resolved : ChainAcct :=
  ⟨key 11, key 1, 1, bytes Rec.Market.size.toNat [(0, 0x4D), (1, 0x4B), (2, 0x54), (3, 0x50), (4, STATUS_RESOLVED),
      (8, 7), (16, 10),
    (112, 9), (280, 100), (303, 0x40), (455, 0x40), (360, 4), (376, 5), (408, 4), (416, 5), (256, 1)], false⟩

/-- A closed position in that market, with a gain of 5 that is not paid yet. -/
def owed : ChainAcct :=
  ⟨key 12, key 1, 1, bytes 904 [(0, 0x50), (1, 0x46), (2, 0x4C), (3, 0x4F), (8, 10), (136, 1), (144, 7), (152, 11),
    (200, 5)], false⟩

def resolvedChain : Chain := WitnessAuto.mkChain 1 [resolved, owed]

theorem elsewhere {k : Pubkey} (a : k ≠ key 11) (b : k ≠ key 12) :
    (resolvedChain.acctOrEmpty k).owner ≠ key 1 := by
  have h1 : (key 11 == k) = false := beq_false_of_ne (Ne.symm a)
  have h2 : (key 12 == k) = false := beq_false_of_ne (Ne.symm b)
  simp only [Chain.acctOrEmpty, resolvedChain, WitnessAuto.mkChain, List.find?, resolved, owed, h1, h2]
  decide

theorem owed_data : (resolvedChain.acctOrEmpty (key 12)).data = owed.data := by
  have h : (key 11 == key 12) = false := by decide
  simp only [Chain.acctOrEmpty, resolvedChain, WitnessAuto.mkChain, List.find?, resolved, owed, h, beq_self_eq_true]

theorem resolved_data : (resolvedChain.acctOrEmpty (key 11)).data = resolved.data := by
  simp only [Chain.acctOrEmpty, resolvedChain, WitnessAuto.mkChain, List.find?, resolved, beq_self_eq_true]

local macro "fast!" : tactic => `(tactic| (
  simp only [SumsExact, sumOf, heldIn, positions, marketAt, List.map_cons, List.map_nil, resolved_data, owed_data,
    owed, fast]
  decide +kernel))

theorem isMarket : MarketOf resolvedChain (key 1) (key 10) (key 11) := by
  unfold MarketOf
  decide +kernel

theorem isPortfolio : PortfolioOf resolvedChain (key 1) (key 10) (key 12) := by
  unfold PortfolioOf
  decide +kernel

theorem only_market {k : Pubkey} (h : MarketOf resolvedChain (key 1) (key 10) k) : k = key 11 := by
  refine Classical.byContradiction fun a => ?_
  by_cases b : k = key 12
  · have no : (resolvedChain.acctOrEmpty (key 12)).data.size ≠ Rec.Market.size.toNat := by decide +kernel
    exact no (b ▸ h.2.1)
  · exact elsewhere a b h.1

theorem only_portfolio {k : Pubkey} (h : PortfolioOf resolvedChain (key 1) (key 10) k) : k = key 12 := by
  refine Classical.byContradiction fun b => ?_
  by_cases a : k = key 11
  · have no : (resolvedChain.acctOrEmpty (key 11)).data.size ≠ Rec.Portfolio.accountSize.toNat := by decide +kernel
    exact no (a ▸ h.2.1)
  · exact elsewhere a b h.1

theorem rich {k : Pubkey} {n : Nat} (h : (resolvedChain.acctOrEmpty k).data.size = n + 1) :
    (resolvedChain.acctOrEmpty k).lamports ≠ 0 := by
  by_cases a : k = key 11
  · subst a
    decide +kernel
  by_cases b : k = key 12
  · subst b
    decide +kernel
  have h1 : (key 11 == k) = false := beq_false_of_ne (Ne.symm a)
  have h2 : (key 12 == k) = false := beq_false_of_ne (Ne.symm b)
  simp only [Chain.acctOrEmpty, resolvedChain, WitnessAuto.mkChain, List.find?, resolved, owed, h1, h2] at h
  exact absurd h (Nat.succ_ne_zero _).symm

theorem sane_resolved : Sane resolvedChain (key 1) (key 10) := by
  have sums : let m := marketAt resolvedChain (key 11)
      heldIn resolvedChain [key 12] (key 11) (Positions.units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
      heldIn resolvedChain [key 12] (key 11) (Positions.units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
      heldIn resolvedChain [key 12] (key 11) (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
      heldIn resolvedChain [key 12] (key 11) (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
    fast!
  have totals : SumsExact (resolvedChain.acctOrEmpty (key 12)).data := by fast!
  have free : ∀ j < 8, (positionIn (resolvedChain.acctOrEmpty (key 12)).data j).active = 0 →
      positionIn (resolvedChain.acctOrEmpty (key 12)).data j = noPosition := by fast!
  have one : positions resolvedChain (key 12) = [positionIn (resolvedChain.acctOrEmpty (key 12)).data 0] := by fast!
  have leg : let l := positionIn (resolvedChain.acctOrEmpty (key 12)).data 0
      l.market = key 11 ∧ l.marketId = (marketAt resolvedChain (key 11)).marketId ∧ l.side = SIDE_FLAT ∧
      0 < l.posPnl ∧ l.rawBasis = 0 ∧ l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57 := by fast!
  have limits : Limits (marketAt resolvedChain (key 11)) := by
    unfold Limits
    decide +kernel
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · obtain rfl := only_market hk
    match ps, once, all with
    | [], _, _ => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    | [p], _, all =>
      obtain rfl := only_portfolio (all p List.mem_cons_self)
      exact sums
    | p :: q :: ps, once, all =>
      have hp := only_portfolio (all p List.mem_cons_self)
      have hq := only_portfolio (all q (List.mem_cons_of_mem _ List.mem_cons_self))
      exact absurd (hp.trans hq.symm) fun e => (List.nodup_cons.mp once).1 (e ▸ List.mem_cons_self)
  · obtain rfl := only_portfolio hp
    obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := leg
    refine ⟨totals, free, by rw [one]; simp, fun l hl => ?_⟩
    rw [one] at hl
    obtain rfl := List.mem_singleton.mp hl
    rw [l1, l2, l3]
    exact ⟨isMarket, rfl, .inr l4, .inl rfl, ⟨fun _ => l5, fun _ => rfl⟩, fun h => absurd rfl h, l6, l7⟩
  · obtain rfl := only_market hk
    exact ⟨limits, by decide +kernel⟩
  · rcases hk with ⟨-, hk⟩ | hk | hk
    · exact rich (n := 79) hk.2.1
    · exact rich (n := 471) hk.2.1
    · exact rich (n := 903) hk.2.1

def claim : Resolve.ClaimCall where
  c := resolvedChain
  pid := key 1
  sg := []
  ix := ByteArray.mk #[IxOp.claimResolved, 0]
  metas := [meta_ 11 true, meta_ 12 true]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    unfold AgaveTxBounds
    decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- A gain of 4 is paid on the resolved market of a `Sane` DEX. -/
theorem claim_paid : claim.ok ∧ Sane claim.c claim.pid claim.mkt.before.dex ∧ 0 < claim.pay := by
  have apart : claim.Distinct := by
    unfold Attempt.Distinct
    decide +kernel
  have writable : claim.mkt.writable ∧ claim.pfl.writable := ⟨by exact rfl, by exact rfl⟩
  have records : Audit.MarketAt claim.mkt.old claim.pid ∧ Audit.PortfolioAt claim.pfl.old claim.pid := by
    unfold Audit.MarketAt Audit.PortfolioAt IsRecord
    decide +kernel
  have rest : claim.pfl.before.dex = claim.mkt.before.dex ∧ claim.mkt.before.status = STATUS_RESOLVED ∧
      claim.index < MAX_LEGS.toNat ∧ claim.leg.active ≠ 0 ∧ claim.leg.market = claim.mkt.key ∧
      claim.leg.side = SIDE_FLAT ∧ claim.leg.rawBasis = 0 ∧ claim.leg.lockedMm = 0 ∧
      claim.pay ≤ claim.mkt.before.realizedPool.toNat ∧ claim.leg.posPnl ≤ claim.mkt.before.totalPosPnl := by
    decide +kernel
  have fits : Audit.Fits (claim.pfl.before.capital.toNat + claim.pay) := by
    unfold Audit.Fits
    decide +kernel
  have is : claim.mkt.before.dex = key 10 := by decide +kernel
  refine ⟨canClaim claim (by decide) apart (by decide) writable records rest fits (by
    unfold Resolve.Room Audit.Fits
    decide +kernel), is ▸ sane_resolved, by decide +kernel⟩

end Resolved

end Percolator.Core.Proofs.SaneExamples

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.SaneExamples."
