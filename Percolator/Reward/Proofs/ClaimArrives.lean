import LeanSVM.Verify.MemBytes
import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Proofs.Program
import Percolator.Reward.Audit.ClaimArrives
import Percolator.Reward.Proofs.StartEpochPromises

/-!
# Percolator.Reward.Proofs.ClaimArrives

`ClaimArrives` and `ClaimEmptiesTheMarket`: the quote vault, the market and the DEX vault after a `StartEpoch` whose
call ran Percolator Core.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.StartEpoch

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.StartEpoch

theorem claimAsked {ix : ByteArray} {v : UInt64} (data : ix.data.toList = IxOp.claimReward :: u64ToLeBytes v) :
    byteArrayReadU64 ix 1 = v ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.claimReward := by
  obtain rfl : ix = ⟨(IxOp.claimReward :: u64ToLeBytes v).toArray⟩ := by
    apply ByteArray.ext
    rw [← data, Array.toArray_toList]
  refine ⟨LeanSVM.Verify.MemBytes.byteArrayReadU64_of_word fun k hk => ?_, Nat.succ_pos _, rfl⟩
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

/-- The same lamports, owner and data. -/
private def Same (a b : ChainAcct) : Prop := b.lamports = a.lamports ∧ b.owner = a.owner ∧ b.data = a.data

/-- One instruction of Core with the accounts and data of the claim moves `amount` from `vault` to `dest`. -/
private theorem corePays {core dex market authority mint vault dest token : Pubkey} {amount : UInt64}
    {c c' : Chain}
    (ran : CalleeRan core Percolator.Core.program (IxOp.claimReward :: u64ToLeBytes amount)
      [(dex, false, false), (market, true, false), (authority, false, true), (dest, true, false),
        (mint, false, false), (vault, true, false), (token, false, false)] c c')
    (some_ : amount ≠ 0) :
    (c.acctOrEmpty dest).data.size = 165 ∧
    Percolator.Core.Audit.OnlyBalance (c.acctOrEmpty dest) (c'.acctOrEmpty dest) ∧
    (c'.acctOrEmpty dest).splAmount.toNat = (c.acctOrEmpty dest).splAmount.toNat + amount.toNat ∧
    (c.acctOrEmpty vault).data.size = 165 ∧
    (c'.acctOrEmpty vault).data.size = (c.acctOrEmpty vault).data.size ∧
    (c'.acctOrEmpty vault).splAmount.toNat + amount.toNat = (c.acctOrEmpty vault).splAmount.toNat ∧
    (c.acctOrEmpty market).data.size = Percolator.Rec.Market.size.toNat ∧
    (c'.acctOrEmpty market).data.size = (c.acctOrEmpty market).data.size ∧
    (Percolator.Rec.Market.readBytes (c'.acctOrEmpty market).data).rewardAccrued =
      (Percolator.Rec.Market.readBytes (c.acctOrEmpty market).data).rewardAccrued - amount := by
  obtain ⟨inner, linked, returns, signers, ix, post, policy, unlinked, data, -, bounds, run, accepted, rfl⟩ := ran
  obtain ⟨askedIs, long, byte⟩ := claimAsked data
  let d : Percolator.Core.Audit.PotPayout.Call .reward :=
    ⟨c, core, signers, ix, metasOf [(dex, false, false), (market, true, false), (authority, false, true),
        (dest, true, false), (mint, false, false), (vault, true, false), (token, false, false)],
      inner, linked, returns, (by decide : 7 ≤ 7), bounds, ⟨long, byte⟩, policy, unlinked⟩
  have entry : Percolator.Core.program ACC_MEM_LO d.start = .ok () post := run
  have committed : d.committed = commitIx c d.metas signers post := by
    unfold Attempt.committed
    rw [d.result_of_run entry accepted]
  have paid := Percolator.Core.Audit.PotPayout.tokensArrive .reward d ⟨post, entry, accepted⟩
  have amountIs : d.amount = amount := by
    have same : d.asked = amount := askedIs
    rw [Percolator.Core.Audit.PotPayout.amount_asked d (same ▸ some_), same]
  have books := Percolator.Core.Audit.PotPayout.onlyThisPotPays .reward d ⟨post, entry, accepted⟩
  have kept : d.committed.acctOrEmpty market = d.after.acctOrEmpty market :=
    (d.after_survivor ⟨post, entry, accepted⟩ (by
      have data : d.after.acctOrEmpty market =
          { d.c.acctOrEmpty market with data := (d.after.acctOrEmpty market).data } :=
        books.2.1.2.1
      rw [data]
      exact books.2.1.1)).symm
  have size : (d.after.acctOrEmpty market).data.size = (c.acctOrEmpty market).data.size := books.2.1.2.2
  have record : Percolator.Rec.Market.readBytes (d.after.acctOrEmpty market).data =
      { Percolator.Rec.Market.readBytes (c.acctOrEmpty market).data with
        rewardAccrued := (Percolator.Rec.Market.readBytes (c.acctOrEmpty market).data).rewardAccrued - d.amount } :=
    books.1
  have old : (c.acctOrEmpty market).data.size = Percolator.Rec.Market.size.toNat :=
    size.symm.trans books.2.2.2.2.1
  rw [amountIs] at record
  rw [← kept, committed] at size record
  rw [amountIs, committed] at paid
  exact ⟨paid.destination.2.1, paid.destinationBytes, paid.arrived, paid.source.2.1, paid.sourceBytes.2.1, paid.left,
    old, size, by rw [record]⟩

private theorem claimRan : ∀ d : Call, d.ok → d.claim ≠ 0 → CoreIsDeployed d →
    ∃ c₀ after : Chain,
      CalleeRan d.core.key Percolator.Core.program (IxOp.claimReward :: u64ToLeBytes d.claim)
        [(d.dex.key, false, false), (d.market.key, true, false), (d.authority.key, false, true),
          (d.quoteVault.key, true, false), (d.quoteMint.key, false, false), (d.dexVault.key, true, false),
          (d.token.key, false, false)] c₀ after ∧
      ∀ k ∈ [d.market.key, d.dexVault.key, d.quoteVault.key],
        (after.acctOrEmpty k).data.size = (c₀.acctOrEmpty k).data.size →
        (c₀.acctOrEmpty k).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat →
        Same (d.c.acctOrEmpty k) (c₀.acctOrEmpty k) ∧ Same (after.acctOrEmpty k) (d.committed.acctOrEmpty k) := by
  intro d ok some_ deployed
  obtain ⟨x, a, b, r⟩ := ran d ok
  have count : 10 ≤ d.metas.length := Nat.le_of_eq r.ten.symm
  have linkedRun : RanLinked d.linked d.cpi startEntry d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    obtain ⟨post, run, accepted⟩ := ok
    have committed : d.committed = commitIx d.c d.metas d.sg post := by
      unfold Attempt.committed
      rw [Attempt.result_of_run _ run accepted]
    have calls : d.calls = post.cpiCalls := by
      unfold Attempt.calls
      rw [Attempt.result_of_run _ run accepted]
    rw [dispatch_eq (st := d.start) d.fits rfl d.opcode.1 d.opcode.2] at run
    unfold startEpochEntry at run
    have inner := (CheckedDispatch.exactly_ok (st := d.start) d.fits rfl run (by decide)).2
    rw [handle_eq] at inner
    exact ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, inner,
      committed, calls.symm⟩
  have program : x.key claimCall.progSlot = d.core.key := r.named.core
  have claimed : (a.claim != 0) = true := bne_iff_ne.mpr (r.claim.symm ▸ some_)
  have inputs := r.isInputs count
  have all := Handler.accepted_signed_all startChecks (call := claimCall) (start_safe _) (start_bounded _)
    claim_sized rfl d.fits linkedRun count (inputs ▸ r.readEval) r.computed claimed
    (inputs ▸ program.symm ▸ deployed.1)
  dsimp only at all
  rw [← inputs] at all
  have entries : Handler.calledWith x claimCall a d.c.slot b =
      [(d.dex.key, false, false), (d.market.key, true, false), (d.authority.key, false, true),
        (d.quoteVault.key, true, false), (d.quoteMint.key, false, false), (d.dexVault.key, true, false),
        (d.token.key, false, false)] := by
    rw [← r.named.dex, ← r.named.market, ← r.named.authority, ← r.named.quoteMint, ← r.named.dexVault,
      ← r.named.quoteVault, ← r.named.token]
    rfl
  have data : (claimCall.data a d.c.slot b).toBytes = IxOp.claimReward :: u64ToLeBytes d.claim := by
    rw [← r.claim]
    rfl
  rw [program, entries, data] at all
  obtain ⟨c₁, c₀, after, wrote, same, -, run, holds⟩ := all.ran deployed
  refine ⟨c₀, after, run, fun k listed size bound => ?_⟩
  have passed : (k, true, false) ∈ [(d.dex.key, false, false), (d.market.key, true, false),
      (d.authority.key, false, true), (d.quoteVault.key, true, false), (d.quoteMint.key, false, false),
      (d.dexVault.key, true, false), (d.token.key, false, false)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl <;> simp
  have untouched : c₁.acctOrEmpty k = d.c.acctOrEmpty k := by
    refine wrote.others _ fun member => ?_
    simp only [List.map_ofFn, List.mem_ofFn] at member
    obtain ⟨i, is⟩ := member
    have distinct := r.injective
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    all_goals
      first
        | rw [← r.named.market] at is
        | rw [← r.named.dexVault] at is
        | rw [← r.named.quoteVault] at is
      have at_ := distinct is
      revert at_
      match i with
      | 0 => exact fun h => by cases h
      | 1 => exact fun h => by cases h
  have start := same (k, true, false) passed
  rw [untouched] at start
  have sizes : (c₀.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size := by
    have := congrArg (fun a => a.data.length) start
    simpa [CpiAccountSnapshot.of] using this
  have held := holds k false passed (by rw [untouched, size, sizes]) (by rw [untouched, ← sizes]; exact bound)
  refine ⟨?_, ?_⟩
  · have lamports := congrArg (·.lamports) start
    have owner := congrArg (·.owner) start
    have bytes := congrArg (·.data) start
    simp only [CpiAccountSnapshot.of] at lamports owner bytes
    exact ⟨lamports, pubkeyToBytes_injective owner, ByteArray.ext (Array.toList_inj.mp bytes)⟩
  · have lamports := congrArg (·.lamports) held
    have owner := congrArg (·.owner) held
    have bytes := congrArg (·.data) held
    simp only [CpiAccountSnapshot.of] at lamports owner bytes
    exact ⟨lamports, pubkeyToBytes_injective owner, ByteArray.ext (Array.toList_inj.mp bytes)⟩

theorem claimArrives : ClaimArrives := by
  intro d ok some_ deployed
  obtain ⟨c₀, after, run, carried⟩ := claimRan d ok some_ deployed
  obtain ⟨tokenSize, balance, arrived, -⟩ := corePays run some_
  obtain ⟨before, later⟩ := carried d.quoteVault.key (by simp) balance.2.1 (by rw [tokenSize]; decide)
  have old : d.quoteVault.old = d.c.acctOrEmpty d.quoteVault.key := rfl
  have new : d.quoteVault.committed = d.committed.acctOrEmpty d.quoteVault.key := rfl
  rw [old, new]
  unfold Percolator.Core.Audit.OnlyBalance Percolator.Core.Audit.OnlyBytes ChainAcct.splAmount
    ChainAcct.splIsNative at *
  rw [later.2.2, later.2.1, later.1, ← before.2.2, ← before.2.1, ← before.1]
  exact ⟨balance, arrived⟩

theorem claimEmptiesTheMarket : ClaimEmptiesTheMarket := by
  intro d ok some_ deployed
  obtain ⟨c₀, after, run, carried⟩ := claimRan d ok some_ deployed
  obtain ⟨-, -, -, vaultSize, vaultKept, left, marketSize, marketKept, accrued⟩ := corePays run some_
  obtain ⟨market₀, market₁⟩ := carried d.market.key (by simp) marketKept (by rw [marketSize]; decide)
  obtain ⟨vault₀, vault₁⟩ := carried d.dexVault.key (by simp) vaultKept (by rw [vaultSize]; decide)
  have all : d.claim = (Percolator.Rec.Market.readBytes (d.c.acctOrEmpty d.market.key).data).rewardAccrued := by
    have claimed := some_
    unfold Call.claim at claimed ⊢
    split
    · rfl
    · next dead => exact absurd (ite_eq_right dead) claimed
  refine ⟨?_, ?_⟩
  · change (Percolator.Rec.Market.readBytes (d.committed.acctOrEmpty d.market.key).data).rewardAccrued = 0
    rw [market₁.2.2, accrued, market₀.2.2, ← all, UInt64.sub_self]
  · change (d.committed.acctOrEmpty d.dexVault.key).splAmount.toNat + d.claim.toNat =
      (d.c.acctOrEmpty d.dexVault.key).splAmount.toNat
    unfold ChainAcct.splAmount at left ⊢
    rw [vault₁.2.2, ← vault₀.2.2]
    exact left

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.StartEpoch.claim"

end Percolator.Reward.Proofs.StartEpoch
