import Percolator.MintStays
import Percolator.Reward.Proofs.HistoryMoney
import Percolator.Reward.Proofs.HistoryMoneyClaim

/-!
# Percolator.Reward.Proofs.HistoryThaw

The escrow of a reward is never frozen, unless it holds wrapped SOL: `InitReward` took a target mint without a freeze
authority, and that mint stays (`MintsFunded`).
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History

variable {cfg pid : Pubkey} {m : Nat} {c c' : Chain}

/-- Every mint has lamports, and the reward's escrow is not frozen. -/
structure Thaw (pid cfg : Pubkey) (c : Chain) : Prop where
  minted : MintsFunded c
  escrow : IsReward c pid cfg → ¬ (rewardAt c cfg).targetMint = Audit.InitReward.wrappedSol →
    NobodyCanFreeze (c.acctOrEmpty (rewardAt c cfg).targetMint) ∧
      (c.acctOrEmpty (rewardAt c cfg).targetEscrow).splState = 1

theorem Thaw.same (thaw : Thaw pid cfg c) (same : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k) : Thaw pid cfg c' := by
  constructor
  · intro k
    rw [same k]
    exact thaw.minted k
  · unfold IsReward rewardAt
    rw [same cfg, same, same]
    exact thaw.escrow

theorem Thaw.reap (thaw : Thaw pid cfg c) (notSystem : pid ≠ systemProgId) (books : Books pid c)
    (funds : IsReward c pid cfg → Funds pid cfg m c) : Thaw pid cfg (reapZeroLamportAccounts c) := by
  refine ⟨.reap c, fun reward notSol => ?_⟩
  have out : Outside pid c (reapZeroLamportAccounts c) [] := ⟨fun k _ => reap_calm notSystem books k, books.live⟩
  have record := out.reward (k := cfg) List.not_mem_nil
  have was := record.1.mp reward
  rw [record.2 was] at notSol ⊢
  obtain ⟨_, -, -, held⟩ := (funds was).accounts
  have old := thaw.escrow was notSol
  refine ⟨reap_mint thaw.minted old.1, ?_⟩
  rw [reap_same held.live]
  exact old.2

/-! ### The program's own instructions, but for `StartEpoch` -/

/-- What such an instruction leaves of an account. -/
inductive Steady (pid : Pubkey) (a b : ChainAcct) : Prop where
  | record (was : a.owner = pid) (now : b.owner = pid ∨ b.data.size = 0)
  | lamports {l : UInt64} (same : b = { a with lamports := l }) (more : a.lamports.toNat ≤ l.toNat)
  | token (was : a.data.size = 165) (now : b.data.size = a.data.size)
      (state : a.splDelegateOpt = 0 → b.splState = a.splState)
  | mint (only : OnlyBytes 36 44 a b) (lamports : b.lamports = a.lamports)

theorem Steady.same {a b : ChainAcct} (same : b = a) : Steady pid a b :=
  .lamports (l := a.lamports) same (Nat.le_refl _)

theorem Steady.balance {a b : ChainAcct} (size : a.data.size = 165) (only : OnlyBalance a b) : Steady pid a b :=
  .token size only.2.1 fun _ => only.2.2.2 108 (.inr (by decide))

variable {a b : ChainAcct}

theorem Steady.funded (steady : Steady pid a b) (program : pid ≠ splTokenProgId)
    (old : IsLiveSplMint a → a.lamports ≠ 0) (mint : IsLiveSplMint b) : b.lamports ≠ 0 := by
  cases steady with
  | record _ now =>
    rcases now with now | now
    · exact absurd (now.symm.trans mint.1) program
    · exact absurd (now.symm.trans mint.2.1) (by decide)
  | lamports same more =>
    subst same
    exact lamports_live (old mint) more
  | token was now _ => exact absurd ((now.trans was).symm.trans mint.2.1) (by decide)
  | mint only lamports =>
    rw [lamports]
    exact old ⟨only.1.symm.trans mint.1, only.2.1.symm.trans mint.2.1,
      (only.2.2.2 45 (.inr (by decide))).symm.trans mint.2.2⟩

theorem Steady.noFreeze (steady : Steady pid a b) (program : pid ≠ splTokenProgId) (none_ : NobodyCanFreeze a) :
    NobodyCanFreeze b := by
  cases steady with
  | record was _ => exact absurd (was.symm.trans none_.1) program
  | lamports same _ =>
    subst same
    exact none_
  | token was _ _ => exact absurd (was.symm.trans none_.2.1) (by decide)
  | mint only _ =>
    obtain ⟨owner, size, -, bytes⟩ := only
    refine ⟨owner.trans none_.1, size.trans none_.2.1, (bytes 45 (.inr (by decide))).trans none_.2.2.1, ?_⟩
    exact (byteArrayReadU32_eq_of_bytes fun i small => bytes _ (.inr (by omega))).trans none_.2.2.2

theorem Steady.state (steady : Steady pid a b) (program : pid ≠ splTokenProgId) {mint auth : Pubkey}
    (held : Held a mint auth) : b.splState = a.splState := by
  cases steady with
  | record was _ => exact absurd (was.symm.trans held.token.1) program
  | lamports same _ =>
    subst same
    rfl
  | token _ _ state => exact state held.noDelegate
  | mint only _ => exact only.2.2.2 108 (.inr (by decide))

/-- The reward was there, and its mint and escrow are the same. -/
theorem Thaw.steady (thaw : Thaw pid cfg c) (start : Before pid cfg m c)
    (each : ∀ k, Steady pid (c.acctOrEmpty k) (c'.acctOrEmpty k)) (back : IsReward c' pid cfg → IsReward c pid cfg)
    (kept : IsReward c pid cfg → SameReward (rewardAt c cfg) (rewardAt c' cfg)) : Thaw pid cfg c' := by
  refine ⟨fun k => (each k).funded start.program (thaw.minted k), fun reward notSol => ?_⟩
  have was := back reward
  have mint : (rewardAt c' cfg).targetMint = (rewardAt c cfg).targetMint := by rw [kept was]
  have escrow : (rewardAt c' cfg).targetEscrow = (rewardAt c cfg).targetEscrow := by rw [kept was]
  rw [mint] at notSol ⊢
  rw [escrow]
  obtain ⟨_, -, -, held⟩ := (start.funds was).accounts
  have old := thaw.escrow was notSol
  exact ⟨(each _).noFreeze start.program old.1, ((each _).state start.program held).trans old.2⟩

theorem init_thaw (d : Audit.InitReward.Call) (ok : d.ok) (start : Before d.pid cfg m d.c) (thaw : Thaw d.pid cfg d.c)
    (kept : IsReward d.c d.pid cfg → SameReward (rewardAt d.c cfg) (rewardAt d.committed cfg)) :
    Thaw d.pid cfg d.committed := by
  have allowed := InitReward.onlyIf d ok
  obtain ⟨bump, -, bytes⟩ := InitReward.configRecords d ok
  have new := init_record d ok bump bytes
  have own : (d.c.acctOrEmpty d.config.key).owner = d.pid := allowed.config.2.2.1
  have unchanged (k : Pubkey) (other : k ≠ d.config.key) : d.committed.acctOrEmpty k = d.c.acctOrEmpty k :=
    (InitReward.nothingElseChanges d ok).2.1 k fun h => other (List.mem_singleton.mp h)
  have each (k : Pubkey) : Steady d.pid (d.c.acctOrEmpty k) (d.committed.acctOrEmpty k) := by
    by_cases here : k = d.config.key
    · subst here
      exact .record own (.inl new.1.2.1)
    · exact .same (unchanged k here)
  by_cases mine : cfg = d.config.key
  case neg =>
    refine thaw.steady start each (fun reward => ?_) kept
    unfold IsReward at reward ⊢
    rwa [unchanged _ mine] at reward
  subst mine
  refine ⟨fun k => (each k).funded start.program (thaw.minted k), fun _ _ => ?_⟩
  have record : rewardAt d.committed d.config.key = Reward.Rec.Reward.readBytes ⟨(Audit.InitReward.record bump
      (Audit.InitReward.decimals d.quoteMint.old) d.core.key d.dex.key d.market.key d.quoteMint.key d.quoteVault.key
      d.targetMint.key d.targetEscrow.key d.epochSlots d.minBatch d.rate d.market.before.marketId
      d.minRate).toArray⟩ := by
    unfold rewardAt
    rw [new.2]
  have escrow : (rewardAt d.committed d.config.key).targetEscrow = d.targetEscrow.key := by
    rw [record]
    exact (record_fields ..).2.2.2.2.2
  have mint : (rewardAt d.committed d.config.key).targetMint = d.targetMint.key := by
    rw [record]
    exact (record_rest ..).2.1
  have foreign {k : Pubkey} (token : (d.c.acctOrEmpty k).owner = splTokenProgId) : k ≠ d.config.key := fun h =>
    start.program (own.symm.trans (h ▸ token))
  obtain ⟨-, ⟨owner, size, set⟩, none_, -⟩ := allowed.mints
  obtain ⟨-, token, -, -, -, -, -, state, -⟩ := allowed.vaults.2.2.2.1
  rw [escrow, mint, unchanged d.targetMint.key (foreign owner), unchanged d.targetEscrow.key (foreign token)]
  exact ⟨⟨owner, size, set, none_⟩, state⟩

theorem bid_thaw (d : Audit.SubmitBid.Call) (ok : d.ok) (start : Before d.pid cfg m d.c) (thaw : Thaw d.pid cfg d.c)
    (kept : IsReward d.c d.pid cfg → SameReward (rewardAt d.c cfg) (rewardAt d.committed cfg)) :
    Thaw d.pid cfg d.committed := by
  have allowed := SubmitBid.onlyIf.1 d ok
  have counts := SubmitBid.countsTheBid d ok
  have moved := SubmitBid.tokensArrive d ok
  have epochNow : IsRecord (d.committed.acctOrEmpty d.epoch.key) d.pid Rec.Epoch.size Rec.Epoch.marker := by
    rw [show d.committed.acctOrEmpty d.epoch.key = d.epoch.new from (d.after_survivor ok counts.2.2.2.2.2.1).symm]
    exact counts.2.2.2.2.2
  have receiptNow : IsRecord (d.committed.acctOrEmpty d.receipt.key) d.pid Rec.Bid.size Rec.Bid.marker := by
    rw [show d.committed.acctOrEmpty d.receipt.key = d.receipt.new from (d.after_survivor ok counts.2.2.1.1).symm]
    exact counts.2.2.1
  have receiptWas : (d.c.acctOrEmpty d.receipt.key).owner = d.pid := by
    rcases allowed.receipt with r | r
    · exact r.1.2.1
    · exact r.1.2.1
  have out : Outside d.pid d.c d.committed [d.epoch.key, d.receipt.key] :=
    outside start.books (bid_blank d ok) fun k free own => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
      exact bid_rest d ok start.program k own free.1 free.2
  refine thaw.steady start (fun k => ?_) (fun reward => (out.reward fun listed => ?_).1.mp reward) kept
  · by_cases isEpoch : k = d.epoch.key
    · exact isEpoch ▸ .record allowed.epoch.1.2.1 (.inl epochNow.2.1)
    by_cases isReceipt : k = d.receipt.key
    · exact isReceipt ▸ .record receiptWas (.inl receiptNow.2.1)
    by_cases isSource : k = d.source.key
    · subst isSource
      exact .token moved.source.2.1 moved.sourceBytes.2.1 fun free =>
        (moved.sourceByOwner free).2.2.2 108 (.inr (by decide))
    by_cases isEscrow : k = d.escrow.key
    · subst isEscrow
      exact .balance moved.destination.2.1 moved.destinationBytes
    refine .same (SubmitBid.nothingElseChanges d ok k fun listed => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with h | h | h | h
    · exact isEpoch h
    · exact isReceipt h
    · exact isSource h
    · exact isEscrow h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with h | h
    · exact absurd (one_kind (h ▸ reward : IsReward d.committed d.pid d.epoch.key) epochNow) (by decide)
    · exact absurd (one_kind (h ▸ reward : IsReward d.committed d.pid d.receipt.key) receiptNow) (by decide)

theorem settle_thaw (d : Audit.SettleEpoch.Call) (ok : d.ok) (start : Before d.pid cfg m d.c)
    (thaw : Thaw d.pid cfg d.c)
    (kept : IsReward d.c d.pid cfg → SameReward (rewardAt d.c cfg) (rewardAt d.committed cfg)) :
    Thaw d.pid cfg d.committed := by
  have allowed := SettleEpoch.onlyIf d ok
  have changes := SettleEpoch.nothingElseChanges d ok
  have settles := SettleEpoch.settlesTheEpoch d ok
  have configNow : IsReward d.committed d.pid d.config.key := by
    unfold IsReward
    rw [show d.committed.acctOrEmpty d.config.key = d.config.new from (d.after_survivor ok changes.2.2.1.1).symm]
    exact changes.2.2.1
  have epochNow : IsRecord (d.committed.acctOrEmpty d.epoch.key) d.pid Rec.Epoch.size Rec.Epoch.marker := by
    rw [show d.committed.acctOrEmpty d.epoch.key = d.epoch.new from (d.after_survivor ok settles.2.2.1).symm]
    exact settles.2.2
  have out : Outside d.pid d.c d.committed [d.config.key, d.epoch.key] :=
    outside start.books (settle_blank d ok) fun k free own => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
      exact settle_rest d ok start.program k own free.1 free.2
  refine thaw.steady start (fun k => ?_) (fun reward => ?_) kept
  · by_cases isConfig : k = d.config.key
    · exact isConfig ▸ .record allowed.config.1.2.1 (.inl configNow.2.1)
    by_cases isEpoch : k = d.epoch.key
    · exact isEpoch ▸ .record allowed.epoch.1.2.1 (.inl epochNow.2.1)
    by_cases bids : d.epoch.before.totalBids = 0
    · refine .same (changes.2.2.2 k fun listed => ?_)
      rw [ite_eq_left bids, List.append_nil] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      exact listed.elim isConfig isEpoch
    have burned := SettleEpoch.tokensAreBurned d ok bids
    by_cases isEscrow : k = d.escrow.key
    · subst isEscrow
      by_cases sol : d.sol
      · rw [ite_eq_left sol] at burned
        exact .token burned.source.2.1 burned.sourceBytes.2.1 fun free =>
          (burned.sourceByOwner free).2.2.2 108 (.inr (by decide))
      · rw [ite_eq_right sol] at burned
        have alive : (d.after.acctOrEmpty d.escrow.key).lamports ≠ 0 :=
          fun zero => allowed.escrow.1 (burned.lamports.1.symm.trans zero)
        rw [← after_eq d ok alive]
        exact .token burned.source.2.1 burned.sourceBytes.2.1 fun free =>
          (burned.sourceByOwner free).2.2.2 108 (.inr (by decide))
    by_cases isBurnTo : k = d.burnTo.key
    · subst isBurnTo
      by_cases sol : d.sol
      · obtain ⟨l, more, now⟩ := SettleEpoch.incinerator_kept d ok sol bids
        exact .lamports now more
      · rw [ite_eq_right sol] at burned
        have alive : (d.after.acctOrEmpty d.burnTo.key).lamports ≠ 0 :=
          fun zero => allowed.mintLive sol bids (burned.lamports.2.symm.trans zero)
        rw [← after_eq d ok alive]
        exact .mint burned.mintBytes burned.lamports.2
    refine .same (changes.2.2.2 k fun listed => ?_)
    rw [ite_eq_right bids] at listed
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with (h | h) | h | h
    · exact isConfig h
    · exact isEpoch h
    · exact isEscrow h
    · exact isBurnTo h
  · by_cases isConfig : cfg = d.config.key
    · exact isConfig ▸ allowed.config.1
    refine (out.reward fun listed => ?_).1.mp reward
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with h | h
    · exact isConfig h
    · exact absurd (one_kind (h ▸ reward : IsReward d.committed d.pid d.epoch.key) epochNow) (by decide)

theorem claim_thaw (d : Audit.ClaimQuote.Call) (ok : d.ok) (start : Before d.pid cfg m d.c)
    (thaw : Thaw d.pid cfg d.c)
    (kept : IsReward d.c d.pid cfg → SameReward (rewardAt d.c cfg) (rewardAt d.committed cfg)) :
    Thaw d.pid cfg d.committed := by
  have allowed := ClaimQuote.onlyIf.1 d ok
  have owes := ClaimQuote.owesLess d ok
  have closes := ClaimQuote.closesTheReceipt d ok
  have configNow : IsReward d.committed d.pid d.config.key := by
    unfold IsReward
    rw [show d.committed.acctOrEmpty d.config.key = d.config.new from (d.after_survivor ok owes.2.2.1).symm]
    exact owes.2.2
  have gone : (d.committed.acctOrEmpty d.receipt.key).data.size = 0 := closes.1.2.1
  have out : Outside d.pid d.c d.committed [d.config.key, d.receipt.key] :=
    outside start.books (claim_blank d ok) fun k free own => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
      exact claim_rest d ok start.program k own free.1 free.2
  refine thaw.steady start (fun k => ?_) (fun reward => ?_) kept
  · by_cases isConfig : k = d.config.key
    · exact isConfig ▸ .record allowed.config.2.1 (.inl configNow.2.1)
    by_cases isReceipt : k = d.receipt.key
    · exact isReceipt ▸ .record allowed.receipt.1.2.1 (.inr gone)
    by_cases isBidder : k = d.bidder.key
    · subst isBidder
      have more := closes.2.1
      have positive : d.receipt.old.lamports.toNat ≠ 0 := fun zero =>
        allowed.receipt.1.1 (UInt64.toNat_inj.mp zero)
      have alive : d.bidder.new.lamports ≠ 0 := fun zero => by
        rw [zero] at more
        change 0 = _ at more
        omega
      have now : d.committed.acctOrEmpty d.bidder.key = d.bidder.new := (d.after_survivor ok alive).symm
      refine .lamports (l := d.bidder.new.lamports) (now.trans closes.2.2) ?_
      change d.bidder.old.lamports.toNat ≤ _
      omega
    by_cases none_ : d.pay = 0
    · refine .same (ClaimQuote.nothingElseChanges d ok k fun listed => ?_)
      rw [ite_eq_left none_, List.append_nil] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with h | h | h
      · exact isConfig h
      · exact isReceipt h
      · exact isBidder h
    have moved := ClaimQuote.tokensArrive d ok none_
    by_cases isVault : k = d.vault.key
    · subst isVault
      exact .token moved.source.2.1 moved.sourceBytes.2.1 fun free =>
        (moved.sourceByOwner free).2.2.2 108 (.inr (by decide))
    by_cases isDest : k = d.bidderTok.key
    · subst isDest
      exact .balance moved.destination.2.1 moved.destinationBytes
    refine .same (ClaimQuote.nothingElseChanges d ok k fun listed => ?_)
    rw [ite_eq_right none_] at listed
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with (h | h | h) | h | h
    · exact isConfig h
    · exact isReceipt h
    · exact isBidder h
    · exact isVault h
    · exact isDest h
  · by_cases isConfig : cfg = d.config.key
    · exact isConfig ▸ allowed.config
    refine (out.reward fun listed => ?_).1.mp reward
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with h | h
    · exact isConfig h
    · have size := (h ▸ reward : IsReward d.committed d.pid d.receipt.key).2.2.1
      rw [gone] at size
      exact absurd size (by decide)

/-! ### `StartEpoch`, which calls the core -/

theorem start_thaw {dep : Deployment} (d : Audit.StartEpoch.Call) (ok : d.ok) (start : Before d.pid cfg m d.c)
    (inv : Inv d.pid d.c) (notSystem : d.pid ≠ systemProgId) (good : CalleeKeepsTokenRule dep d.c.rent d.cpi)
    (external : ∀ auth, IsAuthority d.c d.pid cfg auth →
      ExternalCannotSign dep.isOffCurve dep.isProgPda dep.userSigns auth ∧
        dep.isOffCurve auth ∧ dep.isProgPda auth)
    (alone : AuthorityAlone d.c d.pid cfg) (thaw : Thaw d.pid cfg d.c)
    (kept : IsReward d.c d.pid cfg → SameReward (rewardAt d.c cfg) (rewardAt d.committed cfg)) :
    Thaw d.pid cfg d.committed := by
  have allowed := StartEpoch.onlyIf.1 d ok
  have changes := StartEpoch.nothingElseChanges d ok
  have opened := StartEpoch.opensTheNextEpoch d ok
  obtain ⟨c₁, writes, wrote, named, done⟩ := start_called d ok inv good
  have mintedMid : MintsFunded c₁ := thaw.minted.wrote wrote start.program notSystem
  refine ⟨?_, fun reward notSol => ?_⟩
  · rcases done with same | ⟨made, -, ruled⟩
    · intro k
      rw [same k]
      exact mintedMid k
    · exact mintedMid.called ruled
  have epochNew : IsEpoch d.committed d.pid d.epoch.key := by
    unfold IsEpoch
    rw [show d.committed.acctOrEmpty d.epoch.key = d.epoch.new from (d.after_survivor ok opened.2.1).symm]
    exact opened.2
  have out : Outside d.pid d.c d.committed [d.config.key, d.epoch.key] :=
    outside start.books (start_blank d ok inv) fun k free own => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
      exact start_rest d ok inv k own free.1 free.2
  have was : IsReward d.c d.pid cfg := by
    by_cases isConfig : cfg = d.config.key
    · exact isConfig ▸ allowed.config.1
    refine (out.reward fun listed => ?_).1.mp reward
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with h | h
    · exact isConfig h
    · exact absurd (one_kind (h ▸ reward : IsReward d.committed d.pid d.epoch.key) epochNew) (by decide)
  have mint : (rewardAt d.committed cfg).targetMint = (rewardAt d.c cfg).targetMint := by rw [kept was]
  have escrow : (rewardAt d.committed cfg).targetEscrow = (rewardAt d.c cfg).targetEscrow := by rw [kept was]
  rw [mint] at notSol ⊢
  rw [escrow]
  obtain ⟨none_, thawed⟩ := thaw.escrow was notSol
  obtain ⟨auth, isAuth, -, held⟩ := (start.funds was).accounts
  have records (k : Pubkey) (token : (d.c.acctOrEmpty k).owner = splTokenProgId) :
      c₁.acctOrEmpty k = d.c.acctOrEmpty k := by
    refine wrote.others k fun listed => ?_
    obtain ⟨p, member, rfl⟩ := List.mem_map.mp listed
    rcases named p member with h | h
    · rw [h] at token
      exact start.program (allowed.config.1.2.1.symm.trans token)
    · rw [h] at token
      exact start.program (allowed.blank.2.1.symm.trans token)
  constructor
  · have mid := records _ none_.1
    rcases done with same | ⟨made, -, ⟨⟨_, -, rules⟩, -⟩⟩
    · rw [same, mid]
      exact none_
    · obtain ⟨_, is, keeps⟩ := (rules (rewardAt d.c cfg).targetMint).mint (mid.symm ▸ isMint none_)
      cases is
      rw [mid] at keeps
      exact ⟨keeps.still.1, keeps.still.2.1, keeps.still.2.2, keeps.noFreeze none_.2.2.2⟩
  by_cases mine : d.config.key = cfg
  · subst mine
    have accounts := allowed.accounts
    have sound := start.sound was
    rw [show rewardAt d.c d.config.key = d.config.before from rfl] at sound
    rw [changes.2.2.2.2 _ fun listed => ?_]
    · exact thawed
    rcases List.mem_append.mp listed with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact outside_keys held start.program allowed.config.1.2.1 h
      · exact outside_keys held start.program allowed.blank.2.1 h
    split at h
    · exact nomatch h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · exact sound.market (h.trans accounts.2.2.1)
    · exact allowed.notEscrow h.symm
    · exact sound.quoteVault (h.trans accounts.2.2.2.2.1)
  have notTheirs : d.authority.key ≠ auth := fun same =>
    mine (start.alone was _ _ allowed.config.1 (same ▸ allowed.authority) isAuth)
  obtain ⟨notSystem_, notIncinerator, noMultisig⟩ := alone was auth isAuth
  exact ((start_call (m := m) d ok inv start.program good notTheirs (external _ isAuth).1 (external _ isAuth).2
    ⟨notSystem_, notIncinerator⟩ noMultisig held).2 none_).trans thawed

/-! ### Every entry of a history -/

theorem step_thaw {dep : Deployment} (same : dep.entrypoint = Percolator.Reward.Handlers.dispatch)
    (notSystem : dep.progId ≠ systemProgId) (addresses : ProgramAddresses dep) {e : TxEntry}
    (money : MoneyStep dep cfg m c e c') (inv : Inv dep.progId c) (start : Before dep.progId cfg m c)
    (thaw : Thaw dep.progId cfg c)
    (kept : IsReward c dep.progId cfg → SameReward (rewardAt c cfg) (rewardAt c' cfg)) : Thaw dep.progId cfg c' := by
  obtain ⟨run, alone, -⟩ := money
  cases e with
  | ours ms sg ix calls =>
    suffices Inv dep.progId c → Before dep.progId cfg m c → AuthorityAlone c dep.progId cfg → Thaw dep.progId cfg c →
        (IsReward c dep.progId cfg → SameReward (rewardAt c cfg) (rewardAt c' cfg)) → Thaw dep.progId cfg c' from
      this inv start alone thaw kept
    clear inv start alone thaw kept
    refine ours_cases (P := fun c c' => Inv dep.progId c → Before dep.progId cfg m c →
      AuthorityAlone c dep.progId cfg → Thaw dep.progId cfg c →
      (IsReward c dep.progId cfg → SameReward (rewardAt c cfg) (rewardAt c' cfg)) → Thaw dep.progId cfg c')
      same run fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro d _ is ok _ start _ thaw kept
      rw [← is] at start thaw kept ⊢
      exact init_thaw d ok start thaw kept
    · intro d _ is sameChain good ok inv start alone thaw kept
      rw [← is] at inv start alone thaw kept ⊢
      refine start_thaw d ok start inv (is ▸ notSystem) (sameChain ▸ good.1) (fun auth h => ?_) alone thaw kept
      rw [is] at h
      exact ⟨not_external addresses h, (authority_alone addresses h).2.1, (authority_alone addresses h).1⟩
    · intro d _ is _ ok _ start _ thaw kept
      rw [← is] at start thaw kept ⊢
      exact bid_thaw d ok start thaw kept
    · intro d _ is ok _ start _ thaw kept
      rw [← is] at start thaw kept ⊢
      exact settle_thaw d ok start thaw kept
    · intro d _ is _ ok _ start _ thaw kept
      rw [← is] at start thaw kept ⊢
      exact claim_thaw d ok start thaw kept
  | other p =>
    have entry : EntryStep dep c (.other p) c' := run
    cases entry with
    | other notOurs rules _ =>
      refine ⟨thaw.minted.other rules, fun reward notSol => ?_⟩
      have calm : ∀ k, Calm dep.progId c c' k := fun k => by
        by_cases own : (c.acctOrEmpty k).owner = dep.progId
        case neg => exact calm_foreign own (other_blank notSystem notOurs rules)
        refine Only.calm ?_ (start.books.live k)
        cases get : c.accts k with
        | none =>
          simp only [Chain.acctOrEmpty, get] at own
          exact absurd own.symm notSystem
        | some a =>
          have before : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
          rw [before] at own
          obtain ⟨lamports, more, now⟩ := rules.ownerRule k a get fun h => notOurs (h.symm.trans own)
          refine ⟨lamports, before ▸ more, ?_⟩
          rw [before]
          simp only [Chain.acctOrEmpty, now]
      have out : Outside dep.progId c c' [] := ⟨fun k _ => calm k, start.books.live⟩
      have record := out.reward (k := cfg) List.not_mem_nil
      have was := record.1.mp reward
      rw [record.2 was] at notSol ⊢
      obtain ⟨none_, thawed⟩ := thaw.escrow was notSol
      refine ⟨other_mint rules none_, ?_⟩
      obtain ⟨auth, isAuth, -, held⟩ := (start.funds was).accounts
      cases get : c.accts (rewardAt c cfg).targetEscrow with
      | none =>
        have live := held.live
        simp only [Chain.acctOrEmpty, get] at live
        exact absurd rfl live
      | some a =>
        have before : c.acctOrEmpty (rewardAt c cfg).targetEscrow = a := by simp only [Chain.acctOrEmpty, get]
        rw [before] at held thawed
        by_cases token : p = splTokenProgId
        case neg =>
          obtain ⟨lamports, -, now⟩ := rules.ownerRule _ a get fun h => token (h.symm.trans held.token.1)
          rw [show c'.acctOrEmpty (rewardAt c cfg).targetEscrow = { a with lamports := lamports } by
            simp only [Chain.acctOrEmpty, now]]
          exact thawed
        obtain ⟨signers, valid, rule⟩ := rules.splTokenRule token
        obtain ⟨notSystem_, notIncinerator, noMultisig⟩ := alone was auth isAuth
        have ruled := (before ▸ rule (rewardAt c cfg).targetEscrow).account held.token
        have unsigned : ¬ Authorizes c.acctOrEmpty signers a.splOwner := fun authorized => by
          rw [held.owner] at authorized
          rcases authorized with member | multisig
          · exact valid auth member (not_external addresses isAuth)
          · exact noMultisig multisig
        have ours : a.splOwner ≠ systemProgId ∧ a.splOwner ≠ incineratorId :=
          held.owner.symm ▸ ⟨notSystem_, notIncinerator⟩
        cases after : c'.accts (rewardAt c cfg).targetEscrow with
        | none =>
          rw [after] at ruled
          rcases ruled with ⟨_, no, -⟩ | h | ⟨some_, -⟩ | ⟨some_, -⟩ | h | h
          · exact nomatch no
          · exact absurd h unsigned
          · exact absurd held.noDelegate some_
          · exact absurd held.noClose some_
          · exact absurd h ours.1
          · exact absurd h ours.2
        | some b =>
          rw [after] at ruled
          rw [show c'.acctOrEmpty (rewardAt c cfg).targetEscrow = b by simp only [Chain.acctOrEmpty, after]]
          exact (state_of_rule ruled unsigned ours held.noDelegate held.noClose (held.mint_ ▸ none_)).trans thawed

end Percolator.Reward.Proofs.History
