import LeanSVM.Verify.MemBytes
import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Proofs.Program
import Percolator.BufferPools.Proofs.WithdrawPromises

/-!
# Percolator.BufferPools.Proofs.WithdrawArrives

Op 2 and Op 8 `Withdraw`: sentence 7 of `Audit/BufferPoolsWithdraw.lean`. The call ran one instruction of Percolator
Core, and Core's own promises (`Core/Audit/PotPayout.lean`) say what that instruction did.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.WithdrawArrives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.BufferPoolsModule Percolator.BufferPoolsModule.Rec Percolator.BufferPools.Audit
open Percolator.Core.Audit (marketAt MarketOf VaultCovers owedBy owedByAll tokens)
open Percolator.Core.Audit.PotPayout (Pot)
open WithdrawAllowed WithdrawPromises

/-! ### Two chains that hold the same -/

/-- The same owner, lamports and data. -/
def Same (a b : ChainAcct) : Prop := a.owner = b.owner ∧ a.lamports = b.lamports ∧ a.data = b.data

theorem same_of {a b : ChainAcct} (h : CpiAccountSnapshot.of a = CpiAccountSnapshot.of b) : Same a b := by
  have owner := congrArg (·.owner) h
  have lamports := congrArg (·.lamports) h
  have bytes := congrArg (·.data) h
  simp only [CpiAccountSnapshot.of] at owner lamports bytes
  exact ⟨pubkeyToBytes_injective owner, lamports, ByteArray.ext (Array.toList_inj.mp bytes)⟩

theorem transferred_same {c c' e e' : Chain} {mint src dst auth : Pubkey} {amount : UInt64}
    (src₀ : Same (e.acctOrEmpty src) (c.acctOrEmpty src)) (dst₀ : Same (e.acctOrEmpty dst) (c.acctOrEmpty dst))
    (src₁ : Same (e'.acctOrEmpty src) (c'.acctOrEmpty src)) (dst₁ : Same (e'.acctOrEmpty dst) (c'.acctOrEmpty dst))
    (moved : Transferred c c' mint src dst auth amount) : Transferred e e' mint src dst auth amount := by
  obtain ⟨a, b, m, l, r, sb, so, db, w, u⟩ := moved
  constructor
  all_goals
    simp only [IsTokenAccount, OnlyBalance, OnlyBytes, ChainAcct.splAmount, ChainAcct.splMint, ChainAcct.splOwner,
      ChainAcct.splDelegateOpt, ChainAcct.splDelegateKey, ChainAcct.splAllowance, ChainAcct.splIsNative, src₀.1,
      src₀.2.1, src₀.2.2, dst₀.1, dst₀.2.1, dst₀.2.2, src₁.1, src₁.2.1, src₁.2.2, dst₁.1, dst₁.2.1, dst₁.2.2] at *
    assumption

/-! ### What Core does -/

theorem askedIs {ix : ByteArray} {op : UInt8} {v : UInt64} (data : ix.data.toList = op :: u64ToLeBytes v) :
    byteArrayReadU64 ix 1 = v ∧ 0 < ix.size ∧ byteArrayRead ix 0 = op := by
  obtain rfl : ix = ⟨(op :: u64ToLeBytes v).toArray⟩ := by
    apply ByteArray.ext
    rw [← data, Array.toArray_toList]
  refine ⟨LeanSVM.Verify.MemBytes.byteArrayReadU64_of_word fun k hk => ?_, Nat.succ_pos _, rfl⟩
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

/-- One instruction of Core with the accounts and data of the payout. -/
theorem corePays (kind : PoolKind) {core dex market pool dest mint vault token : Pubkey} {amount : UInt64}
    {c c' : Chain} (ran : CalleeRan core Percolator.Core.program ((potOf kind).op :: u64ToLeBytes amount)
      [(dex, false, false), (market, true, false), (pool, false, true), (dest, true, false), (mint, false, false),
        (vault, true, false), (token, false, false)] c c') :
    Transferred c c' mint vault dest vault amount ∧ MarketOf c core dex market ∧
    amount ≤ (potOf kind).held (marketAt c market) ∧
    c'.acctOrEmpty market = { c.acctOrEmpty market with data := (c'.acctOrEmpty market).data } ∧
    (c'.acctOrEmpty market).data.size = (c.acctOrEmpty market).data.size ∧
    byteArrayReadU32 (c'.acctOrEmpty market).data 0 = Percolator.Rec.Market.marker ∧
    marketAt c' market = (potOf kind).take (marketAt c market) amount := by
  obtain ⟨inner, linked, returns, signers, ix, post, policy, unlinked, data, -, bounds, run, accepted, rfl⟩ := ran
  obtain ⟨amountIs, long, byte⟩ := askedIs data
  let d : Percolator.Core.Audit.PotPayout.Call (potOf kind) :=
    ⟨c, core, signers, ix, metasOf [(dex, false, false), (market, true, false), (pool, false, true),
        (dest, true, false), (mint, false, false), (vault, true, false), (token, false, false)],
      inner, linked, returns, (by decide : 7 ≤ 7), bounds, ⟨long, byte⟩, policy, unlinked⟩
  have entry : Percolator.Core.program ACC_MEM_LO d.start = .ok () post := run
  have ok : d.ok := ⟨post, entry, accepted⟩
  have committed : d.committed = commitIx c d.metas signers post := by
    unfold Attempt.committed
    rw [d.result_of_run entry accepted]
  have paid := Percolator.Core.Audit.PotPayout.tokensArrive _ d ok
  obtain ⟨_, _, _, _, _, _, _, record, dexIs, _, _, _, _, mintIs, _, _, _, _, enough, -, -⟩ :=
    Percolator.Core.Audit.PotPayout.allowedOfOk _ d ok
  obtain ⟨took, ⟨live, only, size⟩, _, _, _, mark⟩ :=
    Percolator.Core.Audit.PotPayout.onlyThisPotPays _ d ok
  have stays : (d.after.acctOrEmpty market).lamports ≠ 0 := by
    intro none
    exact live ((congrArg (·.lamports) only).symm.trans none)
  have same : d.after.acctOrEmpty market = d.committed.acctOrEmpty market := d.after_survivor ok stays
  have new : d.mkt.new = d.committed.acctOrEmpty market := same
  have amountOf : d.amount = amount := by
    cases kind
    all_goals exact amountIs
  have mintOf : d.mint.key = mint := by
    cases kind
    all_goals rfl
  have vaultOf : d.vault.key = vault := by
    cases kind
    all_goals rfl
  have destOf : d.dest.key = dest := by
    cases kind
    all_goals rfl
  rw [amountOf] at paid enough took
  rw [← mintIs, mintOf, vaultOf, destOf] at paid
  rw [new] at only size mark
  rw [← committed]
  refine ⟨paid, ⟨record.2.1, record.2.2.1, record.2.2.2, dexIs⟩, enough, only, size, mark, ?_⟩
  refine Eq.trans ?_ took
  change Percolator.Rec.Market.readBytes (d.committed.acctOrEmpty market).data = Percolator.Rec.Market.readBytes _
  rw [new]

/-! ### The call -/

theorem linkedRun {kind : PoolKind} (d : Audit.Withdraw kind) (ok : d.ok) :
    RanLinked d.linked d.cpi (Handler.signedEntry (withdrawGate kind) (declared d) (withdrawCpi kind)
      (dupErr := PErr.aliasedAccounts)) d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  have count : d.metas.length = 10 := (did d ok).1.1.1
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [Attempt.result_of_run _ run accepted]
  rw [d.at_start (Attempt.Routes.of_rows dispatch_rows (row kind))] at run
  exact ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked,
    (CheckedDispatch.exactly_ok (st := d.start) d.fits rfl run (by decide)).2, committed, calls.symm⟩

/-- The accounts that Core may write to hold afterwards what one instruction of Core left there, and before it what they
held before the withdrawal. -/
theorem coreRan {kind : PoolKind} (d : Audit.Withdraw kind) (ok : d.ok) (deployed : d.CoreIsDeployed) :
    ∃ c₀ after, CalleeRan d.core.key Percolator.Core.program d.request d.asked c₀ after ∧
      ∀ k ∈ [d.mkt.key, d.dest.key, d.vault.key], Same (d.c.acctOrEmpty k) (c₀.acctOrEmpty k) ∧
        ((after.acctOrEmpty k).data.size = (c₀.acctOrEmpty k).data.size → (c₀.acctOrEmpty k).data.size ≤ 1024 →
          Same (d.committed.acctOrEmpty k) (after.acctOrEmpty k)) := by
  obtain ⟨may, _⟩ := did d ok
  obtain ⟨count, distinct, _, v, new, read, computed⟩ := ((allowed_iff d).mpr may).1
  obtain rfl : view d = v := ((reads_iff d v).mp read).2.2.2.2.2.2.2.2.2.2.2
  obtain rfl : outOf (view d) = new := ((computed_iff d _ new).mp computed).2
  have all := Handler.accepted_signed_all (declared d) (call := withdrawCpi kind) (safe kind _) (bounded kind _)
    (sized kind) rfl d.fits (linkedRun d ok) d.enough read computed rfl deployed.1 (room := room kind)
  dsimp only at all
  rw [data_eq] at all
  obtain ⟨c₁, c₀, after, wrote, same, -, run, holds⟩ := all.ran deployed
  refine ⟨c₀, after, run, fun k member => ?_⟩
  have different (i j : Fin 10) (other : i ≠ j) : d.key i ≠ d.key j := d.apart_of_distinct count distinct other
  have untouched : c₁.acctOrEmpty k = d.c.acctOrEmpty k := by
    refine wrote.others _ fun written => ?_
    change k ∈ [d.key 0, d.key 1] at written
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member written
    rcases member with rfl | rfl | rfl
    all_goals
      rcases written with is | is
      all_goals exact different _ _ (by decide) is
  have writable : (k, true, false) ∈ d.asked := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals simp [Audit.Withdraw.asked]
  have start := same_of (same _ writable)
  rw [untouched] at start
  have size : (c₀.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size := congrArg ByteArray.size start.2.2
  refine ⟨⟨start.1.symm, start.2.1.symm, start.2.2.symm⟩, fun unresized small => same_of (holds k false writable ?_ ?_)⟩
  · rw [untouched, unresized, size]
  · rw [untouched, ← size]
    exact Nat.le_trans small (by decide)

/-- The market is still there afterwards, and still belongs to the same dex. -/
theorem marketStays {kind : PoolKind} (d : Audit.Withdraw kind) (ok : d.ok) (deployed : d.CoreIsDeployed) :
    MarketOf d.committed d.core.key d.dex.key d.mkt.key := by
  obtain ⟨c₀, after, run, holds⟩ := coreRan d ok deployed
  have request : d.request = (potOf kind).op :: u64ToLeBytes (UInt64.ofNat d.payout) := by
    cases kind
    all_goals rfl
  rw [request] at run
  obtain ⟨-, market, -, only, size, mark, took⟩ := corePays kind run
  have new := (holds d.mkt.key (.head _)).2 size (by
    rw [market.2.1]
    decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [new.1, congrArg (·.owner) only]
    exact market.1
  · rw [new.2.2, size]
    exact market.2.1
  · rw [new.2.2]
    exact mark
  · unfold marketAt at took ⊢
    rw [new.2.2, took]
    cases kind
    all_goals exact market.2.2.2

theorem payoutArrives : Withdraw.ThePayoutArrives := fun {kind} d ok deployed => by
  obtain ⟨may, made⟩ := did d ok
  obtain ⟨⟨count, _, distinct, _, _, _, _, _, _, _, mint, _, other, _⟩, _⟩ := may
  obtain ⟨c₀, after, run, holds⟩ := coreRan d ok deployed
  have request : d.request = (potOf kind).op :: u64ToLeBytes (UInt64.ofNat d.payout) := by
    cases kind
    all_goals rfl
  rw [request] at run
  obtain ⟨paid, market, enough, only, size, mark, took⟩ := corePays kind run
  have mktIs := holds d.mkt.key (.head _)
  have destIs := holds d.dest.key (.tail _ (.head _))
  have vaultIs := holds d.vault.key (.tail _ (.tail _ (.head _)))
  have mktNew := mktIs.2 size (by
    rw [market.2.1]
    decide)
  have destNew := destIs.2 paid.destinationBytes.2.1 (by
    rw [paid.destination.2.1]
    decide)
  have vaultNew := vaultIs.2 paid.sourceBytes.2.1 (by
    rw [paid.source.2.1]
    decide)
  have moved := transferred_same vaultIs.1 destIs.1 vaultNew destNew paid
  have le : d.payout ≤ d.cash := (othersDoNotLose d ok).1
  have pays : (UInt64.ofNat d.payout).toNat = d.payout := by
    refine DepositAllowed.nat (Nat.lt_of_le_of_lt le ?_)
    unfold Audit.Withdraw.cash cashIn
    cases kind
    all_goals exact UInt64.toNat_lt _
  have before : marketAt c₀ d.mkt.key = marketAt d.c d.mkt.key := by
    unfold marketAt
    rw [mktIs.1.2.2]
  have now : marketAt d.committed d.mkt.key =
      (potOf kind).take (marketAt d.c d.mkt.key) (UInt64.ofNat d.payout) := by
    rw [← before, ← took]
    unfold marketAt
    rw [mktNew.2.2]
  rw [before] at enough
  have marketOld : MarketOf d.c d.core.key d.dex.key d.mkt.key := by
    obtain ⟨a, b, m, x⟩ := market
    rw [before] at x
    rw [← mktIs.1.1] at a
    rw [← mktIs.1.2.2] at b m
    exact ⟨a, b, m, x⟩
  have marketNew : MarketOf d.committed d.core.key d.dex.key d.mkt.key := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mktNew.1, congrArg (·.owner) only]
      exact market.1
    · rw [mktNew.2.2, size]
      exact market.2.1
    · rw [mktNew.2.2]
      exact mark
    · rw [now]
      cases kind
      all_goals exact marketOld.2.2.2
  have cashNow : cashIn kind (marketAt d.committed d.mkt.key) + d.payout = d.cash := by
    rw [now]
    have less := UInt64.toNat_sub_of_le _ _ enough
    rw [pays] at less
    have le' : d.payout ≤ cashIn kind (marketAt d.c d.mkt.key) := le
    change _ = cashIn kind (marketAt d.c d.mkt.key)
    cases kind
    all_goals exact (congrArg (· + d.payout) less).trans (Nat.sub_add_cancel le')
  have rest : OnlyCashChanges kind (marketAt d.c d.mkt.key) (marketAt d.committed d.mkt.key) := by
    rw [now]
    cases kind
    all_goals rfl
  refine ⟨mint ▸ moved, cashNow, rest, Percolator.Core.Proofs.Booked.balanced_keeps (mine := [d.mkt.key]) (by simp)
    ⟨?_, fun k out => ?_⟩⟩
  · have mine : owedBy d.committed d.core.key d.dex.key d.mkt.key + d.payout =
        owedBy d.c d.core.key d.dex.key d.mkt.key := by
      rw [Percolator.Core.Proofs.Booked.owedBy_market marketNew, Percolator.Core.Proofs.Booked.owedBy_market marketOld,
        ite_eq_left rfl, ite_eq_left rfl]
      change _ + _ = cashIn kind (marketAt d.c d.mkt.key) at cashNow
      rw [now] at cashNow ⊢
      cases kind
      all_goals
        simp only [cashIn, potOf, Pot.take] at cashNow ⊢
        omega
    have vaultTokens : tokens d.committed d.vault.key + d.payout = tokens d.c d.vault.key := by
      have left := moved.left
      rw [pays] at left
      rw [Percolator.Core.Proofs.Booked.tokens_eq (.inl (moved.sourceBytes.1.trans moved.source.1)),
        Percolator.Core.Proofs.Booked.tokens_eq (.inl moved.source.1)]
      exact left
    simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  · have sized {c : Chain} (long : (c.acctOrEmpty k).data.size = 165) :
        owedBy c d.core.key d.dex.key k = 0 :=
      Percolator.Core.Proofs.Booked.owedBy_size (by rw [long]; decide) (by rw [long]; decide)
    have foreign {c : Chain} (own : (c.acctOrEmpty k).owner = d.pid) : owedBy c d.core.key d.dex.key k = 0 :=
      Percolator.Core.Proofs.Booked.owedBy_owner (own ▸ other.symm)
    have ours {R : Type} (a : AttemptAccount R) (old : a.old = d.c.acctOrEmpty k)
        (new : a.new = d.after.acctOrEmpty k) (data : a.OnlyDataChanges) (own : a.old.owner = d.pid) :
        owedBy d.committed d.core.key d.dex.key k = owedBy d.c d.core.key d.dex.key k := by
      obtain ⟨live, onlyData, _⟩ := data
      have stays : (d.after.acctOrEmpty k).lamports ≠ 0 := by
        rw [← new, onlyData]
        exact live
      have kept := d.after_survivor ok stays
      have after : (d.committed.acctOrEmpty k).owner = d.pid := by
        rw [← kept, ← new, onlyData]
        exact own
      rw [foreign after, foreign (old ▸ own)]
    by_cases v : k = d.vault.key
    · subst v
      rw [sized moved.source.2.1, sized (moved.sourceBytes.2.1.trans moved.source.2.1)]
    by_cases t : k = d.dest.key
    · subst t
      rw [sized moved.destination.2.1, sized (moved.destinationBytes.2.1.trans moved.destination.2.1)]
    by_cases p : k = d.pool.key
    · subst p
      obtain ⟨_, _, data, record⟩ := poolHasFewer d ok
      exact ours d.pool rfl rfl data ((congrArg (·.owner) data.2.1).symm.trans record.2.1)
    by_cases q : k = d.receipt.key
    · subst q
      obtain ⟨_, data, record, _⟩ := receiptHasFewer d ok
      exact ours d.receipt rfl rfl data ((congrArg (·.owner) data.2.1).symm.trans record.2.1)
    refine Percolator.Core.Proofs.Booked.owedBy_same (made.wrote.others k ?_ ?_)
    · change k ∉ [d.pool.key, d.receipt.key]
      simp [p, q]
    · change k ∉ [d.mkt.key, d.dest.key, d.vault.key]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at out
      simp [out, t, v]

end Percolator.BufferPools.Proofs.WithdrawArrives

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.WithdrawArrives."
