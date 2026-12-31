import LeanSVM.Verify.HandlerMeets
import Percolator.BufferPools.Audit.BufferPoolsForfeit
import Percolator.BufferPools.Proofs.ClosePromises
import Percolator.BufferPools.Proofs.ForfeitRun
import Percolator.BufferPools.Proofs.RequestPromises

/-!
# Percolator.BufferPools.Proofs.ForfeitPromises

Op 6: each promise of `Audit/BufferPoolsForfeit.lean`, on the deployed dispatcher.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.ForfeitPromises

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit
open Percolator Percolator.BufferPoolsModule Percolator.BufferPoolsModule.Rec Percolator.BufferPools.Abi
open Percolator.BufferPools.Audit
open Percolator.BufferPools.Proofs.ForfeitRun (ReadOk read_iff plan_iff moneyOf Alive forfeitEntry_eq
  forfeit_safe forfeit_bounded)

theorem row : ((6 : UInt8), CheckedDispatch.exactly BufferPoolsModule.Forfeit.count
    (Handler.entry forfeit LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument) ∈ rows :=
  forfeitEntry_eq ▸ .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

theorem sat_add (u v : UInt64) : (if u.toNat + v.toNat < 2 ^ 64 then u + v else 0xFFFFFFFFFFFFFFFF : UInt64).toNat =
    min (u.toNat + v.toNat) (2 ^ 64 - 1) := by
  split
  · next fit =>
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt fit]
    omega
  · next big =>
    change 2 ^ 64 - 1 = _
    exact (Nat.min_eq_right (by omega)).symm

theorem size_small (d : Forfeit) : d.mkt.old.data.size < 2 ^ 64 := by
  have := d.fits.2.1 (d.metas[3]'(Nat.lt_of_lt_of_le (by decide : 3 < 4) d.enough)) (List.getElem_mem _)
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this

theorem alive_iff (d : Forfeit) : Alive d.inputs ↔ IsMarketOf d.pool.before d.mkt := by
  have long : Percolator.Rec.Market.size ≤ UInt64.ofNat d.mkt.old.data.size ↔
      Percolator.Rec.Market.size.toNat ≤ d.mkt.old.data.size := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (size_small d)]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ => ⟨h1, long.mp h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, long.mpr h2⟩, ⟨h3, h4⟩, h5⟩⟩

theorem money_is (d : Forfeit) (there : IsMarketOf d.pool.before d.mkt) :
    (moneyOf d.inputs).toNat = moneyBehind d.pool.before d.mkt.before := by
  unfold moneyOf moneyBehind
  rw [ite_eq_left ((alive_iff d).mpr there)]
  change (if d.pool.before.poolKind = 0 then (if d.mkt.before.crossMarginBuffer.toNat +
      d.mkt.before.crossMarginLent.toNat < 2 ^ 64
    then d.mkt.before.crossMarginBuffer + d.mkt.before.crossMarginLent else 0xFFFFFFFFFFFFFFFF)
    else d.mkt.before.bankruptcyBuffer : UInt64).toNat = _
  by_cases kind : d.pool.before.poolKind = 0
  · rw [ite_eq_left kind, ite_eq_left kind]
    exact sat_add _ _
  · rw [ite_eq_right kind, ite_eq_right kind]

/-- What the handler calculates is the text's `worth`. -/
theorem worth_is (d : Forfeit) :
    d.receipt.before.shares.toNat * (moneyOf d.inputs).toNat / d.pool.before.totalShares.toNat = d.worth := by
  unfold Forfeit.worth
  by_cases there : IsMarketOf d.pool.before d.mkt
  · rw [ite_eq_left there, money_is d there]
  · rw [ite_eq_right there]
    unfold moneyOf
    rw [ite_eq_right (fun h => there ((alive_iff d).mp h))]
    exact Nat.zero_div _

def view (d : Forfeit) : ForfeitRead :=
  { shares := d.receipt.before.shares, total := d.pool.before.totalShares, money := moneyOf d.inputs }

theorem meets_iff (d : Forfeit) : (1 ≤ d.ix.size ∧ d.Meets (forfeit d.c.slot)) ↔ d.Allowed := by
  have specs : (∀ p ∈ (forfeit d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      (d.pool.writable ∧ IsRecord d.pool.old d.pid Pool.size Pool.marker) ∧
      (d.receipt.writable ∧ IsRecord d.receipt.old d.pid Receipt.size Receipt.marker) ∧ d.owner.signed := by
    spec_facts [forfeit, Receipt.account, Receipt.accountOf, Pool.account, Pool.accountOf]
    exact Iff.rfl
  have reads (v : ForfeitRead) : (forfeit d.c.slot).read.eval d.inputs = .ok v ↔ ReadOk d.inputs v := read_iff
  constructor
  · rintro ⟨_, count, distinct, sat, v, b, read, plan⟩
    obtain ⟨⟨writes, pool⟩, ⟨writable, record⟩, signed⟩ := specs.mp sat
    obtain ⟨h1, h2, h3, h4, h5, rfl⟩ := (reads v).mp read
    exact ⟨⟨count, distinct, signed, writable, writes, record, h1, h2, pool, h3⟩, h4, h5,
      (worth_is d).symm.trans ((plan_iff (slot := d.c.slot)).mp plan).2.1⟩
  · rintro ⟨⟨count, distinct, signed, writable, writes, record, h1, h2, pool, h3⟩, h4, h5, worth⟩
    have held := UInt64.le_iff_toNat_le.mp h5
    have some_ : d.pool.before.totalShares ≠ 0 := by
      intro none
      have pos := UInt64.lt_iff_toNat_lt.mp h4
      rw [none] at held
      exact absurd (Nat.lt_of_lt_of_le pos held) (Nat.lt_irrefl _)
    exact ⟨d.opcode.1, count, distinct, specs.mpr ⟨⟨writes, pool⟩, ⟨writable, record⟩, signed⟩, view d,
      d.pool.before.totalShares - d.receipt.before.shares, (reads _).mpr ⟨h1, h2, h3, h4, h5, rfl⟩,
      (plan_iff (slot := d.c.slot)).mpr ⟨some_, (worth_is d).trans worth, by
        rw [UInt64.toNat_sub_of_le _ _ h5]
        exact Nat.sub_add_cancel held⟩⟩

theorem succeeds_iff (d : Forfeit) : d.ok ↔ 1 ≤ d.ix.size ∧ d.Meets (forfeit d.c.slot) :=
  d.quiet_iff forfeit dispatch_rows row (forfeit_safe _) (forfeit_bounded _)
    (fun _ _ _ _ => rfl) (by decide : ∀ p ∈ (forfeit 0).distinct, p.1 ≠ p.2)

theorem only_and_always : Forfeit.OnlyAndAlwaysIfAllowed :=
  ⟨Attempt.exactlyOf (inner := Handler.entry forfeit LeanSVM.getClockSlot PErr.aliasedAccounts)
      (tooMany := Err.invalidArgument) fun d ok => d.row dispatch_rows row ok (by decide), fun d =>
    (d.quiet_iff forfeit dispatch_rows row (forfeit_safe _) (forfeit_bounded _) (fun _ _ _ _ => rfl) (fun p listed => by
      cases List.mem_singleton.mp listed
      decide)).trans (meets_iff d)⟩

/-- The fields of the receipt that a Forfeit writes. -/
def fields : List Receipt.Put :=
  [.shares 0, .minShares 0, .pendingWithdrawShares 0, .withdrawUnlockSlot 0, .exitCapPayout 0]

/-- What a Forfeit did: the new data of the two accounts, and nothing else. -/
theorem did (d : Forfeit) (ok : d.ok) : ∃ total : UInt64,
    total.toNat + d.receipt.before.shares.toNat = d.pool.before.totalShares.toNat ∧
    d.OnlyChanges [d.pool.key, d.receipt.key] ∧ d.pool.OnlyDataChanges ∧ d.receipt.OnlyDataChanges ∧
    d.pool.new = { d.pool.old with
      data := DslLifecycle.applyWordsBytes d.pool.old.data (Pool.set [.totalShares total]).words } ∧
    d.receipt.new = { d.receipt.old with
      data := DslLifecycle.applyWordsBytes d.receipt.old.data (Receipt.set fields).words } ∧ d.calls = [] := by
  have allowed := (only_and_always.2 d).mp ok
  obtain ⟨_, _, _, _, v, total, read, plan⟩ := (meets_iff d).mpr allowed
  obtain ⟨_, calls, wrote⟩ := d.quiet_did forfeit dispatch_rows row (forfeit_safe _) (forfeit_bounded _)
    (fun _ _ _ _ => rfl) ok
  replace wrote := wrote v total read plan
  obtain rfl := (read_iff.mp read).value
  obtain ⟨⟨_, _, _, _, _, record, _, _, pool, _⟩, _⟩ := allowed
  have first := d.newData ok wrote (i := BufferPoolsModule.Forfeit.pool) (List.mem_ofFn.mpr ⟨0, rfl⟩) List.not_mem_nil
    pool.1 Pool.readBytes
  have second := d.newData ok wrote (i := BufferPoolsModule.Forfeit.receipt) (List.mem_ofFn.mpr ⟨1, rfl⟩)
    List.not_mem_nil record.1 Receipt.readBytes
  rw [show afterWrites _ _ = _ from DslLifecycle.contract_words_apply_data ..] at first second
  refine ⟨total, ((plan_iff (slot := d.c.slot)).mp plan).2.2, d.onlyChanges wrote (fun p listed => ?_)
    (fun _ no => nomatch no),
    d.onlyData ok wrote (i := BufferPoolsModule.Forfeit.pool) (List.mem_ofFn.mpr ⟨0, rfl⟩) List.not_mem_nil pool.1 _,
    d.onlyData ok wrote (i := BufferPoolsModule.Forfeit.receipt) (List.mem_ofFn.mpr ⟨1,
        rfl⟩) List.not_mem_nil record.1 _,
    first, second, calls⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp listed
  match i with
  | 0 => exact .head _
  | 1 => exact .tail _ (.head _)

theorem receipt_is_empty : Forfeit.ReceiptIsEmpty := fun d ok => by
  obtain ⟨_, _, _, _, _, _, new, _⟩ := did d ok
  change Receipt.readBytes d.receipt.new.data = _
  rw [new]
  exact Receipt.readBytes_set _ _ (Nat.le_of_eq ((only_and_always.2 d).mp ok).1.2.2.2.2.2.1.2.2.1.symm)

theorem pool_has_fewer : Forfeit.PoolHasFewer := fun d ok => by
  obtain ⟨total, sum, _, _, _, new, _⟩ := did d ok
  have after : d.pool.after = { d.pool.before with totalShares := total } := by
    change Pool.readBytes d.pool.new.data = _
    rw [new]
    exact Pool.readBytes_set _ _ (Nat.le_of_eq ((only_and_always.2 d).mp ok).1.2.2.2.2.2.2.2.2.1.2.2.1.symm)
  rw [after]
  exact ⟨rfl, sum⟩

theorem nothing_else : Forfeit.NothingElse := fun d ok => by
  obtain ⟨_, _, only, first, second, pool, receipt, calls⟩ := did d ok
  obtain ⟨⟨_, _, _, _, _, r, _, _, p, _⟩, _⟩ := (only_and_always.2 d).mp ok
  refine ⟨only, first, second, ⟨?_, ?_, first.2.2.trans p.2.2.1, ?_⟩, ⟨?_, ?_, second.2.2.trans r.2.2.1, ?_⟩, calls⟩
  · rw [pool]
    exact p.1
  · rw [pool]
    exact p.2.1
  · rw [pool]
    exact Pool.set_marker _ _ (Nat.le_of_eq p.2.2.1.symm) p.2.2.2
  · rw [receipt]
    exact r.1
  · rw [receipt]
    exact r.2.1
  · rw [receipt]
    exact Receipt.set_marker _ _ (Nat.le_of_eq r.2.2.1.symm) r.2.2.2

theorem money_small (p : Pool) (m : Percolator.Rec.Market) : moneyBehind p m < 2 ^ 64 := by
  unfold moneyBehind
  have := m.bankruptcyBuffer.toNat_lt
  split
  all_goals omega

/-- In a live market all shares of the receipt together are worth less than one unit: their part of the money,
`shares * money / total`, is below 1. The money behind the pool is at most one unit for each share that is left. It
follows from 1 and 3. -/
theorem little_is_lost (d : Forfeit) (ok : d.ok) (lives : IsMarketOf d.pool.before d.mkt) :
    let money := moneyBehind d.pool.before d.mkt.before
    d.receipt.before.shares.toNat * money < d.pool.before.totalShares.toNat ∧
    money ≤ d.pool.after.totalShares.toNat := by
  intro money
  obtain ⟨_, some_, most, nothing⟩ := (only_and_always.2 d).mp ok
  have left := (pool_has_fewer d ok).2
  have some_ : 0 < d.receipt.before.shares.toNat := UInt64.lt_iff_toNat_lt.mp some_
  have most : d.receipt.before.shares.toNat ≤ d.pool.before.totalShares.toNat := UInt64.le_iff_toNat_le.mp most
  unfold Forfeit.worth at nothing
  rw [ite_eq_left lives] at nothing
  have less : d.receipt.before.shares.toNat * money < d.pool.before.totalShares.toNat :=
    (Nat.div_eq_zero_iff_lt (by omega)).mp nothing
  refine ⟨less, ?_⟩
  obtain ⟨n, is⟩ : ∃ n, d.receipt.before.shares.toNat = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos some_).symm⟩
  rw [is] at less left
  by_cases none_ : money = 0
  · omega
  · have : n * 1 ≤ n * money := Nat.mul_le_mul_left n (Nat.pos_of_ne_zero none_)
    rw [Nat.succ_mul] at less
    omega

/-- Whoever holds shares in a pool with a waiting time can do exactly one of two things with all of them: request them,
or forfeit them. `f` and `r` are two well formed attempts by the same owner, on the same accounts, at the same moment.
No request is open. It follows from the first sentences of `Request` and `Forfeit`. -/
theorem request_or_forfeit : ∀ (f : Forfeit) (r : Request),
    (r.c, r.pid, r.pool.key, r.receipt.key, r.owner.key, r.mkt.key) =
      (f.c, f.pid, f.pool.key, f.receipt.key, f.owner.key, f.mkt.key) → f.WellFormed → r.WellFormed →
    r.amount = r.receipt.before.shares → 0 < r.amount → r.amount ≤ r.pool.before.totalShares →
    r.receipt.before.pendingWithdrawShares = 0 → r.pool.before.withdrawDelaySlots ≠ 0 →
    r.c.slot.toNat + r.pool.before.withdrawDelaySlots.toNat < 2 ^ 64 → (r.ok ↔ ¬ f.ok) := by
  intro f r same wf wr all pos held none waits room
  simp only [Prod.mk.injEq] at same
  obtain ⟨c, pid, pool, receipt, owner, mkt⟩ := same
  have poolOld : r.pool.old = f.pool.old := by
    change r.c.acctOrEmpty r.pool.key = f.c.acctOrEmpty f.pool.key
    rw [c, pool]
  have receiptOld : r.receipt.old = f.receipt.old := by
    change r.c.acctOrEmpty r.receipt.key = f.c.acctOrEmpty f.receipt.key
    rw [c, receipt]
  have mktOld : r.mkt.old = f.mkt.old := by
    change r.c.acctOrEmpty r.mkt.key = f.c.acctOrEmpty f.mkt.key
    rw [c, mkt]
  have p : r.pool.before = f.pool.before := by
    change Pool.readBytes r.pool.old.data = Pool.readBytes f.pool.old.data
    rw [poolOld]
  have q : r.receipt.before = f.receipt.before := by
    change Receipt.readBytes r.receipt.old.data = Receipt.readBytes f.receipt.old.data
    rw [receiptOld]
  have m : r.mkt.before = f.mkt.before := by
    change Percolator.Rec.Market.readBytes r.mkt.old.data = Percolator.Rec.Market.readBytes f.mkt.old.data
    rw [mktOld]
  have market : IsMarketOf r.pool.before r.mkt ↔ IsMarketOf f.pool.before f.mkt := by
    unfold IsMarketOf
    rw [mktOld, p, m]
  have le := UInt64.le_iff_toNat_le.mp held
  have some_ : r.pool.before.totalShares ≠ 0 := fun zero => by
    rw [zero] at le
    exact absurd (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp pos) le) (Nat.lt_irrefl _)
  have small : r.worth < 2 ^ 64 := by
    refine Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul ?_) (money_small r.pool.before r.mkt.before)
    exact Nat.mul_le_mul_right _ le
  have worth : IsMarketOf f.pool.before f.mkt → f.worth = r.worth := fun there => by
    unfold Forfeit.worth Request.worth
    rw [ite_eq_left there, all, p, q, m]
  rw [RequestPromises.only_and_always.2, only_and_always.2]
  constructor
  · rintro ⟨_, there, _, _, _, positive, _⟩ ⟨_, _, _, zero⟩
    rw [worth (market.mp there)] at zero
    exact absurd zero (Nat.pos_iff_ne_zero.mp positive)
  · intro no
    have rich : f.worth ≠ 0 := fun zero => no ⟨wf, q ▸ all ▸ pos, by
      rw [← p, ← q, ← all]
      exact held, zero⟩
    have there : IsMarketOf f.pool.before f.mkt := Classical.byContradiction fun gone => rich (by
      unfold Forfeit.worth
      rw [ite_eq_right gone])
    exact ⟨wr, market.mpr there, pos, UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq (congrArg UInt64.toNat all)), some_,
      Nat.pos_of_ne_zero (worth there ▸ rich), waits, none, small, room⟩

end Percolator.BufferPools.Proofs.ForfeitPromises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.ForfeitPromises."
