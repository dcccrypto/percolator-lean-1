import Percolator.BufferPools.Audit.ShareValue
import Percolator.BufferPools.Proofs.WithdrawArrives

/-!
# Percolator.BufferPools.Proofs.ShareRun

Sentences 8 and 9 of the page `ShareValue`: withdrawals one after the other. By one withdrawal the cash for each share
of those who stay does not fall (`Kept`), so a later one gets no less. Without a waiting time it grows by rounding only.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.ShareRun
open LeanSVM LeanSVM.Verify Percolator
open Percolator.BufferPoolsModule (PoolKind)
open Percolator.BufferPoolsModule.Rec (Pool Receipt)
open Percolator.BufferPools.Audit Percolator.BufferPools.Audit.ShareValue
open Percolator.Core.Audit (marketAt)

/-! ### Arithmetic -/

/-- Rates `a / b ≤ c / d ≤ e / f`, written without division. -/
theorem cross_trans {a b c d e f : Nat} (first : a * d ≤ c * b) (second : c * f ≤ e * d) (zero : d = 0 → f = 0) :
    a * f ≤ e * b := by
  by_cases z : d = 0
  · simp [zero z]
  refine Nat.le_of_mul_le_mul_right (c := d) ?_ (Nat.pos_of_ne_zero z)
  calc a * f * d = a * d * f := by ac_rfl
    _ ≤ c * b * f := Nat.mul_le_mul_right _ first
    _ = c * f * b := by ac_rfl
    _ ≤ e * d * b := Nat.mul_le_mul_right _ second
    _ = e * b * d := by ac_rfl

/-- A share of a higher rate is not smaller, also rounded down. -/
theorem part_le {s a b c d : Nat} (rate : a * d ≤ c * b) (hb : 0 < b) (hd : 0 < d) : s * a / b ≤ s * c / d := by
  rw [Nat.le_div_iff_mul_le hd]
  refine Nat.le_of_mul_le_mul_right (c := b) ?_ hb
  calc s * a / b * d * b = s * a / b * b * d := by ac_rfl
    _ ≤ s * a * d := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = s * (a * d) := by ac_rfl
    _ ≤ s * (c * b) := Nat.mul_le_mul_left _ rate
    _ = s * c * b := by ac_rfl

/-- The limit for each requested share does not fall when `s` of `r` shares are paid with their part of the limit,
rounded down. -/
theorem limit_le (l r s : Nat) : l * (r - s) ≤ (l - s * l / r) * r := by
  have rounded : s * l / r * r ≤ s * l := Nat.div_mul_le_self _ _
  rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm l s]
  exact Nat.sub_le_sub_left rounded _

/-! ### What a run keeps -/

def totalOf (c : Chain) (pool : Pubkey) : Nat := (poolAt c pool).totalShares.toNat
/-- The cash in the market of the pool, as the pool named it at `c₀`. -/
def cashOf (kind : PoolKind) (c₀ c : Chain) (pool : Pubkey) : Nat := cashIn kind (marketAt c (poolAt c₀ pool).market)

/-- The account `k` is this program's and starts like a receipt. (`IsReceipt` without what it says about lamports and
size, which a run neither needs nor keeps track of.) -/
def OurReceipt (c : Chain) (pid k : Pubkey) : Prop :=
  (c.acctOrEmpty k).owner = pid ∧ byteArrayReadU32 (c.acctOrEmpty k).data 0 = Receipt.marker

/-- What the chain `c` keeps of the chain `c₀` at the start of a run. -/
structure Kept (kind : PoolKind) (pid pool : Pubkey) (c₀ c : Chain) : Prop where
  /-- Of the pool only the number of shares changes, and it does not grow. -/
  rules : poolAt c pool = { poolAt c₀ pool with totalShares := (poolAt c pool).totalShares }
  total : totalOf c pool ≤ totalOf c₀ pool
  /-- The cash for each share does not fall. -/
  ratio : cashOf kind c₀ c₀ pool * totalOf c pool ≤ cashOf kind c₀ c pool * totalOf c₀ pool
  /-- No receipt is new, and the limit for each requested share does not fall. This is for every receipt, also of
  those who have not come yet: the next withdrawal may be anybody's. -/
  receipts : ∀ k, OurReceipt c pid k → OurReceipt c₀ pid k ∧
    (receiptAt c k).pendingWithdrawShares.toNat ≤ (receiptAt c₀ k).pendingWithdrawShares.toNat ∧
    (receiptAt c₀ k).exitCapPayout.toNat * (receiptAt c k).pendingWithdrawShares.toNat ≤
      (receiptAt c k).exitCapPayout.toNat * (receiptAt c₀ k).pendingWithdrawShares.toNat

theorem kept_start (kind : PoolKind) (pid pool : Pubkey) (c : Chain) : Kept kind pid pool c c :=
  ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ is => ⟨is, Nat.le_refl _, Nat.le_refl _⟩⟩

/-- What one call leaves of the pool and of the cash. -/
theorem facts {kind : PoolKind} {pid pool : Pubkey} {c₀ : Chain} (d : Withdraw kind)
    (here : d.pool.key = pool) (ok : d.ok) (deployed : d.CoreIsDeployed) (kept : Kept kind pid pool c₀ d.c) :
    d.shares ≤ totalOf d.c pool ∧ 0 < d.shares ∧
    d.shares ≤ d.receipt.before.shares.toNat ∧
    d.cash = cashOf kind c₀ d.c pool ∧
    totalOf d.committed pool + d.shares = totalOf d.c pool ∧
    poolAt d.committed pool = { poolAt c₀ pool with totalShares := (poolAt d.committed pool).totalShares } ∧
    cashOf kind c₀ d.committed pool + d.payout = d.cash := by
  have may := (WithdrawPromises.onlyAndAlways.2 d).1 ok
  obtain ⟨formed, lives, due, _⟩ := may
  have sameMarket : (poolAt d.c pool).market = (poolAt c₀ pool).market := by rw [kept.rules]
  have poolBefore : d.pool.before = poolAt d.c pool := by rw [← here]; rfl
  have mktKey : d.mkt.key = (poolAt c₀ pool).market := by
    rw [← sameMarket, ← poolBefore]; exact formed.2.2.2.2.2.2.2.2.1.symm
  have cash : d.cash = cashOf kind c₀ d.c pool := by
    unfold cashOf; rw [← mktKey]; rfl
  have total : d.total = totalOf d.c pool := by unfold totalOf; rw [← poolBefore]; rfl
  have fewer := WithdrawPromises.poolHasFewer d ok
  have recs := WithdrawPromises.records d ok
  have live : d.pool.new.lamports ≠ 0 := fewer.2.2.2.1
  have surv : d.pool.new = d.pool.committed := d.after_survivor ok live
  have poolAfter : poolAt d.committed pool = d.pool.after := by
    rw [← here]
    change Pool.readBytes d.pool.committed.data = Pool.readBytes d.pool.new.data
    rw [surv]
  have arrives := WithdrawArrives.payoutArrives d ok deployed
  refine ⟨total ▸ Nat.le_trans due.2.1 due.2.2.1, due.1, due.2.1, cash, ?_, ?_, ?_⟩
  · unfold totalOf at total ⊢; rw [poolAfter, ← total]; exact fewer.2.1
  · rw [poolAfter, fewer.1]
    rw [poolBefore, kept.rules]
  · unfold cashOf; rw [← mktKey]; exact arrives.2.1

/-- One withdrawal keeps all of this, and gets at least its part at the start. -/
theorem one_withdrawal {kind : PoolKind} {pid pool : Pubkey} {c₀ : Chain} (d : Withdraw kind) (mine : d.pid = pid)
    (here : d.pool.key = pool) (ok : d.ok) (deployed : d.CoreIsDeployed) (kept : Kept kind pid pool c₀ d.c) :
    Kept kind pid pool c₀ d.committed ∧ atStart c₀ d ≤ d.payout := by
  obtain ⟨few, pos, held, cash, total, rules, cashAfter⟩ := facts d here ok deployed kept
  have rate := (WithdrawPromises.othersDoNotLose d ok).2
  have has := WithdrawPromises.receiptHasFewer d ok
  have may := (WithdrawPromises.onlyAndAlways.2 d).1 ok
  obtain ⟨formed, lives, due, _⟩ := may
  have receiptIs : OurReceipt d.c pid d.receipt.key := by
    rw [← mine]; exact ⟨formed.2.2.2.2.1.2.1, formed.2.2.2.2.1.2.2.2⟩
  have receiptBefore : d.receipt.before = receiptAt d.c d.receipt.key := rfl
  have delayIs : d.pool.before.withdrawDelaySlots = (poolAt c₀ pool).withdrawDelaySlots := by
    have : d.pool.before = poolAt d.c pool := by rw [← here]; rfl
    rw [this, kept.rules]
  have T : d.total = totalOf d.c pool := by
    have : d.pool.before = poolAt d.c pool := by rw [← here]; rfl
    unfold totalOf; rw [← this]; rfl
  have mine' := kept.receipts _ receiptIs
  -- the receipt after
  have recAfter : receiptAt d.committed d.receipt.key = d.receipt.after := by
    have live : d.receipt.new.lamports ≠ 0 := has.2.2.1.1
    have surv : d.receipt.new = d.receipt.committed := d.after_survivor ok live
    change Receipt.readBytes d.receipt.committed.data = Receipt.readBytes d.receipt.new.data
    rw [surv]
  have limits : d.receipt.after.pendingWithdrawShares.toNat ≤ d.receipt.before.pendingWithdrawShares.toNat ∧
      d.receipt.before.exitCapPayout.toNat * d.receipt.after.pendingWithdrawShares.toNat ≤
        d.receipt.after.exitCapPayout.toNat * d.receipt.before.pendingWithdrawShares.toNat := by
    by_cases w : d.waits
    · obtain ⟨req, _, cap⟩ := has.2.2.2.2 w
      change _ + d.shares = d.receipt.before.pendingWithdrawShares.toNat at req
      refine ⟨by omega, ?_⟩
      rw [cap]
      split
      · next used => simp [used]
      · have left : d.receipt.after.pendingWithdrawShares.toNat =
            d.receipt.before.pendingWithdrawShares.toNat - d.shares := by omega
        rw [left]
        exact limit_le ..
    · rw [has.2.2.2.1 w]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  constructor
  · refine ⟨rules, ?_, ?_, ?_⟩
    · have := kept.total; omega
    · have r := kept.ratio
      have t : totalOf d.committed pool = d.total - d.shares := by omega
      have c : cashOf kind c₀ d.committed pool = d.cash - d.payout := by omega
      rw [← cash, ← T] at r
      rw [t, c]
      exact cross_trans r rate (by omega)
    · intro k is
      by_cases isR : k = d.receipt.key
      · subst isR
        rw [recAfter]
        refine ⟨mine'.1, Nat.le_trans limits.1 mine'.2.1, ?_⟩
        exact cross_trans mine'.2.2 limits.2 (fun none => Nat.le_zero.mp (none ▸ limits.1))
      · have notPool : k ≠ d.pool.key := by
          intro h
          subst h
          have p := (WithdrawPromises.poolHasFewer d ok).2.2.2
          have s : d.pool.new = d.pool.committed := d.after_survivor ok p.1
          rw [s] at p
          have m1 := p.2.2.2
          have m2 := is.2
          change byteArrayReadU32 (d.committed.acctOrEmpty d.pool.key).data 0 = _ at m1
          rw [m1] at m2
          exact absurd m2 (by decide)
        have un := (WithdrawPromises.nothingElse d ok).2 k notPool isR
        unfold Untouched at un
        dsimp only at un
        have own : (d.committed.acctOrEmpty k).owner = d.pid := by rw [mine]; exact is.1
        split at un
        · next was =>
          have dat : (d.committed.acctOrEmpty k).data = (d.c.acctOrEmpty k).data := by rw [un.1]
          have isThen : OurReceipt d.c pid k := ⟨by rw [← mine]; exact was, by rw [← dat]; exact is.2⟩
          have eq : receiptAt d.committed k = receiptAt d.c k := by unfold receiptAt; rw [dat]
          rw [eq]; exact kept.receipts k isThen
        · next was =>
          have z := un own
          have m := is.2
          rw [z] at m
          exact absurd m (by decide)
  · have part : d.shares * cashOf kind c₀ c₀ pool / totalOf c₀ pool ≤ d.shares * d.cash / d.total := by
      have r := kept.ratio
      rw [← cash, ← T] at r
      have := kept.total
      exact part_le r (by omega) (by omega)
    have start : atStart c₀ d = if (poolAt c₀ pool).withdrawDelaySlots ≠ 0 then
          min (d.shares * cashOf kind c₀ c₀ pool / totalOf c₀ pool)
            (d.shares * (receiptAt c₀ d.receipt.key).exitCapPayout.toNat /
              (receiptAt c₀ d.receipt.key).pendingWithdrawShares.toNat)
        else d.shares * cashOf kind c₀ c₀ pool / totalOf c₀ pool := by
      unfold atStart payoutOf cashOf totalOf; rw [here]
    have pay : d.payout = if (poolAt c₀ pool).withdrawDelaySlots ≠ 0 then
          min (d.shares * d.cash / d.total) (d.shares * d.receipt.before.exitCapPayout.toNat /
            d.receipt.before.pendingWithdrawShares.toNat)
        else d.shares * d.cash / d.total := by
      rw [← delayIs]; rfl
    rw [start, pay]
    split
    · next w =>
      have w' : d.waits := by unfold Withdraw.waits; rw [delayIs]; exact w
      have sreq : d.shares ≤ d.receipt.before.pendingWithdrawShares.toNat := (due.2.2.2.2 w').1
      have le1 := mine'.2.1
      have a := mine'.2.2
      rw [← receiptBefore] at a le1
      refine Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) part, Nat.le_trans (Nat.min_le_right ..) ?_⟩
      exact part_le a (by omega) (by omega)
    · exact part

/-! ### How much the rate can grow -/

/-- With no waiting time: if `n` withdrawals came before, the cash for each share has grown by less than `n` over the
number of shares at the start. So this one gets at most `n` units more, and after it the same holds for `n + 1`. -/
theorem one_withdrawal_excess {kind : PoolKind} {pid pool : Pubkey} {c₀ : Chain} {n : Nat} (d : Withdraw kind)
    (here : d.pool.key = pool) (ok : d.ok) (deployed : d.CoreIsDeployed)
    (kept : Kept kind pid pool c₀ d.c) (noWait : (poolAt c₀ pool).withdrawDelaySlots = 0)
    (excess : cashOf kind c₀ d.c pool * totalOf c₀ pool ≤
      cashOf kind c₀ c₀ pool * totalOf d.c pool + n * totalOf c₀ pool) :
    d.payout ≤ atStart c₀ d + n ∧
    cashOf kind c₀ d.committed pool * totalOf c₀ pool ≤
      cashOf kind c₀ c₀ pool * totalOf d.committed pool + (n + 1) * totalOf c₀ pool := by
  obtain ⟨few, pos, held, cash, total, rules, cashAfter⟩ := facts d here ok deployed kept
  have T : d.total = totalOf d.c pool := by
    have : d.pool.before = poolAt d.c pool := by rw [← here]; rfl
    unfold totalOf; rw [← this]; rfl
  have delayIs : d.pool.before.withdrawDelaySlots = (poolAt c₀ pool).withdrawDelaySlots := by
    have : d.pool.before = poolAt d.c pool := by rw [← here]; rfl
    rw [this, kept.rules]
  have nw : ¬ d.waits := fun w => w (delayIs.trans noWait)
  have pay : d.payout = d.shares * d.cash / d.total := by
    rw [WithdrawPromises.payout_eq, ite_eq_right nw]
  have start : atStart c₀ d = d.shares * cashOf kind c₀ c₀ pool / totalOf c₀ pool := by
    unfold atStart payoutOf cashOf totalOf; rw [here]; dsimp only; rw [ite_eq_right (fun w => w noWait)]
  have t0 : 0 < totalOf c₀ pool := by have := kept.total; omega
  have tp : 0 < d.total := by omega
  have ktot := kept.total
  rw [← cash, ← T] at excess
  rw [← T] at ktot
  constructor
  · rw [pay, start]
    have few' : d.shares ≤ d.total := by omega
    have key : d.shares * d.cash * totalOf c₀ pool ≤
        (d.shares * cashOf kind c₀ c₀ pool + n * totalOf c₀ pool) * d.total := by
      have h1 := Nat.mul_le_mul_left d.shares excess
      have h2 : n * totalOf c₀ pool * d.shares ≤ n * totalOf c₀ pool * d.total := Nat.mul_le_mul_left _ few'
      rw [Nat.add_mul]
      calc d.shares * d.cash * totalOf c₀ pool = d.shares * (d.cash * totalOf c₀ pool) := by ac_rfl
        _ ≤ d.shares * (cashOf kind c₀ c₀ pool * d.total + n * totalOf c₀ pool) := h1
        _ = d.shares * cashOf kind c₀ c₀ pool * d.total + n * totalOf c₀ pool * d.shares := by
          rw [Nat.mul_add]; congr 1 <;> ac_rfl
        _ ≤ _ := Nat.add_le_add_left h2 _
    have all : d.shares * d.cash / d.total ≤
        (d.shares * cashOf kind c₀ c₀ pool + n * totalOf c₀ pool) / totalOf c₀ pool := by
      rw [Nat.le_div_iff_mul_le t0]
      refine Nat.le_of_mul_le_mul_right (c := d.total) ?_ tp
      calc d.shares * d.cash / d.total * totalOf c₀ pool * d.total
          = (d.shares * d.cash / d.total * d.total) * totalOf c₀ pool := by ac_rfl
        _ ≤ d.shares * d.cash * totalOf c₀ pool := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ ≤ _ := key
    rwa [Nat.add_mul_div_right _ _ t0] at all
  · have c' : cashOf kind c₀ d.committed pool = d.cash - d.payout := by omega
    have t' : totalOf d.committed pool = d.total - d.shares := by omega
    have low : d.shares * d.cash + 1 ≤ d.payout * d.total + d.total := by
      rw [pay]
      have := Nat.lt_div_mul_add (a := d.shares * d.cash) tp
      omega
    have le : d.payout ≤ d.cash := (WithdrawPromises.othersDoNotLose d ok).1
    have step : (d.cash - d.payout) * d.total + 1 ≤ d.cash * (d.total - d.shares) + d.total := by
      rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_comm d.cash d.shares]
      have : d.payout * d.total ≤ d.cash * d.total := Nat.mul_le_mul_right _ le
      have : d.shares * d.cash ≤ d.cash * d.total := by
        rw [Nat.mul_comm d.cash]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    rw [c', t']
    generalize cashOf kind c₀ c₀ pool = C at *
    generalize totalOf c₀ pool = T0 at *
    refine Nat.le_of_mul_le_mul_right (c := d.total) ?_ tp
    have A := Nat.mul_le_mul_right T0 step
    have B := Nat.mul_le_mul_right (d.total - d.shares) excess
    have E : n * T0 * (d.total - d.shares) ≤ n * T0 * d.total := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    have e1 : ((d.cash - d.payout) * d.total + 1) * T0 = (d.cash - d.payout) * T0 * d.total + T0 := by
      rw [Nat.add_mul, Nat.one_mul]; ac_rfl
    have e2 : (d.cash * (d.total - d.shares) + d.total) * T0 =
        d.cash * T0 * (d.total - d.shares) + T0 * d.total := by
      rw [Nat.add_mul, Nat.mul_comm d.total T0]; congr 1; ac_rfl
    have e3 : (C * d.total + n * T0) * (d.total - d.shares) =
        C * (d.total - d.shares) * d.total + n * T0 * (d.total - d.shares) := by
      rw [Nat.add_mul]; congr 1; ac_rfl
    have e4 : (C * (d.total - d.shares) + (n + 1) * T0) * d.total =
        C * (d.total - d.shares) * d.total + n * T0 * d.total + T0 * d.total := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_mul]; omega
    omega

/-! ### The whole run -/

/-- A later slot changes no account. -/
theorem kept_wait {kind : PoolKind} {pid pool : Pubkey} {c₀ c : Chain} (slot : UInt64)
    (kept : Kept kind pid pool c₀ c) : Kept kind pid pool c₀ { c with slot := slot } :=
  ⟨kept.rules, kept.total, kept.ratio, kept.receipts⟩

/-- 8. -/
theorem nobodyGetsLessByWaiting : NobodyGetsLessByWaiting := by
  intro kind pid pool c₀ c' ds run
  suffices h : ∀ (c c' : Chain) ds, Run pid pool (kind := kind) c ds c' → Kept kind pid pool c₀ c →
      ∀ d ∈ ds, atStart c₀ d ≤ d.payout from h _ _ _ run (kept_start ..)
  intro c c' ds run
  induction run with
  | done => exact fun _ _ no => absurd no List.not_mem_nil
  | wait slot _ ih => exact fun kept => ih (kept_wait slot kept)
  | step d mine here ok deployed _ ih =>
    intro kept e member
    have one := one_withdrawal d mine here ok deployed kept
    rcases List.mem_cons.mp member with rfl | later
    · exact one.2
    · exact ih one.1 e later

/-- 9. -/
theorem waitingGainsOnlyRounding : WaitingGainsOnlyRounding := by
  intro kind pid pool c₀ c' before rest d run noWait
  suffices h : ∀ (c c' : Chain) ds, Run pid pool (kind := kind) c ds c' → ∀ n, Kept kind pid pool c₀ c →
      cashOf kind c₀ c pool * totalOf c₀ pool ≤
        cashOf kind c₀ c₀ pool * totalOf c pool + n * totalOf c₀ pool →
      ∀ before d rest, ds = before ++ d :: rest → d.payout ≤ atStart c₀ d + (n + before.length) by
    have := h _ _ _ run 0 (kept_start ..) (by simp) before d rest rfl
    simpa using this
  intro c c' ds run
  induction run with
  | done => intro _ _ _ before d rest h; exact absurd h (by simp)
  | wait slot _ ih => exact fun n kept excess => ih n (kept_wait slot kept) excess
  | step e mine here ok deployed _ ih =>
    intro n kept excess before d rest h
    have one := one_withdrawal_excess e here ok deployed kept noWait excess
    cases before with
    | nil =>
      obtain ⟨rfl, _⟩ := List.cons.inj h
      simpa using one.1
    | cons b bs =>
      obtain ⟨_, later⟩ := List.cons.inj h
      have := ih (n + 1) (one_withdrawal e mine here ok deployed kept).1 one.2 bs d rest later
      simp only [List.length_cons]
      omega

end Percolator.BufferPools.Proofs.ShareRun
