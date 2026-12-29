import Percolator.Core.Proofs.TakeoverTaker

/-! # Sentence 1, the part about the numbers: only a position that may be taken is taken -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText (Hit)
open Percolator.Core.Proofs.TradeDone (positionOf purseOf)

theorem purse_is (c : Chain) (p : Pubkey) : (purseOf c p).free = (portfolioAt c p).capital ∧
    (purseOf c p).locked = (portfolioAt c p).totalLockedMm ∧ (purseOf c p).allMm = (portfolioAt c p).totalMm :=
  ⟨rfl, rfl, rfl⟩

attribute [local irreducible] TradeDone.read TradeDone.purseOf TakeoverText.positionAt marketAt portfolioAt

/-- `allowed` says yes only to a short lock where the money and the gains do not cover the margins, or where this
    position alone is below three fifths of its margin. -/
theorem allowed_says {p : Impl.TradeFill.Purse} {x : Impl.TradeFill.Position} {gains : UInt64}
    (h : (Impl.Takeover.allowed p x gains).eval = .ok true) : x.lock < x.mm ∧
    (p.free.toNat + p.locked.toNat + gains.toNat < p.allMm.toNat ∨
      p.free.toNat + x.lock.toNat + x.unpaid.toNat < x.mm.toNat * 3 / 5) := by
  simp only [Impl.Takeover.allowed, Impl.Takeover.floorOf, Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure] at h
  obtain ⟨all, h1, reach, h2, limit, h3, h⟩ := h
  obtain ⟨-, -, e1⟩ := DslArith.checkedAdd_exact h1
  obtain ⟨-, -, e2⟩ := DslArith.checkedAdd_exact h2
  have e3 : limit.toNat = x.mm.toNat * 3 / 5 := (DslArith.mulDivFloor_exact h3).2.2.1
  have top : Impl.Settle.most.toNat = 2 ^ 64 - 1 := rfl
  have b1 := all.toNat_lt
  have b2 := reach.toNat_lt
  have b3 := p.allMm.toNat_lt
  have b4 := x.mm.toNat_lt
  have s1 := Settle.sub_toNat (a := Impl.Settle.most) (b := all) (by omega)
  have s2 := Settle.sub_toNat (a := Impl.Settle.most) (b := reach) (by omega)
  have l1 := Settle.least_toNat gains (Impl.Settle.most - all)
  have l2 := Settle.least_toNat x.unpaid (Impl.Settle.most - reach)
  have a1 := Settle.add_toNat (a := all) (b := Impl.Settle.least gains (Impl.Settle.most - all)) (by omega)
  have a2 := Settle.add_toNat (a := reach) (b := Impl.Settle.least x.unpaid (Impl.Settle.most - reach)) (by omega)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, h.2.imp ?_ ?_⟩ <;> intro k <;> rw [UInt64.lt_iff_toNat_lt] at k <;> omega

/-- 1, the numbers. -/
theorem onlyIf {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) :
    let l := portfolioAt h.before h.loser
    h.m.status = STATUS_ACTIVE ∧ Young h.before h.m ∧ Priced h.before h.taker ∧
    (h.x.side ≠ SIDE_FLAT ∧ h.x.lockedMm < h.x.cachedMm ∧
      (TakeoverText.cash l + h.gains h.loser < l.totalMm.toNat ∨
        l.capital.toNat + h.x.lockedMm.toNat + h.x.posPnl.toNat < h.x.cachedMm.toNat * 3 / 5)) ∧
    0 < h.held ∧ (h.y.side = SIDE_FLAT ∨ h.y.side = h.x.side) ∧
    (h.qty = h.needed ∨ (h.smallest ≤ h.qty ∧ h.smallest ≤ (h.needed - h.qty) / 2)) := by
  intro l
  obtain ⟨gains, other, o, b, op⟩ := opened done sane
  obtain ⟨-, -, am, s, s', took, added, see, -⟩ := seen done sane op
  obtain ⟨-, -, rule, -⟩ := amount_rule op am
  have ex : (inputOf h gains other).x = positionOf h.x := read_is _ _ _
  have ep : (inputOf h gains other).p = purseOf h.before h.loser := rfl
  obtain ⟨short, why⟩ := allowed_says op.steps.allowed
  rw [ex] at short why
  obtain ⟨p1, p2, p3⟩ := purse_is h.before h.loser
  rw [ep, p1, p2, p3] at why
  change l.capital.toNat + l.totalLockedMm.toNat + gains.toNat < l.totalMm.toNat ∨
    l.capital.toNat + h.x.lockedMm.toNat + h.x.posPnl.toNat < h.x.cachedMm.toNat * 3 / 5 at why
  have some : 0 < h.held := by
    rw [am.held]
    exact UInt64.lt_iff_toNat_lt.mp op.steps.held.2
  have gainsAre := op.gainsAre
  have bound := l.totalMm.toNat_lt
  have money : TakeoverText.cash l + h.gains h.loser < l.totalMm.toNat ∨
      l.capital.toNat + h.x.lockedMm.toNat + h.x.posPnl.toNat < h.x.cachedMm.toNat * 3 / 5 := by
    rcases why with a | a
    · left
      unfold TakeoverText.cash
      omega
    · right
      exact a
  refine ⟨done.active.1, op.young.1, op.young.2, ⟨see.some, short, money⟩, some, see.before, rule⟩

end Percolator.Core.Proofs.TakeoverDone
