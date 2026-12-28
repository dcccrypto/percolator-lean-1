import Percolator.Core.Proofs.ApartStep
import Percolator.Core.Proofs.TradeCounts
import Percolator.Core.Proofs.TakeoverDone

/-!
# A trade and a takeover change the records of one DEX, and no token account

What `ApartOpStep` asks of Ops 11, 23 and 15, from `TradeDone.Done` and `TakeoverDone.Done`. The row of the table takes
it with `Apart.of_each`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Apart

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.TradeText
open Percolator.Core.Proofs.TradeDone (Done trader market_after)

private theorem sizes : Rec.Market.size.toNat ≠ 165 ∧ Rec.Portfolio.accountSize.toNat ≠ 165 := by decide

/-- An account that holds a matcher's answer after the step, and was not the program's before, is no record. -/
private theorem answered {pid x k : Pubkey} {c c' : Chain} (before : (c.acctOrEmpty k).owner ≠ pid)
    (after : byteArrayReadU32 (c'.acctOrEmpty k).data 0 = MAGIC_MRET) : Only pid x c c' k := by
  have was : ∀ y, ¬ OfDex c pid y k := by
    rintro y (⟨rfl, is⟩ | is | is)
    all_goals exact before is.1
  have now : ∀ y, ¬ OfDex c' pid y k := by
    have marks : MAGIC_MRET ≠ Rec.Dex.marker ∧ MAGIC_MRET ≠ Rec.Market.marker ∧ MAGIC_MRET ≠ Rec.Portfolio.marker := by
      decide
    rintro y (⟨rfl, is⟩ | is | is)
    · exact marks.1 (after.symm.trans is.2.2)
    · exact marks.2.1 (after.symm.trans is.2.2.1)
    · exact marks.2.2 (after.symm.trans is.2.2.1)
  exact fun y moves => absurd moves.1 (not_or.mpr ⟨was y, now y⟩)

/-- **Ops 11 and 23.** -/
theorem trade {d : Deal} {matcher : List Pubkey} (done : Done d matcher) :
    OneDex d.pid d.before d.after ∧ TokensStay d.before d.after := by
  obtain ⟨_, _, _, -, written⟩ := done.calculation
  have each : ∀ k, Kind d.dex d.before d.after k ∨ k ∈ matcher := by
    intro k
    by_cases one : k = d.a ∨ k = d.b
    · obtain ⟨was, is, -⟩ := trader done one
      exact .inl (.inr ⟨was.2.1 ▸ sizes.2, .portfolio was.2.1 was.2.2.2, .portfolio is.2.1 is.2.2.2⟩)
    by_cases traded : k ∈ d.fills.map (·.market)
    · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
      have was := (done.markets f mem).1
      obtain ⟨account, m, now⟩ := market_after done mem
      refine .inl (.inr ⟨was.2.1 ▸ sizes.1, .market was.2.1 was.2.2.2, .market (account.2.2.1.trans was.2.1) ?_⟩)
      rw [now]
      exact was.2.2.2
    by_cases theirs : k ∈ matcher
    · exact .inr theirs
    have same := written.only k (by simp_all)
    exact .inl (.inl ⟨by rw [same], by rw [same]⟩)
  refine ⟨Only.one (x := d.dex) fun k => ?_, fun k owner long => ?_⟩
  · rcases each k with kind | theirs
    · exact kind.only
    · exact answered (written.stranger k theirs).1 (written.stranger k theirs).2
  · rcases each k with kind | theirs
    · exact kind.resolve_right fun other => other.1 long
    · exact absurd owner (done.plain k theirs).1

/-- **Op 15.** -/
theorem takeover {h : TakeoverText.Hit} (done : TakeoverDone.Done h) :
    OneDex h.pid h.before h.after ∧ TokensStay h.before h.after := by
  obtain ⟨_, _, _, _, _, _, -, -, account, market, loser, taker, rest⟩ := done.calculation
  obtain ⟨isLoser, isTaker, isMarket⟩ := done.records
  refine of_kinds (x := h.dex) (kinds [h.market, h.loser, h.taker] rest fun k m => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · refine .inr ⟨isMarket.2.1 ▸ sizes.1, .market isMarket.2.1 isMarket.2.2.2,
      .market (account.2.2.1.trans isMarket.2.1) ?_⟩
    rw [market]
    exact isMarket.2.2.2
  · refine .inr ⟨isLoser.2.1 ▸ sizes.2, .portfolio isLoser.2.1 isLoser.2.2.2,
      .portfolio (loser.account.2.2.1.trans isLoser.2.1) ?_⟩
    rw [loser.header]
    exact isLoser.2.2.2
  · refine .inr ⟨isTaker.2.1 ▸ sizes.2, .portfolio isTaker.2.1 isTaker.2.2.2,
      .portfolio (taker.account.2.2.1.trans isTaker.2.1) ?_⟩
    rw [taker.header]
    exact isTaker.2.2.2

end Percolator.Core.Proofs.Apart

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Apart."
