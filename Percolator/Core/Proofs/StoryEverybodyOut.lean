import Percolator.Core.Proofs.EverybodyOut
import Percolator.Core.Proofs.StoryCrashEnd
import Percolator.Core.Proofs.StoryNever

/-!
# One history of Core: all three owners take their money out

After the last claim of the crash nobody has an open position. `EverybodyCanLeave` asks nothing more there, so Bob, Ann
and Cleo can leave one after the other, and Bob has his money sent to Ann's account (`allThreeLeave`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Never (vaultOf)

/-- Each with the account that gets the money. -/
def three : Exit.Leavers := [(bob, annTokens), (ann, annTokens), (cleo, cleoTokens)]

theorem all_ask : Exit.asking (chain cleoPaid) three = three := by
  unfold Exit.asking Exit.free
  decide +kernel

theorem dex_names_vault : vaultOf (chain cleoPaid) dex = vault := by decide +kernel

theorem token_in_order : Exit.TokenInOrder (chain cleoPaid) dex where
  mint := by decide +kernel
  vault := by decide +kernel
  unfrozen := by decide +kernel
  sizes k := Nat.le_trans (size_le (small_of (w := cleoPaid) (by decide +kernel)) k) (by decide)

theorem can_receive : ∀ l ∈ three, Exit.CanReceive (chain cleoPaid) dex l.1 l.2 := by
  intro l member
  refine ⟨?_, ?_, ?_⟩
  · unfold ChainAcct.isInitSplTokenV1
    revert l
    decide +kernel
  all_goals
    revert l
    decide +kernel

/-- `EverybodyCanLeave` there: all three calls succeed, and Ann's account gets her money and Bob's. -/
theorem allThreeLeave : ∃ c', Exit.Leave program dex (chain cleoPaid) three c' ∧
    0 < Exit.free (chain cleoPaid) bob ∧ 0 < Exit.free (chain cleoPaid) ann ∧
    tokens c' annTokens = tokens (chain cleoPaid) annTokens +
      (Exit.free (chain cleoPaid) bob + Exit.free (chain cleoPaid) ann) := by
  obtain ⟨c', leave, -, paid, -⟩ := EverybodyOut.everybodyCanLeave dep (chain cleoPaid) dex three
    (reached (way_withMarket.trans way_cleoPaid)) (show _ ∧ _ ∧ _ by decide +kernel) (dex_names_vault ▸ onlyItSigns.1)
    token_in_order (by decide +kernel) (by
      unfold Exit.NoOpenPosition
      decide +kernel) (by
      rw [all_ask]
      refine fun l member => ⟨can_receive l member, ?_⟩
      revert l
      unfold Exit.paidTo Exit.free
      decide +kernel)
  rw [all_ask] at leave paid
  refine ⟨c', leave, by decide +kernel, by decide +kernel, (paid (ann, annTokens) (by decide)).trans ?_⟩
  unfold Exit.paidTo Exit.free
  decide +kernel

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story.allThreeLeave"
