import Percolator.Core.Proofs.StoryPuts
import Percolator.Core.Proofs.StoryStages

/-!
# One history of Core: instructions of other programs

What another program changes, as Solana allows it: the data of its own accounts, whom it gives an account that is all
0, and lamports that it adds to any account.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit

/-- The program `p` may turn the account `a` into `b`. -/
def May (p : Pubkey) (a b : ChainAcct) : Prop :=
  a.key = b.key ∧ (a.owner = p ∨ (b.owner = a.owner ∧ b.data = a.data ∧ b.executable = a.executable ∧
    a.lamports.toNat ≤ b.lamports.toNat)) ∧
  (a.owner = p → b.owner = p ∨ b.data.data.all (· = 0) = true)

instance (p : Pubkey) (a b : ChainAcct) : Decidable (May p a b) := by
  unfold May
  infer_instance

variable {w w' : World}

theorem in_list {k : Pubkey} {x : ChainAcct} (h : (chain w).accts k = some x) : x ∈ allAccounts w := by
  have h : (allAccounts w).find? (fun a => a.key == k) = some x := h
  exact List.mem_of_find?_eq_some h

/-- An instruction of the program `p`, not SPL Token, leads from `w` to `w'`: also as `dep` sees it. -/
theorem stranger (d : Deployment) (p : Pubkey) (notOurs : p ≠ d.progId) (notToken : p ≠ splTokenProgId)
    (slot : w'.slot = w.slot) (changes : List (ChainAcct × ChainAcct))
    (kept : ∀ a ∈ allAccounts w', a ∈ allAccounts w ∨ a ∈ changes.map (·.2))
    (old : ∀ a ∈ changes.map (·.1), a ∈ allAccounts w) (may : ∀ x ∈ changes, May p x.1 x.2) :
    EntryStep d (chain w) (.other p) (chain w') := by
  -- what became of each account
  have became : ∀ k b, (chain w').accts k = some b → ∃ a, (chain w).accts k = some a ∧ (a = b ∨ May p a b) := by
    intro k b found_
    obtain rfl := (chain w').keysConsistent k b found_
    rcases kept b (in_list found_) with same | new
    · exact ⟨b, accts_of same, .inl rfl⟩
    · obtain ⟨x, listed, rfl⟩ := List.mem_map.mp new
      have fair := may x listed
      exact ⟨x.1, fair.1 ▸ accts_of (old _ (List.mem_map_of_mem listed)), .inr fair⟩
  refine .other notOurs ⟨Nat.le_of_eq (congrArg UInt64.toNat slot.symm), ?_, ?_, fun no => absurd no notToken⟩ ?_
  · intro k a found_ other
    have in_ : k ∈ keys := by
      refine Decidable.byContradiction fun no => ?_
      rw [nothing no] at found_
      cases found_
    obtain ⟨b, member, rfl⟩ := exists_of (w := w') in_
    obtain ⟨a', was, is⟩ := became b.key b (accts_of member)
    obtain rfl := Option.some.inj (found_.symm.trans was)
    rcases is with rfl | ⟨key_, mine | ⟨owner, data, executable, more⟩, -⟩
    · exact ⟨_, Nat.le_refl _, accts_of member⟩
    · exact absurd mine other
    · refine ⟨b.lamports, more, (accts_of member).trans (congrArg some ?_)⟩
      cases a
      cases b
      simp_all
  · intro target k b foreign changed found_ owned i inside
    obtain ⟨a, was, is⟩ := became k b found_
    have moved : a.owner ≠ target := by
      rcases changed with none_ | ⟨x, found', moved⟩
      · rw [was] at none_
        cases none_
      · obtain rfl := Option.some.inj (was.symm.trans found')
        exact moved
    rcases is with rfl | ⟨-, other, zero⟩
    · exact absurd owned moved
    · have mine : a.owner = p := other.resolve_right fun same => moved (same.1.symm.trans owned)
      rcases zero mine with kept_ | zeros
      · exact absurd (owned.symm.trans kept_) foreign
      · unfold byteArrayRead
        split
        · exact of_decide_eq_true (Array.all_eq_true.mp zeros i inside)
        · exact absurd inside ‹_›
  · unfold chain WitnessAuto.mkChain
    rw [slot]

/-- The accounts that differ are the listed ones. -/
macro "differ" : tactic => `(tactic| (
  constructor
  · simp only [List.map_cons, List.map_nil]
    others
  · simp only [List.map_cons, List.map_nil, List.forall_mem_cons]
    simp only [allAccounts, List.mem_cons, true_or, or_true, List.not_mem_nil, false_implies, implies_true,
      and_self]))

/-- `w'` has the accounts of `w`, except for `changes`, which are listed as they were and as they are. -/
def Turns (w w' : World) (changes : List (ChainAcct × ChainAcct)) : Prop :=
  (∀ a ∈ allAccounts w', a ∈ allAccounts w ∨ a ∈ changes.map (·.2)) ∧
  ∀ a ∈ changes.map (·.1), a ∈ allAccounts w

section Turns
variable (w : World) (p r : Body)

theorem turn_receipts : Turns w { w with crossMarginBufferReceipt := p, bankruptcyBufferReceipt := r }
    [(w.crossMarginBufferReceipt.at_ crossMarginBufferShares, p.at_ crossMarginBufferShares),
      (w.bankruptcyBufferReceipt.at_ bankruptcyBufferShares, r.at_ bankruptcyBufferShares)] := by differ
theorem turn_crossMarginBuffer : Turns w { w with crossMarginBufferPool := p }
    [(w.crossMarginBufferPool.at_ crossMarginBufferKey, p.at_ crossMarginBufferKey)] := by
  differ
theorem turn_bankruptcyBuffer : Turns w { w with bankruptcyBufferPool :=
    p } [(w.bankruptcyBufferPool.at_ bankruptcyBufferKey, p.at_ bankruptcyBufferKey)] := by differ
theorem turn_crossMarginBuffer_paid : Turns w { w with crossMarginBufferPool := p, payer := r }
    [(w.crossMarginBufferPool.at_ crossMarginBufferKey, p.at_ crossMarginBufferKey), (w.payer.at_ payer,
        r.at_ payer)] := by differ
theorem turn_bankruptcyBuffer_paid : Turns w { w with bankruptcyBufferPool := p, payer := r }
    [(w.bankruptcyBufferPool.at_ bankruptcyBufferKey, p.at_ bankruptcyBufferKey), (w.payer.at_ payer,
        r.at_ payer)] := by differ
theorem turn_crossMarginBuffer_shares : Turns w { w with crossMarginBufferPool := p, crossMarginBufferReceipt := r }
    [(w.crossMarginBufferPool.at_ crossMarginBufferKey, p.at_ crossMarginBufferKey),
      (w.crossMarginBufferReceipt.at_ crossMarginBufferShares, r.at_ crossMarginBufferShares)] := by differ
theorem turn_bankruptcyBuffer_shares : Turns w { w with bankruptcyBufferPool := p, bankruptcyBufferReceipt := r }
    [(w.bankruptcyBufferPool.at_ bankruptcyBufferKey, p.at_ bankruptcyBufferKey),
        (w.bankruptcyBufferReceipt.at_ bankruptcyBufferShares, r.at_ bankruptcyBufferShares)] := by
  differ
end Turns

theorem turn_seven : Turns nothingYet blank [
    (nothingYet.dex.at_ dex, blank.dex.at_ dex), (nothingYet.otherDex.at_ otherDex, blank.otherDex.at_ otherDex),
    (nothingYet.market.at_ market, blank.market.at_ market), (nothingYet.second.at_ second, blank.second.at_ second),
    (nothingYet.ann.at_ ann, blank.ann.at_ ann), (nothingYet.bob.at_ bob, blank.bob.at_ bob),
    (nothingYet.cleo.at_ cleo, blank.cleo.at_ cleo)] := by
  have all (w : World) (a b c s d e f : Body) : Turns w
      { w with dex := a, otherDex := b, market := c, second := s, ann := d, bob := e, cleo := f } [
        (w.dex.at_ dex, a.at_ dex), (w.otherDex.at_ otherDex, b.at_ otherDex), (w.market.at_ market, c.at_ market),
        (w.second.at_ second, s.at_ second), (w.ann.at_ ann, d.at_ ann), (w.bob.at_ bob, e.at_ bob),
        (w.cleo.at_ cleo, f.at_ cleo)] := by differ
  exact all nothingYet _ _ _ _ _ _ _

theorem Turns.stranger {changes : List (ChainAcct × ChainAcct)} (turns : Turns w w' changes) (d : Deployment)
    (p : Pubkey) (notOurs : p ≠ d.progId) (notToken : p ≠ splTokenProgId) (slot : w'.slot = w.slot)
    (may : ∀ x ∈ changes, May p x.1 x.2) : EntryStep d (chain w) (.other p) (chain w') :=
  Story.stranger d p notOurs notToken slot changes turns.1 turns.2 may

/-! ### The two pools, as Core sees them -/

theorem to_receiptsBlank (d : Deployment) (other : systemProgId ≠ d.progId) :
    EntryStep d (chain cleoPaid) (.other systemProgId) (chain receiptsBlank) :=
  (turn_receipts cleoPaid _ _).stranger d _ other (by decide) rfl (by decide +kernel)

theorem to_crossMarginBufferMarked : EntryStep dep (chain receiptsBlank) (.other systemProgId) (chain
    crossMarginBufferMarked) :=
  (turn_crossMarginBuffer_paid receiptsBlank _ _).stranger dep _ (by decide) (by decide) rfl (by decide +kernel)

theorem to_crossMarginBufferMade : EntryStep dep (chain crossMarginBufferMarked) (.other crossMarginFunder) (chain
    crossMarginBufferMade) :=
  (turn_crossMarginBuffer crossMarginBufferMarked _).stranger dep _ (by decide) (by decide) rfl (by decide +kernel)

theorem to_bankruptcyBufferMarked : EntryStep dep (chain crossMarginBufferMade) (.other systemProgId) (chain
    bankruptcyBufferMarked) :=
  (turn_bankruptcyBuffer_paid crossMarginBufferMade _ _).stranger dep _ (by decide) (by decide) rfl (by decide +kernel)

theorem to_bankruptcyBufferMade : EntryStep dep (chain bankruptcyBufferMarked) (.other crossMarginFunder) (chain
    bankruptcyBufferMade) :=
  (turn_bankruptcyBuffer bankruptcyBufferMarked _).stranger dep _ (by decide) (by decide) rfl (by decide +kernel)

theorem to_crossMarginBufferShared : EntryStep dep (chain bankruptcyBufferMade) (.other crossMarginFunder) (chain
    crossMarginBufferShared) :=
  (turn_crossMarginBuffer_shares bankruptcyBufferMade _ _).stranger dep _ (by decide) (by decide) rfl
      (by decide +kernel)

theorem to_bankruptcyBufferShared : EntryStep dep (chain crossMarginBacked) (.other crossMarginFunder) (chain
    bankruptcyBufferShared) :=
  (turn_bankruptcyBuffer_shares crossMarginBacked _ _).stranger dep _ (by decide) (by decide) rfl (by decide +kernel)

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
