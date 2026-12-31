import Percolator.Core.Proofs.EverybodyOutOne

/-!
# Everybody can take their money out (2): all of them

The sentence is `EverybodyCanLeave` (`Audit/Exit.lean`). The induction over the list starts from a `Payable` chain:
of the sum that an account gets, less is left to come after each withdrawal, so its room lasts.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.EverybodyOut

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Never (vaultOf)
open Percolator.Core.Audit.Exit (free NoOpenPosition Leavers asking paidTo Leave TokenInOrder CanReceive
  EverybodyCanLeave)

/-- A portfolio is no token account. -/
private theorem no_token {c : Chain} {pid dex p k : Pubkey} (is : PortfolioOf c pid dex p)
    (size : (c.acctOrEmpty k).data.size = 165) : p ≠ k := by
  rintro rfl
  exact absurd (is.2.1.symm.trans size) (by decide)

theorem paidTo_cons (c : Chain) (p to k : Pubkey) (rest : Leavers) :
    paidTo c ((p, to) :: rest) k = (if to = k then free c p else 0) + paidTo c rest k := by
  unfold paidTo
  by_cases here : to = k
  · rw [List.filter_cons_of_pos (by simpa using here), ite_eq_left here]
    rfl
  · rw [List.filter_cons_of_neg (by simpa using here), ite_eq_right here, Nat.zero_add]

private theorem paidTo_none {c : Chain} {leavers : Leavers} {k : Pubkey} (out : k ∉ leavers.map (·.2)) :
    paidTo c leavers k = 0 := by
  unfold paidTo
  rw [List.filter_eq_nil_iff.mpr fun l member => by
    simpa using fun same => out (List.mem_map.mpr ⟨l, member, same⟩)]
  rfl

private theorem paidTo_same {c c' : Chain} {leavers : Leavers} (same : ∀ l ∈ leavers, free c' l.1 = free c l.1)
    (k : Pubkey) : paidTo c' leavers k = paidTo c leavers k := by
  unfold paidTo
  exact congrArg List.sum (List.map_congr_left fun l member => same l (List.mem_filter.mp member).1)

/-- From a `Payable` chain. -/
theorem everybodyCanLeave_of_payable {pid dex vault : Pubkey} (leavers : Leavers) :
    ∀ {c : Chain}, Payable c pid dex vault → (leavers.map (·.1)).Nodup →
    (∀ l ∈ leavers, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1) →
    (∀ l ∈ asking c leavers, CanReceive c dex l.1 l.2 ∧
      tokens c l.2 + paidTo c (asking c leavers) l.2 < 2 ^ 64) →
    ∃ c', Leave pid dex c (asking c leavers) c' ∧ c'.slot = c.slot ∧
      (∀ l ∈ asking c leavers, tokens c' l.2 = tokens c l.2 + paidTo c (asking c leavers) l.2) ∧
      tokens c' vault + (leavers.map fun l => free c l.1).sum = tokens c vault ∧
      (∀ l ∈ leavers, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions c l.1 ∧
        portfolioAt c' l.1 = { portfolioAt c l.1 with
        capital := 0, bankrupt := if free c l.1 = 0 then (portfolioAt c l.1).bankrupt else 0 }) ∧
      ∀ k, k ∉ leavers.map (·.1) → k ∉ (asking c leavers).map (·.2) → k ≠ vault →
        c'.acctOrEmpty k = c.acctOrEmpty k := by
  induction leavers with
  | nil =>
    intro c _ _ _ _
    exact ⟨c, .done c, rfl, fun _ no => absurd no List.not_mem_nil, rfl, fun _ no => absurd no List.not_mem_nil,
      fun _ _ _ _ => rfl⟩
  | cons first rest ih =>
    obtain ⟨p, to⟩ := first
    intro c ready once closed each
    obtain ⟨out, onceRest⟩ := List.nodup_cons.mp once
    obtain ⟨is, flat⟩ := closed (p, to) (.head _)
    have closedRest := fun l member => closed l (.tail _ member)
    have locked := (nothing_locked ready.sane is flat).1
    have noVault : p ≠ vault := no_token is (show IsLiveSplAccount (c.acctOrEmpty vault) from ready.named ▸ ready.usable.1).2.1
    by_cases empty : free c p = 0
    · -- `p` has no free money and makes no call
      have asks : asking c ((p, to) :: rest) = asking c rest := List.filter_cons_of_neg (by simpa using empty)
      rw [asks] at each ⊢
      obtain ⟨c', leave, slot, got, pays, left, others⟩ := ih ready onceRest closedRest each
      have kept : c'.acctOrEmpty p = c.acctOrEmpty p := others p out (fun member => by
        obtain ⟨l, inside, same⟩ := List.mem_map.mp member
        exact no_token is (each l inside).1.token.1.2.1 same.symm) noVault
      refine ⟨c', leave, slot, got, ?_, ?_, fun k no => others k fun member => no (.tail _ member)⟩
      · rw [List.map_cons, List.sum_cons, empty, Nat.zero_add]
        exact pays
      · intro l member
        rcases List.mem_cons.mp member with rfl | member
        · have record : portfolioAt c' p = portfolioAt c p := by
            unfold portfolioAt
            rw [kept]
          have zero : (portfolioAt c p).capital = 0 := UInt64.toNat_inj.mp empty
          refine ⟨?_, ?_, ?_⟩
          · unfold Headline.money
            rw [record, zero, locked]
            rfl
          · unfold positions
            rw [kept]
          · rw [record, ite_eq_left empty, ← zero]
        · exact left l member
    · have asks : asking c ((p, to) :: rest) = (p, to) :: asking c rest :=
        List.filter_cons_of_pos (decide_eq_true empty)
      rw [asks] at each ⊢
      obtain ⟨can, room⟩ := each (p, to) (.head _)
      have eachRest := fun l member => each l (.tail _ member)
      rw [paidTo_cons, ite_eq_left rfl] at room
      have fits : tokens c to + free c p < 2 ^ 64 := by
        dsimp only at room
        omega
      obtain ⟨d, rfl, rfl, rfl, rfl, rfl, signs, -, all, ok, ready', slot, arrived, paid, record, legs, same⟩ :=
        one_leaves ready is flat empty can fits
      have noTo := fun l member => no_token (closedRest l member).1 can.token.1.2.1
      have next : ∀ l ∈ rest, d.after.acctOrEmpty l.1 = d.c.acctOrEmpty l.1 := fun l member =>
        same l.1 (fun eq => out (List.mem_map.mpr ⟨l, member, eq⟩)) (noTo l member)
          (no_token (closedRest l member).1 (show IsLiveSplAccount (d.c.acctOrEmpty vault) from ready.named ▸ ready.usable.1).2.1)
      have frees : ∀ l ∈ rest, free d.after l.1 = free d.c l.1 := fun l member => by
        unfold free portfolioAt
        rw [next l member]
      have asksNow : asking d.after rest = asking d.c rest :=
        List.filter_congr fun l member => by rw [frees l member]
      have paidNow := paidTo_same (leavers := asking d.c rest) fun l member => frees l (List.mem_filter.mp member).1
      -- what the first withdrawal does to any account but `p` and the vault
      have tokensNow : ∀ k, k ≠ d.pfl.key → k ≠ vault →
          tokens d.after k = tokens d.c k + if d.dest.key = k then free d.c d.pfl.key else 0 := by
        intro k noPfl noVault
        by_cases here : d.dest.key = k
        · rw [ite_eq_left here, ← here]
          exact arrived
        · rw [ite_eq_right here]
          unfold tokens
          rw [same k noPfl (Ne.symm here) noVault]
          rfl
      have toNoVault : ∀ l ∈ asking d.c rest, l.2 ≠ vault := fun l member => by
        have differ := (eachRest l member).1.differ
        rw [ready.named] at differ
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at differ
        exact differ.2.2.2.1.2.1
      have toNoPfl : ∀ l ∈ asking d.c rest, l.2 ≠ d.pfl.key := fun l member =>
        (no_token is (eachRest l member).1.token.1.2.1).symm
      have dexSame : dexAt d.after d.dex.key = dexAt d.c d.dex.key := by
        have differ := can.differ
        rw [ready.named] at differ
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at differ
        unfold dexAt
        rw [same d.dex.key differ.1.1 differ.1.2.2.1 differ.1.2.2.2.2.1]
      have plain := (ready.named ▸ ready.usable.2.2.2.2.2 : (d.c.acctOrEmpty vault).splIsNative = 0)
      have vaultIs : d.vault.key = vault :=
        (Withdraw.allowed_of_ok d ok).1.2.2.2.2.2.2.2.2.2.2.1.trans ready.named
      have lives := ready.lives
      rw [← vaultIs] at plain lives
      have funded_ : FundedTransfer d.vault.old d.dest.old d.amount :=
        ⟨lives, can.lives.1, fun native => absurd plain native⟩
      have token := paid_same ok funded_ can.token.2.2
      have receives : ∀ l ∈ asking d.c rest, CanReceive d.after d.dex.key l.1 l.2 := by
        intro l member
        obtain ⟨⟨init, mint, native⟩, lives, differ⟩ := (eachRest l member).1
        have owner : portfolioAt d.after l.1 = portfolioAt d.c l.1 := by
          unfold portfolioAt
          rw [next l (List.mem_filter.mp member).1]
        refine ⟨?_, ?_, ?_⟩
        · rw [dexSame]
          by_cases here : l.2 = d.dest.key
          · rw [here] at init mint native ⊢
            exact ⟨⟨(token.live ⟨init.1, init.2.1, .inl init.2.2⟩).1, (token.live ⟨init.1, init.2.1, .inl init.2.2⟩).2.1,
              ((Withdraw.tokensArrive d ok funded_).destinationBytes.2.2.2
                108 (by omega)).trans init.2.2⟩, token.mint.trans mint, token.native.trans native⟩
          · rw [same l.2 (toNoPfl l member) here (toNoVault l member)]
            exact ⟨init, mint, native⟩
        · by_cases here : l.2 = d.dest.key
          · rw [here] at lives ⊢
            exact ⟨token.funded lives.1, no_program ok lives.2 (token.funded lives.1)⟩
          · rw [same l.2 (toNoPfl l member) here (toNoVault l member)]
            exact lives
        · rw [owner, dexSame, ready'.named, ← ready.named]
          exact differ
      obtain ⟨c', leave, slot', got, pays, left, others⟩ := ih ready' onceRest (fun l member => by
        obtain ⟨is, flat⟩ := closedRest l member
        unfold PortfolioOf NoOpenPosition positions portfolioAt at *
        rw [next l member]
        exact ⟨is, flat⟩) (fun l member => by
        rw [asksNow] at member ⊢
        refine ⟨receives l member, ?_⟩
        have room := (eachRest l member).2
        rw [paidTo_cons] at room
        rw [paidNow, tokensNow l.2 (toNoPfl l member) (toNoVault l member)]
        omega)
      rw [asksNow] at leave got others
      -- each account gets the sum, named again or not
      have sums : ∀ k, k ∉ rest.map (·.1) → k ≠ d.pfl.key → k ≠ vault →
          tokens c' k = tokens d.c k + paidTo d.c ((d.pfl.key, d.dest.key) :: asking d.c rest) k := by
        intro k noRest noPfl noVault
        have after : tokens c' k = tokens d.after k + paidTo d.after (asking d.c rest) k := by
          by_cases named : k ∈ (asking d.c rest).map (·.2)
          · obtain ⟨l, member, rfl⟩ := List.mem_map.mp named
            exact got l member
          · rw [paidTo_none named]
            unfold tokens
            rw [others k noRest named noVault]
            rfl
        rw [after, tokensNow k noPfl noVault, paidNow, paidTo_cons]
        omega
      have noRest : ∀ k, (d.c.acctOrEmpty k).isInitSplTokenV1 → k ∉ rest.map (·.1) := fun k token member => by
        obtain ⟨l, inside, same⟩ := List.mem_map.mp member
        exact no_token (closedRest l inside).1 token.2.1 same
      have pflKept : c'.acctOrEmpty d.pfl.key = d.after.acctOrEmpty d.pfl.key := others _ out (fun member => by
        obtain ⟨l, inside, same⟩ := List.mem_map.mp member
        exact toNoPfl l inside same) noVault
      refine ⟨c', .step d rfl rfl rfl rfl signs all ok leave, slot'.trans slot, ?_, ?_, ?_, ?_⟩
      · intro l member
        have token := (each l member).1.token.1
        refine sums l.2 (noRest _ token) (no_token is token.2.1).symm ?_
        rcases List.mem_cons.mp member with rfl | member
        · have differ := can.differ
          rw [ready.named] at differ
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at differ
          exact differ.2.2.2.1.2.1
        · exact toNoVault l member
      · rw [List.map_congr_left frees] at pays
        rw [List.map_cons, List.sum_cons]
        dsimp only at paid ⊢
        omega
      · intro l member
        rcases List.mem_cons.mp member with rfl | member
        · have now : portfolioAt c' d.pfl.key = { portfolioAt d.c d.pfl.key with capital := 0, bankrupt := 0 } := by
            rw [← record]
            unfold portfolioAt
            rw [pflKept]
          refine ⟨?_, ?_, by rw [ite_eq_right empty]; exact now⟩
          · unfold Headline.money
            rw [now, locked]
            rfl
          · rw [← legs]
            unfold positions
            rw [pflKept]
        · obtain ⟨money, legs, record⟩ := left l member
          unfold positions at legs ⊢
          unfold free portfolioAt at record ⊢
          rw [next l member] at legs record
          exact ⟨money, legs, record⟩
      · intro k noPfl noTo noVault
        simp only [List.map_cons, List.mem_cons, not_or] at noPfl noTo
        rw [others k noPfl.2 noTo.2 noVault]
        exact same k noPfl.1 noTo.1 noVault

/-- **Everybody can take their money out at the same time.** -/
theorem everybodyCanLeave : EverybodyCanLeave := fun _ _ _ leavers reached is only order =>
  everybodyCanLeave_of_payable leavers (payable reached is only order)

end Percolator.Core.Proofs.EverybodyOut

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.EverybodyOut."
