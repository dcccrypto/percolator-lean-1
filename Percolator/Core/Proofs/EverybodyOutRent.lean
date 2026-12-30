import Percolator.Core.Proofs.EverybodyOutOne
import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.StoryEverybodyOut

/-!
# An empty portfolio can always be closed by its owner

The sentence is `OwnerCanAlwaysClose` (`Audit/Exit.lean`): the withdrawal of `one_leaves` asks for everything without
naming an amount, and Op 19 follows. `cleoGetsHerSol` meets the premises on a chain that the program reached.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.EverybodyOutRent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Never (vaultOf)
open Percolator.Core.Audit.Exit
open Percolator.Core.Proofs.EverybodyOut (Payable payable one_leaves)

/-- Every place of a portfolio without positions is free. -/
private theorem places_free {c : Chain} {p : Pubkey} (none_ : positions c p = []) (j : Nat) (small : j < 8) :
    (positionIn (c.acctOrEmpty p).data j).active = 0 := by
  refine Decidable.byContradiction fun taken => ?_
  have member : positionIn (c.acctOrEmpty p).data j ∈ positions c p :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_range.mpr small), decide_eq_true taken⟩
  rw [none_] at member
  exact List.not_mem_nil member

private theorem sum_zero {data : ByteArray} (f : Rec.Leg → UInt64)
    (gone : ∀ j < 8, (positionIn data j).active = 0) : sumOf f data = 0 := by
  unfold sumOf
  rw [List.map_congr_left (g := fun _ => 0) fun j small => by
    dsimp only
    exact ite_eq_left (gone j (List.mem_range.mp small))]
  decide

/-- The owner of `p` closes it. -/
private def closeCall {c : Chain} {p : Pubkey} (pid : Pubkey)
    (sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (apart : p ≠ (portfolioAt c p).owner) : OwnerOps.ClosePfl where
  c := c
  pid := pid
  sg := [(portfolioAt c p).owner]
  ix := closeIt
  metas := [⟨p, true⟩, ⟨(portfolioAt c p).owner, true⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl _
  fits := ConstructiveChainAuto.LocalTxSetup.bounds (progId := pid) ⟨fun _ _ => sizes _, by
    change 2 ≤ MAX_TX_ACCOUNTS
    decide, by
    change 1 ≤ PACKET_DATA_SIZE
    decide, by simp [apart]⟩
  opcode := ⟨by
    change 0 < 1
    decide, rfl⟩
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- A portfolio without money and without positions is closed, and its SOL is the owner's. -/
private theorem closes {c : Chain} {pid dex vault p : Pubkey} (ready : Payable c pid dex vault)
    (is : PortfolioOf c pid dex p) (none_ : positions c p = []) (empty : free c p = 0)
    (apart : p ≠ (portfolioAt c p).owner)
    (room : (c.acctOrEmpty (portfolioAt c p).owner).lamports.toNat + (c.acctOrEmpty p).lamports.toNat < 2 ^ 64) :
    ∃ d : OwnerOps.ClosePfl, d.c = c ∧ d.pid = pid ∧ d.pfl.key = p ∧ d.owner.key = (portfolioAt c p).owner ∧
      d.sg = [(portfolioAt c p).owner] ∧ d.ix = closeIt ∧ d.ok := by
  refine ⟨closeCall pid ready.order.sizes apart, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have free_ := places_free none_
  obtain ⟨locked, margin, initial, -⟩ := (ready.sane.2.1 p is).1
  have zero (f : Rec.Leg → UInt64) : sumOf f (c.acctOrEmpty p).data = 0 := sum_zero f free_
  have nodup : ((closeCall pid ready.order.sizes apart).metas.map (·.key)).Nodup := by
    change [p, (portfolioAt c p).owner].Nodup
    simp [apart]
  refine OwnerOps.portfolio_works _ ⟨rfl, nodup, rfl, ?_, ?_, List.mem_singleton.mpr rfl,
    ⟨ready.sane.2.2.2 p (.inr (.inr is)), is.1, is.2.1, is.2.2.1⟩, rfl, UInt64.toNat_inj.mp empty,
    UInt64.toNat_inj.mp (locked.trans (zero _)), UInt64.toNat_inj.mp (margin.trans (zero _)),
    UInt64.toNat_inj.mp (initial.trans (zero _)), free_, room⟩
  · change metaIsWritable [⟨p, true⟩, ⟨(portfolioAt c p).owner, true⟩] p = true
    simp [metaIsWritable]
  · change metaIsWritable [⟨p, true⟩, ⟨(portfolioAt c p).owner, true⟩] (portfolioAt c p).owner = true
    simp [metaIsWritable]

/-- What Op 19 leaves. -/
private theorem closed {d : OwnerOps.ClosePfl} (ok : d.ok) :
    d.after.slot = d.c.slot ∧ (d.after.acctOrEmpty d.pfl.key).lamports = 0 ∧
      (d.after.acctOrEmpty d.pfl.key).data.size = 0 ∧
      (∀ k, k ≠ d.pfl.key → k ≠ d.owner.key → d.after.acctOrEmpty k = d.c.acctOrEmpty k) ∧
      (d.after.acctOrEmpty d.owner.key).lamports.toNat =
        (d.c.acctOrEmpty d.owner.key).lamports.toNat + (d.c.acctOrEmpty d.pfl.key).lamports.toNat := by
  obtain ⟨gone, -, sum, only⟩ := OwnerOps.portfolio_closed d ok
  refine ⟨?_, ?_, (OwnerOps.gone d ok _ gone.2.1 gone.2.2).1, fun k pfl owner =>
    d.after_of_onlyChanges ok only (by simp [pfl, owner]), sum⟩
  · rw [d.after_eq ok]
    unfold removeEmptied Attempt.committed
    split
    all_goals rfl
  · refine Decidable.byContradiction fun lives => lives ?_
    rw [d.after_survivor ok lives]
    exact gone.1

/-- The withdrawal takes no SOL from the portfolio, and it stays the owner's portfolio. -/
private theorem kept {d : Withdraw.Call} (ok : d.ok) {dex : Pubkey} (is : PortfolioOf d.c d.pid dex d.pfl.key) :
    (d.after.acctOrEmpty d.pfl.key).lamports = (d.c.acctOrEmpty d.pfl.key).lamports ∧
      PortfolioOf d.after d.pid dex d.pfl.key := by
  obtain ⟨record, ⟨-, only, -⟩, -, -, owner, size, marker⟩ := Withdraw.yourFreeMoneyPays d ok
  have sol := congrArg ChainAcct.lamports only
  refine ⟨sol, owner, size, marker, ?_⟩
  rw [show portfolioAt d.after d.pfl.key = _ from record]
  exact is.2.2.2

/-- **Nobody can keep my empty portfolio open.** -/
theorem ownerCanAlwaysClose : OwnerCanAlwaysClose := by
  intro dep c dex p to reached there only order is none_ can room owner sol
  have ready := payable reached there only order
  have differ := can.differ
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at differ
  obtain ⟨-, ⟨pOwner, pTo, -, pVault, -⟩, ⟨ownerTo, -, ownerVault, -⟩, -⟩ := differ
  have finish {c₁ : Chain} {vault : Pubkey} (ready₁ : Payable c₁ dep.progId dex vault)
      (is₁ : PortfolioOf c₁ dep.progId dex p) (none₁ : positions c₁ p = []) (empty : free c₁ p = 0)
      (owned : (portfolioAt c₁ p).owner = owner) (slot : c₁.slot = c.slot)
      (emptied : Emptied c c₁ dep.progId dex p to) (paid : tokens c₁ to = tokens c to + free c p)
      (solP : (c₁.acctOrEmpty p).lamports = (c.acctOrEmpty p).lamports)
      (solOwner : c₁.acctOrEmpty owner = c.acctOrEmpty owner) :
      ∃ c₁ c', Emptied c c₁ dep.progId dex p to ∧ ClosedBy c₁ c' dep.progId p owner ∧ c'.slot = c.slot ∧
        tokens c' to = tokens c to + free c p ∧ (c'.acctOrEmpty p).lamports = 0 ∧
        ¬ PortfolioOf c' dep.progId dex p ∧
        (c'.acctOrEmpty owner).lamports.toNat =
          (c.acctOrEmpty owner).lamports.toNat + (c.acctOrEmpty p).lamports.toNat := by
    obtain ⟨d, rfl, pid, rfl, who, signs, data, ok⟩ := closes ready₁ is₁ none₁ empty (owned.symm ▸ pOwner)
      (by rw [owned, solOwner, solP]; exact sol)
    rw [owned] at who signs
    obtain ⟨slot', zero, size, others, sum⟩ := closed ok
    rw [who] at others sum
    refine ⟨d.c, d.after, emptied, ⟨d, rfl, pid, rfl, who, signs, data, ok, rfl⟩, slot'.trans slot, ?_, zero,
      fun still => ?_, ?_⟩
    · rw [← paid]
      unfold tokens
      rw [others to (Ne.symm pTo) (Ne.symm ownerTo)]
    · exact absurd (size.symm.trans still.2.1) (by decide)
    · rw [sum, solOwner, solP]
  by_cases empty : free c p = 0
  · exact finish ready is none_ empty rfl rfl (.inl ⟨empty, rfl⟩) (by rw [empty, Nat.add_zero]) rfl rfl
  · obtain ⟨d, rfl, pid, rfl, rfl, rfl, signs, data, -, ok, ready₁, slot, arrived, -, record, legs, others⟩ :=
      one_leaves ready is (fun l member => by rw [none_] at member; cases member) empty can room
    have kept_ := kept ok (dex := d.dex.key) (pid.symm ▸ is)
    rw [pid] at kept_
    refine finish ready₁ kept_.2 (legs.trans none_) ?_ ?_ slot
      (.inr ⟨d, rfl, pid, rfl, rfl, rfl, signs, data, ok, rfl⟩) arrived kept_.1
      (others owner (Ne.symm pOwner) ownerTo ownerVault)
    · unfold free
      rw [record]
      rfl
    · rw [record]

/-! ### The premises are met -/

open Percolator.Core.Proofs.Story in
/-- Cleo, after the last claim of the crash: her money goes to her token account, the portfolio is gone, and its SOL is
hers. -/
theorem cleoGetsHerSol : 0 < free (chain cleoPaid) cleo ∧ ∃ c', tokens c' cleoTokens =
      tokens (chain cleoPaid) cleoTokens + free (chain cleoPaid) cleo ∧ (c'.acctOrEmpty cleo).lamports = 0 := by
  obtain ⟨_, c', -, -, -, paid, gone, -⟩ := ownerCanAlwaysClose dep (chain cleoPaid) dex cleo cleoTokens
    (reached (way_withMarket.trans way_cleoPaid)) (show _ ∧ _ ∧ _ by decide +kernel) (dex_names_vault ▸ onlyItSigns.1)
    token_in_order (by decide +kernel) (by decide +kernel) (can_receive (cleo, cleoTokens) (by decide))
    (by unfold free; decide +kernel) (by decide +kernel)
  exact ⟨by unfold free; decide +kernel, c', paid, gone⟩

end Percolator.Core.Proofs.EverybodyOutRent

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.EverybodyOutRent."
