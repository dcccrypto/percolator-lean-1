import Percolator.Core.Proofs.EverybodyOut
import Percolator.Core.Proofs.ExitRelease
import Percolator.Core.Proofs.RowTables

/-! # Everybody gets out of a dead market

`NobodyStuckEver` says that nobody can hold up the release of a dead market, and `EverybodyCanLeave` that everybody
without an open position can take their money out. Here they are joined (#429): all holders of a dead market get their
money. The way out of `ExitRelease.lean` keeps what a withdrawal needs (`Exit.Kept`). -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.EverybodyOut
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Never (vaultOf)
open Percolator.Core.Audit.Exit (Unsigned DeadMarket Holders Released PaidOut NoGainCut free Leave asking paidTo
  TokenInOrder CanReceive Leavers NoOpenPosition EverybodyLeavesADeadMarket)

/-- The way out leaves everything that the withdrawals need. -/
theorem release_leaves_the_rest {dep : Deployment} {c : Chain} {dex mkt : Pubkey} {holders : List Pubkey}
    (dead : DeadMarket dep c dex mkt) (all : Holders c dep.progId dex mkt holders)
    (here : ∀ p ∈ holders, ∀ l ∈ positions c p, l.market = mkt) (order : TokenInOrder c dex) {later : UInt64}
    (le : c.slot ≤ later) (gap : c.slot < later ∨ Audit.Exit.WoundDownBefore c mkt) :
    ∃ first calls c₀ c₁, first ≤ 1 ∧ first + calls ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c first c₀ ∧
      Unsigned dep.progId { c₀ with slot := later } calls c₁ ∧
      Released c₁ dep.progId dex mkt ∧ (NoGainCut c mkt holders → PaidOut c c₁ mkt holders fun _ => 0) ∧
      Payable c₁ dep.progId dex (vaultOf c dex) ∧ c₁.slot = later ∧
      (∀ p ∈ holders, PortfolioOf c₁ dep.progId dex p ∧ positions c₁ p = [] ∧
        (portfolioAt c₁ p).owner = (portfolioAt c p).owner) ∧
      ∀ k, ¬ MarketOf c dep.progId dex k → ¬ PortfolioOf c dep.progId dex k →
        c₁.acctOrEmpty k = c.acctOrEmpty k := by
  obtain ⟨reached, is, only, few, sizes, isMkt, state⟩ := dead
  obtain ⟨once, each, covered⟩ := all
  have ready := Exit.reachedReady Never.opsStep reached is only few sizes
  obtain ⟨first, calls, c₀, c₁, one, small, run, after, ready₁, kept, isM, resolved, gone, ratio, fixed, floor⟩ :=
    Exit.wayOut Exit.keepsCounts c dep.progId dex mkt _ holders ready.sane ready.exact ready.backed ready.token few is
      sizes isMkt state once each covered later le gap
      (Never.reached_notAhead MarketEach.marketOpSteps reached dex mkt isMkt)
      fun p member l inside other => absurd (here p member l inside) other
  have was := payable reached is only order
  have same : ∀ k size, (c.acctOrEmpty k).data.size = size → size ≠ Rec.Market.size.toNat →
      size ≠ Rec.Portfolio.accountSize.toNat → c₁.acctOrEmpty k = c.acctOrEmpty k := fun k size has a b =>
    kept.others k (fun m => a (has.symm.trans m.2.1)) fun p => b (has.symm.trans p.2.1)
  have dexSame := same dex _ is.2.1 (by decide) (by decide)
  have dexNow : dexAt c₁ dex = dexAt c dex := by
    unfold dexAt
    rw [dexSame]
  have vaultNow : vaultOf c₁ dex = vaultOf c dex := congrArg (·.vaultPda) dexNow
  have vaultSame : c₁.acctOrEmpty (vaultOf c dex) = c.acctOrEmpty (vaultOf c dex) :=
    same _ 165 ready.token (by decide) (by decide)
  have mintSame := same (dexAt c dex).quoteMint 82 order.mint.2.1 (by decide) (by decide)
  refine ⟨first, calls, c₀, c₁, one, small, run, after, ⟨isM, resolved, gone⟩, fun room => ?_, ?_, kept.slot,
    fun p member => ?_, kept.others⟩
  · refine ⟨(fixed room).1, (fixed room).2, ratio, fun p member => ?_⟩
    have none : Exit.lockAtRisk c p = 0 := Exit.lockAtRisk_dead (here p member) fun ⟨on, young⟩ => by
      rcases state with winding | ⟨-, stale⟩
      · exact absurd (on.symm.trans winding) (by decide)
      · exact absurd young.2 (Nat.not_le.mpr stale)
    have low := floor room p member
    omega
  · refine ⟨?_, vaultNow, ready₁.sane, ready₁.backed, ?_, ?_, ?_, ⟨?_, ?_, ?_, ready₁.sizes⟩⟩
    · unfold DexOf at is ⊢
      rwa [dexSame]
    · have usable := was.usable
      unfold Headline.VaultIsThere at usable ⊢
      unfold vaultOf at vaultSame
      dsimp only at usable ⊢
      rw [dexNow, vaultSame]
      exact usable
    · rw [vaultSame]
      exact was.lives
    · rw [dexNow]
      exact was.address
    · dsimp only
      rw [dexNow, mintSame]
      exact order.mint
    · rw [vaultNow, vaultSame]
      exact order.vault
    · rw [vaultNow, vaultSame]
      exact order.unfrozen
  · have isNow := (kept.portfolio p).mpr (each p member)
    refine ⟨isNow, List.eq_nil_iff_forall_not_mem.mpr fun l has => ?_, kept.owner p (each p member)⟩
    obtain ⟨before, had, market⟩ := kept.legs p (each p member) l has
    exact gone p isNow l has (market ▸ here p member before had)

/-- Who has nothing is not asked to name an account, and adds nothing to one. -/
private theorem paidTo_asking (c : Chain) (leavers : Leavers) (k : Pubkey) :
    paidTo c (asking c leavers) k = paidTo c leavers k := by
  induction leavers with
  | nil => rfl
  | cons first rest ih =>
    obtain ⟨p, to⟩ := first
    by_cases empty : free c p = 0
    · rw [show asking c ((p, to) :: rest) = asking c rest from List.filter_cons_of_neg (by simpa using empty), ih,
        paidTo_cons, empty, ite_self, Nat.zero_add]
    · rw [show asking c ((p, to) :: rest) = (p, to) :: asking c rest from
        List.filter_cons_of_pos (decide_eq_true empty), paidTo_cons, paidTo_cons, ih]

private theorem paidTo_le (c : Chain) (leavers : Leavers) (k : Pubkey) :
    paidTo c leavers k ≤ (leavers.map fun l => free c l.1).sum := by
  induction leavers with
  | nil => exact Nat.le_refl _
  | cons first rest ih =>
    rw [paidTo_cons, List.map_cons, List.sum_cons]
    split <;> omega

theorem everybodyLeavesADeadMarket : EverybodyLeavesADeadMarket := by
  intro dep c dex mkt holders into later dead all le gap here order can leavers
  obtain ⟨first, calls, c₀, c₁, one, small, run, after, released, paid, ready, slot, held, same⟩ :=
    release_leaves_the_rest dead all here order le gap
  have once := all.1
  have each := all.2.1
  have names : leavers.map (·.1) = holders := by simp [leavers, Function.comp_def]
  have member : ∀ l ∈ leavers, l.1 ∈ holders ∧ l.2 = into l.1 := fun l inside => by
    obtain ⟨p, mem, rfl⟩ := List.mem_map.mp inside
    exact ⟨mem, rfl⟩
  -- the account that a holder names is as it was, and takes all that the vault holds
  have token : ∀ p ∈ holders, c₁.acctOrEmpty (into p) = c.acctOrEmpty (into p) := fun p mem => by
    have size : (c.acctOrEmpty (into p)).data.size = 165 := (can p mem).1.token.1.2.1
    exact same _ (fun m => absurd (size.symm.trans m.2.1) (by decide)) fun pf =>
      absurd (size.symm.trans pf.2.1) (by decide)
  have held_le : (leavers.map fun l => free c₁ l.1).sum ≤ tokens c (vaultOf c dex) := by
    have backed := ready.backed holders once
    have vaultSame : tokens c₁ (vaultOf c dex) = tokens c (vaultOf c dex) := by
      have size : (c.acctOrEmpty (vaultOf c dex)).data.size = 165 :=
        (Exit.reachedReady Never.opsStep dead.1 dead.2.1 dead.2.2.1 dead.2.2.2.1 dead.2.2.2.2.1).token
      unfold tokens
      rw [same _ (fun m => absurd (size.symm.trans m.2.1) (by decide)) fun pf =>
        absurd (size.symm.trans pf.2.1) (by decide)]
    have each_le : ∀ ks : List Pubkey, (∀ p ∈ ks, p ∈ holders) →
        (ks.map (free c₁)).sum ≤ owedByAll c₁ dep.progId dex ks := fun ks => by
      induction ks with
      | nil => exact fun _ => Nat.le_refl _
      | cons p rest ih =>
        intro inside
        have one : free c₁ p ≤ owedBy c₁ dep.progId dex p := by
          rw [Booked.owedBy_portfolio (held p (inside p (.head _))).1, ite_eq_left rfl]
          exact Nat.le_add_right ..
        exact Nat.add_le_add one (ih fun q m => inside q (.tail _ m))
    have total := Nat.le_trans (each_le holders fun _ m => m) (vaultSame ▸ backed)
    rw [← names, List.map_map] at total
    exact total
  obtain ⟨c', leave, slot', got, -, left, others⟩ := everybodyCanLeave_of_payable leavers ready
    (names.symm ▸ once) (fun l inside => by
      obtain ⟨mem, -⟩ := member l inside
      refine ⟨(held _ mem).1, fun leg has => ?_⟩
      rw [(held _ mem).2.1] at has
      exact absurd has List.not_mem_nil) fun l inside => by
      have inside := (List.mem_filter.mp inside).1
      obtain ⟨mem, named⟩ := member l inside
      obtain ⟨⟨isToken, lives, differ⟩, fits⟩ := can _ mem
      have dexNow : dexAt c₁ dex = dexAt c dex := by
        unfold dexAt
        rw [same dex (fun m => absurd (dead.2.1.2.1.symm.trans m.2.1) (by decide)) fun pf =>
          absurd (dead.2.1.2.1.symm.trans pf.2.1) (by decide)]
      rw [named, paidTo_asking]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [token _ mem, dexNow]
        exact isToken
      · rw [token _ mem]
        exact lives
      · rw [dexNow, (held _ mem).2.2, show vaultOf c₁ dex = vaultOf c dex from congrArg (·.vaultPda) dexNow]
        exact differ
      · have now : tokens c₁ (into l.1) = tokens c (into l.1) := by
          unfold tokens
          rw [token _ mem]
        have := Nat.le_trans (paidTo_le c₁ leavers (into l.1)) held_le
        omega
  refine ⟨first, calls, c₀, c₁, c', one, small, run, after, released, paid, leave, slot'.trans slot, fun p mem => ?_⟩
  have inside : (p, into p) ∈ leavers := List.mem_map_of_mem mem
  obtain ⟨money, legs, -⟩ := left _ inside
  have locked : (portfolioAt c₁ p).totalLockedMm = 0 :=
    (nothing_locked ready.sane (held p mem).1 fun l has => by
      rw [(held p mem).2.1] at has
      exact absurd has List.not_mem_nil).1
  refine ⟨legs.trans (held p mem).2.1, money, ?_, ?_⟩
  · unfold Headline.money free
    rw [locked]
    rfl
  have now : tokens c₁ (into p) = tokens c (into p) := by
    unfold tokens
    rw [token p mem]
  rw [← now, ← paidTo_asking]
  by_cases named : into p ∈ (asking c₁ leavers).map (·.2)
  · obtain ⟨l, asks, eq⟩ := List.mem_map.mp named
    exact eq ▸ got l asks
  · have none : paidTo c₁ (asking c₁ leavers) (into p) = 0 := by
      unfold paidTo
      rw [List.filter_eq_nil_iff.mpr fun l asks => by
        simpa using fun eq => named (List.mem_map.mpr ⟨l, asks, eq⟩)]
      rfl
    have token_ := (can p mem).1.token.1.2.1
    rw [none, Nat.add_zero]
    unfold tokens
    rw [others (into p) (fun m => ?_) named fun eq => ?_]
    · rw [names] at m
      have pfl := (each _ m).2.1
      exact absurd (token_.symm.trans pfl) (by decide)
    · have differ := (can p mem).1.differ
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at differ
      exact differ.2.2.2.1.2.1 eq

end Percolator.Core.Proofs.EverybodyOut

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.EverybodyOut."
