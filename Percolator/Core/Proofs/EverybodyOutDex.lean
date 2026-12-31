import Percolator.Core.Proofs.EverybodyOutDexClaim
import Percolator.Core.Proofs.RowTables

/-! # A whole DEX closes, and everybody leaves with their money

`Audit.Exit.EverybodyLeavesADeadMarket` leaves out who has positions in several markets. Here every market of the
holders is dead or resolved, and nobody is left out (percolator-lean#442).

Every market winds down (`EverybodyOutDexWind`), then every holder is settled once and closes all their positions
(`Settle`, `Close`: not market by market, which would refresh a holder once per market and break the bound on the
calls), then every market is resolved and every gain claimed (`Claim`), then everybody withdraws
(`everybodyCanLeave`). `EverybodyOutDexExample.lean` meets the premises. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.EverybodyOutDex
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Exit
open Percolator.Core.Audit.Never (vaultOf)
open Percolator.Core.Proofs.Exit (writable)
open Percolator.Core.Audit.Exact
open ConstructiveChainAuto

/-! ### The steps give the goal -/

private theorem not_record {c : Chain} {pid dex k : Pubkey} {n : Nat} (size : (c.acctOrEmpty k).data.size = n)
    (market : n ≠ Rec.Market.size.toNat) (portfolio : n ≠ Rec.Portfolio.accountSize.toNat) :
    ¬ MarketOf c pid dex k ∧ ¬ PortfolioOf c pid dex k :=
  ⟨fun is => market (size.symm.trans is.2.1), fun is => portfolio (size.symm.trans is.2.1)⟩

private theorem sum_filter_le (f : Pubkey × Pubkey → Bool) (g : Pubkey × Pubkey → Nat) (l : List (Pubkey × Pubkey)) :
    ((l.filter f).map g).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · simp only [List.map_cons, List.sum_cons]
      omega
    · omega

private theorem sum_map_le {α : Type} (f g : α → Nat) (l : List α) (each : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have first := each a List.mem_cons_self
    have rest := ih fun x m => each x (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem paid_asking (c : Chain) (leavers : Leavers) (k : Pubkey) :
    paidTo c (asking c leavers) k = paidTo c leavers k := by
  unfold paidTo asking
  induction leavers with
  | nil => rfl
  | cons a l ih =>
    by_cases zero : free c a.1 = 0
    · by_cases to : a.2 = k <;> simp [zero, to] at ih ⊢ <;> exact ih
    · by_cases to : a.2 = k <;> simp [zero, to] at ih ⊢ <;> exact ih

theorem everybodyLeavesTheDex : EverybodyLeavesTheDex := by
  intro dep c dex markets holders into later reached there only few order over holding receive le gap leavers
  obtain ⟨once, are, all, inside⟩ := holding
  have ready : Proofs.Exit.Ready c dep.progId dex (vaultOf c dex) :=
    Proofs.Exit.reachedReady Proofs.Never.opsStep reached there only few order.sizes
  have pay : Proofs.EverybodyOut.Payable c dep.progId dex (vaultOf c dex) :=
    Proofs.EverybodyOut.payable reached there only order
  have marketsAre : ∀ m ∈ markets, MarketOf c dep.progId dex m := fun m member => by
    rcases over.2 m member with dead | resolved
    · exact dead.2.2.2.2.2.1
    · exact resolved.1
  -- step 1
  obtain ⟨n₁, c₀, few₁, path₁, ready₀, way₀, same₀, market₀⟩ :=
    wind_all (holders := holders) ready there rfl over
  -- the later slot
  obtain ⟨c₁, shifted⟩ : ∃ e, e = { c₀ with slot := later } := ⟨_, rfl⟩
  have ready₁ : Proofs.Exit.Ready c₁ dep.progId dex (vaultOf c dex) :=
    shifted ▸ ready₀.later (way₀.slot ▸ le)
  have way₁ : Way { c with slot := later } c₁ dep.progId dex holders := by
    rw [shifted]
    exact ⟨rfl, way₀.markets, way₀.portfolios, way₀.apart, way₀.bystanders, way₀.owners⟩
  have same₁ : ∀ k, PortfolioOf c dep.progId dex k → c₁.acctOrEmpty k = c.acctOrEmpty k := by
    rw [shifted]
    exact same₀
  have market₁ : ∀ m ∈ markets, marketAt c₁ m = { marketAt c m with
      status := if (marketAt c m).status = STATUS_RESOLVED then STATUS_RESOLVED else STATUS_WINDDOWN
      windDownSlot := if (marketAt c m).status = STATUS_ACTIVE then c.slot else (marketAt c m).windDownSlot } := by
    rw [shifted]
    exact market₀
  have dexOf {d : Chain} (way : Way { c with slot := later } d dep.progId dex holders) :
      d.acctOrEmpty dex = c.acctOrEmpty dex ∧ DexOf d dep.progId dex := by
    have is : d.acctOrEmpty dex = c.acctOrEmpty dex := by
      refine way.apart dex (fun m => ?_) (fun p => ?_)
      · have := there.2.2.symm.trans m.2.2.1
        revert this
        decide
      · have := there.2.2.symm.trans p.2.2.1
        revert this
        decide
    exact ⟨is, by unfold DexOf at there ⊢; rw [is]; exact there⟩
  have positions₁ : ∀ p, PortfolioOf c dep.progId dex p → positions c₁ p = positions c p := fun p is => by
    unfold positions
    rw [same₁ p is]
  have over₁ : ∀ m ∈ markets, MarketOf c₁ dep.progId dex m ∧
      ((marketAt c₁ m).status = STATUS_WINDDOWN ∨ (marketAt c₁ m).status = STATUS_RESOLVED) := by
    intro m member
    refine ⟨(way₁.markets m).mpr (marketsAre m member), ?_⟩
    rw [market₁ m member]
    dsimp only
    split
    · exact .inr rfl
    · exact .inl rfl
  -- step 2
  obtain ⟨n₂, c₂, few₂, path₂, ready₂, way₂, holder₂, market₂⟩ :=
    settle_all (markets := markets) holders ready₁ (dexOf way₁).2 once
      (fun p held => (way₁.portfolios p).mpr (are p held)) over₁
      (fun p held l member => inside p held l (positions₁ p (are p held) ▸ member))
  have way₁₂ := way₁.trans way₂
  have empty₂ : ∀ p, PortfolioOf c dep.progId dex p → p ∉ holders → positions c₂ p = [] := fun p is out => by
    have was : positions c p = [] := Classical.byContradiction fun some => out (all p is some)
    unfold positions at was ⊢
    rw [way₁₂.bystanders p is out]
    exact was
  have over₂ : ∀ m ∈ markets, MarketOf c₂ dep.progId dex m ∧
      ((marketAt c₂ m).status = STATUS_WINDDOWN ∨ (marketAt c₂ m).status = STATUS_RESOLVED) := fun m member =>
    ⟨(way₁₂.markets m).mpr (marketsAre m member), (market₂ m member).2.1⟩
  have slot₂ : c₂.slot = later := way₁₂.slot
  have down₂ : ∀ m ∈ markets, (marketAt c₂ m).status = (marketAt c₁ m).status ∧
      (marketAt c₂ m).windDownSlot = (marketAt c₁ m).windDownSlot := fun m member => by
    refine (market₂ m member).1 fun active => ?_
    rcases (over₁ m member).2 with w | r
    · exact absurd (w.symm.trans active) (by decide)
    · exact absurd (r.symm.trans active) (by decide)
  have dated : ∀ m ∈ markets, (marketAt c₂ m).status = STATUS_WINDDOWN → (marketAt c₂ m).windDownSlot < c₂.slot := by
    intro m member winding
    rw [(down₂ m member).1] at winding
    rw [(down₂ m member).2, slot₂]
    rw [market₁ m member] at winding ⊢
    change (if (marketAt c m).status = STATUS_RESOLVED then STATUS_RESOLVED else STATUS_WINDDOWN) =
      STATUS_WINDDOWN at winding
    change (if (marketAt c m).status = STATUS_ACTIVE then c.slot else (marketAt c m).windDownSlot) < later
    have unresolved : (marketAt c m).status ≠ STATUS_RESOLVED := fun r => by
      rw [ite_eq_left r] at winding
      exact absurd winding (by decide)
    split
    · next active =>
      rcases gap with next | before
      · exact next
      rcases before m member with r | ⟨w, -⟩
      · exact absurd r unresolved
      · exact absurd (active.symm.trans w) (by decide)
    · next idle =>
      have winding' : (marketAt c m).status = STATUS_WINDDOWN := by
        rcases over.2 m member with dead | resolved
        · exact dead.2.2.2.2.2.2.resolve_right fun a => idle a.1
        · exact absurd resolved.2 unresolved
      rcases gap with next | before
      · exact UInt64.lt_of_le_of_lt
          (Proofs.Never.reached_notAhead Proofs.MarketEach.marketOpSteps reached dex m (marketsAre m member) winding')
          next
      rcases before m member with r | ⟨-, was⟩
      · exact absurd r unresolved
      · exact UInt64.lt_of_lt_of_le was le
  -- step 3
  obtain ⟨n₃, c₃, few₃, path₃, ready₃, way₃, same₃, market₃⟩ :=
    resolve_all (holders := holders) ready₂ (dexOf way₁₂).2 over.1 over₂ (fun p is l member _ => by
      have isC : PortfolioOf c dep.progId dex p := (way₁₂.portfolios p).mp is
      by_cases held : p ∈ holders
      · exact ((holder₂ p held).1 l member).1
      · rw [empty₂ p isC held] at member
        exact absurd member List.not_mem_nil) dated
  have way₁₃ := way₁₂.trans way₃
  have portfolio₃ : ∀ p, PortfolioOf c dep.progId dex p → c₃.acctOrEmpty p = c₂.acctOrEmpty p := fun p is =>
    same₃ p ((way₁₂.portfolios p).mpr is)
  have positions₃ : ∀ p, PortfolioOf c dep.progId dex p → positions c₃ p = positions c₂ p := fun p is => by
    unfold positions
    rw [portfolio₃ p is]
  -- step 4
  obtain ⟨n₄, c₄, few₄, path₄, ready₄, way₄, holder₄, market₄⟩ :=
    claim_all (markets := markets) (holders := holders) ready₃ (dexOf way₁₃).2 once over.1
      (fun p held => (way₁₃.portfolios p).mpr (are p held))
      (fun p is some => by
        have isC : PortfolioOf c dep.progId dex p := (way₁₃.portfolios p).mp is
        refine Classical.byContradiction fun out => some ?_
        rw [positions₃ p isC, empty₂ p isC out])
      (fun m member => ⟨(way₁₃.markets m).mpr (marketsAre m member), (market₃ m member).1⟩)
      (fun p held l member => (holder₂ p held).2.1 l (positions₃ p (are p held) ▸ member))
      (fun p held => by
        unfold Flat
        rw [positions₃ p (are p held)]
        exact (holder₂ p held).1)
  have way := way₁₃.trans way₄
  have path := unsigned_trans (unsigned_trans path₂ path₃) path₄
  -- every market is released
  have released : ∀ m ∈ markets, Released c₄ dep.progId dex m := fun m member => by
    refine ⟨(way.markets m).mpr (marketsAre m member), (market₄ m member).1, fun p is l legs => ?_⟩
    have isC := (way.portfolios p).mp is
    by_cases held : p ∈ holders
    · rw [(holder₄ p held).1] at legs
      exact absurd legs List.not_mem_nil
    · have : positions c₄ p = positions c₂ p := by
        unfold positions
        rw [way₄.bystanders p ((way₁₃.portfolios p).mpr isC) held, portfolio₃ p isC]
      rw [this, empty₂ p isC held] at legs
      exact absurd legs List.not_mem_nil
  -- the money
  have money : (∀ m ∈ markets, NoGainCut c m holders) →
      (∀ m ∈ markets, (marketAt c m).status ≠ STATUS_RESOLVED →
        (marketAt c₄ m).resolvedDen.toNat = owedThen c m holders ∧
        min (marketAt c m).realizedPool.toNat (owedThen c m holders) ≤ (marketAt c₄ m).resolvedNum.toNat) ∧
      ∀ p ∈ holders, Headline.money c p + gainsPaid c c₄ markets p ≤ Headline.money c₄ p + lossNow c p := by
    intro uncut
    have booked₁ : ∀ p ∈ holders, ∀ m, gainNow c₁ m p = gainNow c m p ∧ gainKept c₁ m p = gainKept c m p ∧
        lossNow c₁ p = lossNow c p := by
      intro p held m
      have legs := positions₁ p (are p held)
      have each : ∀ l ∈ positions c p, Headline.booked c₁ l = Headline.booked c l := fun l member => by
        unfold Headline.booked Headline.result
        rw [market₁ _ (inside p held l member)]
        rfl
      refine ⟨?_, by unfold gainKept; rw [legs], ?_⟩
      · unfold gainNow
        rw [legs]
        exact congrArg List.sum (List.map_congr_left fun l member => by
          rw [each l (List.mem_filter.mp member).1])
      · unfold lossNow
        rw [legs]
        exact congrArg List.sum (List.map_congr_left fun l member => by rw [each l member])
    have money₁ : ∀ p ∈ holders, Headline.money c₁ p = Headline.money c p := fun p held => by
      unfold Headline.money portfolioAt
      rw [same₁ p (are p held)]
    have uncut₁ : ∀ m ∈ markets, NoGainCut c₁ m holders := by
      intro m member
      have old := uncut m member
      unfold NoGainCut at old ⊢
      have owed : (marketAt c₁ m).totalPosPnl = (marketAt c m).totalPosPnl := by rw [market₁ m member]
      rw [owed]
      refine Nat.le_trans (Nat.add_le_add_left (Nat.le_of_eq ?_) _) old
      refine congrArg List.sum (List.map_congr_left fun p held => ?_)
      rw [positions₁ p (are p held)]
      refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
      rw [market₁ m member]
      rfl
    -- what step 2 gives, said for `c`
    have books : ∀ m ∈ markets, (∀ p ∈ holders, gainKept c₂ m p = gainNow c m p) ∧
        (marketAt c₂ m).totalPosPnl.toNat = owedThen c m holders := by
      intro m member
      obtain ⟨kept, sum⟩ := (market₂ m member).2.2.2.2 (uncut₁ m member)
      refine ⟨fun p held => (kept p held).trans (booked₁ p held m).1, ?_⟩
      have owed : (marketAt c₁ m).totalPosPnl = (marketAt c m).totalPosPnl := by rw [market₁ m member]
      have nowSum : holders.map (gainNow c₁ m) = holders.map (gainNow c m) :=
        List.map_congr_left fun p held => (booked₁ p held m).1
      have keptSum : holders.map (gainKept c₁ m) = holders.map (gainKept c m) :=
        List.map_congr_left fun p held => (booked₁ p held m).2.1
      rw [owed, nowSum, keptSum] at sum
      unfold owedThen
      omega
    refine ⟨fun m member active => ?_, fun p held => ?_⟩
    · have winding : (marketAt c₂ m).status = STATUS_WINDDOWN := by
        rw [(down₂ m member).1, market₁ m member]
        exact ite_eq_right active
      obtain ⟨den, num⟩ := (market₃ m member).2.2 winding
      rw [(market₄ m member).2.2, (market₄ m member).2.1, den, num, ← (books m member).2]
      refine ⟨rfl, ?_⟩
      have pool : (marketAt c m).realizedPool.toNat ≤ (marketAt c₂ m).realizedPool.toNat := by
        have := (market₂ m member).2.2.2.1
        have old : (marketAt c₁ m).realizedPool = (marketAt c m).realizedPool := by rw [market₁ m member]
        rwa [old] at this
      have min_is (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
        rcases UInt64.le_total a b with h | h
        · have h' := UInt64.le_iff_toNat_le.mp h
          rw [show min a b = a from ite_eq_left h]
          omega
        · have h' := UInt64.le_iff_toNat_le.mp h
          by_cases e : a ≤ b
          · rw [show min a b = a from ite_eq_left e]
            have := UInt64.le_iff_toNat_le.mp e
            omega
          · rw [show min a b = b from ite_eq_right e]
            omega
      rw [min_is]
      omega
    · have two := (holder₂ p held).2.2
      rw [money₁ p held, (booked₁ p held dex).2.2] at two
      have four := (holder₄ p held).2.2
      have three : Headline.money c₃ p = Headline.money c₂ p := by
        unfold Headline.money portfolioAt
        rw [portfolio₃ p (are p held)]
      have gains : gainsPaid c c₄ markets p = (markets.map fun m =>
          gainKept c₃ m p * (marketAt c₃ m).resolvedNum.toNat / (marketAt c₃ m).resolvedDen.toNat).sum := by
        refine congrArg List.sum (List.map_congr_left fun m member => ?_)
        have kept : gainKept c₃ m p = gainNow c m p := by
          rw [← (books m member).1 p held]
          unfold gainKept
          rw [positions₃ p (are p held)]
        rw [kept, (market₄ m member).2.1, (market₄ m member).2.2]
      rw [gains]
      omega
  -- everybody withdraws
  have apartToken {k : Pubkey} {n : Nat} (size : (c.acctOrEmpty k).data.size = n) (is : n = 165 ∨ n = 82) :
      c₄.acctOrEmpty k = c.acctOrEmpty k := by
    obtain ⟨m, p⟩ := not_record (pid := dep.progId) (dex := dex) size
      (by rcases is with rfl | rfl <;> decide) (by rcases is with rfl | rfl <;> decide)
    exact way.apart k m p
  have dexSame := (dexOf way).1
  have dexAt_same : dexAt c₄ dex = dexAt c dex := by
    unfold dexAt
    rw [dexSame]
  have vaultSame : vaultOf c₄ dex = vaultOf c dex := by
    unfold vaultOf
    rw [dexAt_same]
  have vaultAcct : c₄.acctOrEmpty (vaultOf c dex) = c.acctOrEmpty (vaultOf c dex) :=
    apartToken ready.token (.inl rfl)
  have mintAcct : c₄.acctOrEmpty (dexAt c dex).quoteMint = c.acctOrEmpty (dexAt c dex).quoteMint :=
    apartToken order.mint.2.1 (.inr rfl)
  have intoAcct : ∀ p ∈ holders, c₄.acctOrEmpty (into p) = c.acctOrEmpty (into p) := fun p held => by
    have token := (receive p held).1.token.1
    refine apartToken (n := 165) ?_ (.inl rfl)
    exact token.2.1
  have tokensSame {d : Chain} {k : Pubkey} (same : d.acctOrEmpty k = c.acctOrEmpty k) : tokens d k = tokens c k := by
    unfold tokens
    rw [same]
  have pay₄ : Proofs.EverybodyOut.Payable c₄ dep.progId dex (vaultOf c dex) := by
    refine ⟨(dexOf way).2, vaultSame, ready₄.sane, ready₄.backed, ?_, ?_, ?_, ?_⟩
    · have usable := pay.usable
      unfold Headline.VaultIsThere at usable ⊢
      dsimp only at usable ⊢
      rw [dexAt_same, show c₄.acctOrEmpty (dexAt c dex).vaultPda = c.acctOrEmpty (dexAt c dex).vaultPda from vaultAcct]
      exact usable
    · rw [vaultAcct]
      exact pay.lives
    · rw [dexAt_same]
      exact pay.address
    · refine ⟨?_, ?_, ?_, ready₄.sizes⟩
      · rw [dexAt_same, mintAcct]
        exact order.mint
      · rw [vaultSame, vaultAcct]
        exact order.vault
      · rw [vaultSame, vaultAcct]
        exact order.unfrozen
  have free₄ : ∀ p ∈ holders, free c₄ p = Headline.money c₄ p := fun p held => by
    unfold free Headline.money
    rw [(holder₄ p held).2.1]
    rfl
  have firsts : leavers.map (·.1) = holders := by
    simp [leavers, List.map_map, Function.comp_def]
  have of_leaver : ∀ l ∈ leavers, l.1 ∈ holders ∧ l.2 = into l.1 := fun l member => by
    obtain ⟨p, held, rfl⟩ := List.mem_map.mp member
    exact ⟨held, rfl⟩
  have room : ∀ k, paidTo c₄ leavers k ≤ tokens c₄ (vaultOf c dex) := fun k => by
    refine Nat.le_trans (sum_filter_le _ _ _) ?_
    have each : (leavers.map fun l => free c₄ l.1) = holders.map (free c₄) := by
      simp [leavers, List.map_map, Function.comp_def]
    rw [each]
    refine Nat.le_trans (sum_map_le _ _ _ fun p held => ?_) (ready₄.backed holders once)
    have is : PortfolioOf c₄ dep.progId dex p := (way.portfolios p).mpr (are p held)
    have other : ¬ MarketOf c₄ dep.progId dex p := fun m => by
      have := is.2.2.1.symm.trans m.2.2.1
      revert this
      decide
    unfold owedBy
    dsimp only
    rw [ite_eq_right other, ite_eq_left is]
    exact Nat.le_add_right _ _
  obtain ⟨c', leave, slot', paid, -, gone, others⟩ :=
    Proofs.EverybodyOut.everybodyCanLeave_of_payable leavers pay₄ (firsts.symm ▸ once)
      (fun l member => by
        obtain ⟨held, -⟩ := of_leaver l member
        refine ⟨(way.portfolios _).mpr (are _ held), fun x legs => ?_⟩
        rw [(holder₄ _ held).1] at legs
        exact absurd legs List.not_mem_nil)
      (fun l member => by
        have listed : l ∈ leavers := (List.mem_filter.mp member).1
        obtain ⟨held, to⟩ := of_leaver l listed
        obtain ⟨can, small⟩ := receive l.1 held
        rw [to]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · rw [intoAcct _ held, dexAt_same]
          exact can.token
        · rw [intoAcct _ held]
          exact can.lives
        · rw [dexAt_same, vaultSame, way.owners _ (are _ held)]
          exact can.differ
        · have bound := room (into l.1)
          rw [paid_asking, tokensSame (intoAcct _ held)]
          rw [tokensSame vaultAcct] at bound
          omega)
  refine ⟨n₁, n₂ + n₃ + n₄, c₀, c₄, c', few₁, by omega, path₁, shifted ▸ path, released, money, leave,
    slot'.trans way.slot, fun p held => ?_⟩
  have listed : (p, into p) ∈ leavers := List.mem_map.mpr ⟨p, held, rfl⟩
  obtain ⟨none_, legs, -⟩ := gone _ listed
  refine ⟨legs.trans (holder₄ p held).1, none_, free₄ p held, ?_⟩
  by_cases some_ : ∃ l ∈ asking c₄ leavers, l.2 = into p
  · obtain ⟨l, member, to⟩ := some_
    have := paid l member
    rw [to, paid_asking, tokensSame (intoAcct p held)] at this
    exact this
  · have zero : paidTo c₄ leavers (into p) = 0 := by
      rw [← paid_asking]
      unfold paidTo
      rw [List.filter_eq_nil_iff.mpr fun l member to => some_ ⟨l, member, of_decide_eq_true to⟩]
      rfl
    have notPortfolio : into p ∉ leavers.map (·.1) := by
      rw [firsts]
      intro member
      have size := (are _ member).2.1
      rw [show (c.acctOrEmpty (into p)).data.size = 165 from (receive p held).1.token.1.2.1] at size
      revert size
      decide
    have notTarget : into p ∉ (asking c₄ leavers).map (·.2) := fun member => by
      obtain ⟨l, inside', to⟩ := List.mem_map.mp member
      exact some_ ⟨l, inside', to⟩
    have notVault : into p ≠ vaultOf c dex := fun same => by
      have differ := (receive p held).1.differ
      rw [same] at differ
      simp at differ
    rw [zero, Nat.add_zero]
    refine (tokensSame ?_)
    exact (others _ notPortfolio notTarget notVault).trans (intoAcct p held)


end Percolator.Core.Proofs.EverybodyOutDex

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.EverybodyOutDex."
