import Percolator.Core.Proofs.FundingPriceStep
import Percolator.Core.Proofs.MarketHistory
import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.SaneLimits

/-! **4j** (`Audit.Headline.FundingUnderTheCap`): what funding has taken, plus what is owed at the highest price, grows
by at most the cap for every slot. A price update moves it from what is owed to what is taken, a trade writes down what
was owed, and time adds at most the premium. -/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

namespace Percolator.Core.Proofs.Funding

open Percolator.Core.Audit.Cranks Percolator.Core.Audit.Positions Percolator.Core.Audit.Never
open Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Never Percolator.Core.Proofs.MarketEach Percolator.Core.Proofs.Lend

/-- What the ceiling bounds: what funding has taken, and what is owed at the highest price. -/
private def bill (m : Rec.Market) (side : UInt8) (slot highest : Nat) : Int :=
  fundingTaken m side * (Price.perUnit : Int) + highest * fundingOwedBy m side slot

/-- A call that is not a price update leaves the prices, and at most writes down what is owed. -/
private theorem call_keeps {dep : Deployment} {dex k : Pubkey} {a b : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (reached : Reached Percolator.Core.program dep a) (one : EntryStep dep a (.ours metas sg data calls) b)
    (is : MarketOf a dep.progId dex k) (now : MarketOf b dep.progId dex k)
    (rules : OnlyMarketCounters (marketAt a k) (marketAt b k)) (uncut : Uncut (marketAt a k))
    (side : UInt8) (highest : Nat) (price : (marketAt a k).markPrice.toNat ≤ highest) :
    bill (marketAt b k) side b.slot.toNat highest ≤ bill (marketAt a k) side a.slot.toNat highest := by
  have slot : b.slot = a.slot := one.slot_eq
  have numbered := reached_numbered opsStep reached
  have sane := (reached_sane opsStep reached).2
  rw [slot]
  by_cases priced : byteArrayRead data 0 = IxOp.updateOracle
  · have entry : dep.entrypoint = Percolator.Core.program := reached.1
    have saneAfter := (opsStep dep a b metas sg data calls reached numbered sane one).2 dex
    have all := Pays.of_call Percolator.Core.itself (Q := fun x => x = b →
        bill (marketAt x k) side a.slot.toNat highest ≤ bill (marketAt a k) side a.slot.toNat highest)
      entry priced one (fun d ok pid start _ _ done => by
        have eq : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
          refine d.after_acct ok (.inl ?_)
          rw [done]
          exact saneAfter.2.2.2 k (.inr (.inl now))
        have view : marketAt d.committed k = marketAt d.after k := by
          unfold marketAt
          rw [eq]
        rw [view]
        obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed Cranks.routes_price ok
        have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
        let call : Price := { d with enough := Nat.le_of_eq count.symm }
        have worked : call.ok := ok
        obtain ⟨_, -, -, -, -, only⟩ := Cranks.price_written call worked
        by_cases here : k = call.mkt.key
        · have market : MarketOf call.c call.pid dex call.mkt.key := by
            change MarketOf d.c d.pid dex call.mkt.key
            rw [pid, start, ← here]
            exact is
          have lim := (sane dex).limits _ (by
            rw [← pid, ← start]
            exact market)
          have old : marketAt a k = call.mkt.before := by
            change _ = marketAt d.c call.mkt.key
            rw [start, here]
          have new : marketAt d.after k = call.mkt.after := by
            change _ = marketAt d.after call.mkt.key
            rw [here]
          have lim' : Limits call.mkt.before := by
            rw [← old, here]
            exact lim
          have slots : call.c.slot = a.slot := congrArg Chain.slot start
          rw [old, new, ← slots]
          exact Proofs.FundingPriceStep.price_keeps call lim' worked (old ▸ uncut) side highest (old ▸ price)
        · have same : d.after.acctOrEmpty k = d.c.acctOrEmpty k :=
            call.after_of_onlyChanges worked only fun m => here (List.mem_singleton.mp m)
          have view : marketAt d.after k = marketAt a k := by
            unfold marketAt
            rw [same, start]
          rw [view]
          exact Int.le_refl _) rfl
    exact all
  · have live := (numbered.markets dex k is).1
    have within : Within a b k :=
      (Lend.step ⟨reached, live.1, one⟩ is now).resolve_right fun ⟨_, _, _, _, _, call, signed⟩ => by
        cases call
        exact priced signed.1
    obtain ⟨⟨mark, last, long, short⟩, premium⟩ := within.2 now.2.1
    have cfg : (marketAt b k).fundingCfg = (marketAt a k).fundingCfg ∧
        (marketAt b k).maxMoveBps = (marketAt a k).maxMoveBps := by
      have rules := rules
      unfold OnlyMarketCounters at rules
      rw [rules]
      exact ⟨rfl, rfl⟩
    have taken : fundingTaken (marketAt b k) side = fundingTaken (marketAt a k) side := by
      unfold fundingTaken index
      rw [mark, long, short]
    have owed : fundingOwedBy (marketAt b k) side a.slot.toNat ≤ fundingOwedBy (marketAt a k) side a.slot.toNat := by
      unfold fundingOwedBy
      rcases premium with ⟨ewma, since, due⟩ | ⟨since, due⟩
      · rw [Proofs.FundingOwedAt.same ewma since due last cfg.1 cfg.2]
        exact Int.le_refl _
      · rw [Proofs.FundingOwedAt.stamped since]
        rcases due with zero | kept
        · rw [zero, Int.mul_zero]
          omega
        · rw [kept]
          exact Int.le_refl _
    unfold bill
    rw [taken]
    exact Int.add_le_add_left (Int.mul_le_mul_of_nonneg_left owed (by omega)) _

/-- Time adds at most the largest premium for each slot. -/
private theorem time_keeps {m : Rec.Market} (lim : Limits m) (side : UInt8) {slot later : Nat} (le : slot ≤ later)
    (highest : Nat) : bill m side later highest ≤
      bill m side slot highest + highest * (Funding.top m * (later - slot) : Nat) := by
  have premium : (Funding.premium m).natAbs ≤ Funding.top m := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, most, -⟩ := lim
    exact most
  have grown := Nat.le_trans (Proofs.FundingOwedAt.grows m le) (Nat.mul_le_mul_right _ premium)
  have owed : fundingOwedBy m side later ≤ fundingOwedBy m side slot + (Funding.top m * (later - slot) : Nat) := by
    unfold fundingOwedBy sideSign
    generalize Funding.top m * (later - slot) = most at grown ⊢
    split <;> omega
  unfold bill
  rw [Int.add_assoc, ← Int.mul_add]
  exact Int.add_le_add_left (Int.mul_le_mul_of_nonneg_left owed (by omega)) _

theorem fundingUnderTheCap : FundingUnderTheCap := by
  intro dep dex k c c' es highest side reached was path is same
  have numbered := reached_numbered opsStep reached
  obtain ⟨live, below, -⟩ := numbered.markets dex k was
  let first := marketAt c k
  let start := bill first side c.slot.toNat highest
  let Inv (x : Chain) : Prop := c.slot.toNat ≤ x.slot.toNat ∧ LiveDex x dep.progId dex ∧
    first.marketId < (dexAt x dex).nextMarketId ∧
    (MarketOf x dep.progId dex k → first.marketId < (marketAt x k).marketId ∨
      (OnlyMarketCounters first (marketAt x k) ∧ bill (marketAt x k) side x.slot.toNat highest ≤
        start + highest * (Funding.top first * (x.slot.toNat - c.slot.toNat) : Nat)))
  have rulesTop : ∀ m, OnlyMarketCounters first m → Funding.top m = Funding.top first := by
    intro m rules
    unfold OnlyMarketCounters at rules
    rw [rules]
    rfl
  have walk : ∀ {a b : Chain} {es : List TxEntry}, HistoryPath (fun a e b => EntryStep dep a e b ∧
        Uncut (marketAt a k) ∧ (marketAt a k).markPrice.toNat ≤ highest) a es b →
      Reached Percolator.Core.program dep a → Inv a → Inv b := by
    intro a b es path
    induction path with
    | nil => exact fun _ inv => inv
    | @entry a b _ e rest step _ ih =>
      intro reached ⟨slot, live, below, market⟩
      obtain ⟨one, uncut, price⟩ := step
      have numbered := reached_numbered opsStep reached
      have step : Step dep.progId a b := by
        cases e with
        | ours metas sg data calls =>
          exact (opsStep dep a b metas sg data calls reached numbered (reached_sane opsStep reached).2 one).1
        | other p => exact other_step reached.2.1 one
      refine ih (by
        obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
        exact ⟨entry, ne, c₀, _, fresh, path_append before (.entry one (.nil _))⟩) ?_
      obtain ⟨now, up⟩ := step.dexes dex live
      refine ⟨one.slot_eq ▸ slot, now, UInt64.lt_of_lt_of_le below up, fun is => ?_⟩
      rcases step.markets dex k is with ⟨old, rules⟩ | ⟨-, above, -⟩
      rotate_left 1
      · exact .inl (UInt64.lt_of_lt_of_le below above)
      rcases market old with later | ⟨kept, under⟩
      · rw [counters_number rules]
        exact .inl later
      refine .inr ⟨counters_trans kept rules, ?_⟩
      have keeps : bill (marketAt b k) side b.slot.toNat highest ≤ bill (marketAt a k) side a.slot.toNat highest := by
        cases e with
        | ours metas sg data calls =>
          exact call_keeps reached one old is rules uncut side highest price
        | other p =>
          have view : marketAt b k = marketAt a k := by
            unfold marketAt
            rw [(other_data reached.2.1 one k old.1).2.1]
          rw [view, one.slot_eq]
          exact Int.le_refl _
      rw [show b.slot = a.slot from one.slot_eq] at keeps ⊢
      exact Int.le_trans keeps under
    | @reap a _ _ _ ih =>
      intro reached ⟨slot, live, below, market⟩
      refine ih (by
        obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
        exact ⟨entry, ne, c₀, _, fresh, path_append before (.reap (.nil _))⟩) ?_
      obtain ⟨now, up⟩ := (step_reap reached.2.1).dexes dex live
      refine ⟨slot, now, UInt64.lt_of_lt_of_le below up, fun is => ?_⟩
      obtain ⟨view, old⟩ := reap_view is
      rw [view]
      exact market old
    | @time a b _ _ later accts _ ih =>
      intro reached ⟨slot, live, below, market⟩
      refine ih (by
        obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
        exact ⟨entry, ne, c₀, _, fresh, path_append before (.time later accts (.nil _))⟩) ?_
      obtain ⟨now, up⟩ := (step_time (pid := dep.progId) accts).dexes dex live
      refine ⟨Nat.le_trans slot later, now, UInt64.lt_of_lt_of_le below up, fun is => ?_⟩
      obtain ⟨view, old⟩ := view_of_accounts (a := a) (b := b) (fun k => by
        unfold Chain.acctOrEmpty
        rw [accts]) dep.progId dex k
      rw [view]
      refine (market (old.mp is)).imp_right fun ⟨rules, under⟩ => ⟨rules, ?_⟩
      have lim := ((reached_sane opsStep reached).2 dex).limits k (old.mp is)
      have grown := time_keeps lim side later highest
      rw [rulesTop _ rules] at grown
      refine Int.le_trans grown (Int.le_trans (Int.add_le_add_right under _) ?_)
      rw [Int.add_assoc, ← Int.mul_add, ← Int.natCast_add, ← Nat.mul_add,
        show a.slot.toNat - c.slot.toNat + (b.slot.toNat - a.slot.toNat) = b.slot.toNat - c.slot.toNat by omega]
      exact Int.le_refl _
  have end_ := walk path reached ⟨Nat.le_refl _, live, below, fun _ => .inr ⟨counters_refl _, by
    rw [Nat.sub_self, Nat.mul_zero]
    change start ≤ start + highest * (0 : Int)
    omega⟩⟩
  rcases end_.2.2.2 is with later | ⟨-, under⟩
  · rw [same] at later
    exact absurd later (UInt64.lt_irrefl _)
  have owed : 0 ≤ fundingOwedBy (marketAt c' k) side c'.slot.toNat := by
    unfold fundingOwedBy
    omega
  have some : 0 ≤ (highest : Int) * fundingOwedBy (marketAt c' k) side c'.slot.toNat :=
    Int.mul_nonneg (by omega) owed
  simp only [start, bill, first] at under
  rw [Int.sub_mul, Int.mul_add]
  omega

end Percolator.Core.Proofs.Funding

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Funding.fundingUnderTheCap"
