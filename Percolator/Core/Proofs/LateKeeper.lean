import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Audit.Never
import Percolator.Core.Proofs.BankruptcyBufferRows
import Percolator.Core.Proofs.LentSteps
import Percolator.Core.Proofs.LockStep
import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.HistoryOps

/-! # Each price update costs a market's bankruptcy buffer at most one step (percolator-lean#444, goal 2)

One measure carries it: what the positions of the market owe beyond their own unpaid gain and locked money (`short`).
A price update raises it by at most one step of the larger side. Every other call leaves each portfolio's part or makes
it smaller, and the bankruptcy buffer pays only out of it. So measure plus what the bankruptcy buffer has paid stays
below the allowance. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.LateKeeper
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Lent (held open_)
open Percolator.Core.Proofs.Never (path_append)

/-! ## The measure -/

/-- Amounts are counted in `scale` parts of the smallest unit, so that nothing is rounded. -/
def scale : Int := (POS_SCALE.toNat * K_SCALE.toNat : Nat)

/-- What one position owes beyond its own unpaid gain and locked money, scaled. As in `resultOf`, a loss counts up to
what one booking takes. -/
def owes (m : Rec.Market) (l : Rec.Leg) : Int :=
  max 0 (min (-(open_ m l)) ((Positions.most : Int) * scale) - (l.posPnl.toNat + l.lockedMm.toNat : Nat) * scale)

def short (c : Chain) (k p : Pubkey) : Int := ((held c p k).map (owes (marketAt c k))).sum

/-- **The invariant**: what all portfolios of the DEX are short, and what the bankruptcy buffer has paid since it held
    `start`,
is at most `allowed`. -/
def Within (c : Chain) (pid dex k : Pubkey) (start allowed : Nat) : Prop :=
  ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf c pid dex p) →
    (ps.map (short c k)).sum + ((start : Int) - (marketAt c k).bankruptcyBuffer.toNat) * scale ≤ (allowed : Int) * scale

/-- One step of the program in which the market `k` stays the same market and is not resolved. -/
structure Step (dep : Deployment) (dex k : Pubkey) (a : Chain) (e : TxEntry) (b : Chain) : Prop where
  reached : Reached Percolator.Core.program dep a
  step : EntryStep dep a e b
  before : MarketOf a dep.progId dex k
  after : MarketOf b dep.progId dex k
  same : (marketAt b k).marketId = (marketAt a k).marketId
  open_yet : (marketAt b k).status ≠ STATUS_RESOLVED

/-! ## Lemmas -/

/-- The market that a successful price update names is within the program's limits. -/
theorem call_limits (dep : Deployment) {a : Chain} (reached : Reached Percolator.Core.program dep a)
    (d : Audit.Cranks.Price) (at_ : d.c = a) (pid : d.pid = dep.progId) (ok : d.ok) :
    Positions.Limits d.mkt.before := by
  have r : Audit.MarketAt d.mkt.old d.pid := (Cranks.price_checks d ok).2.2.2.2.2.1
  have same : marketAt a d.mkt.key = d.mkt.before := by
    rw [← at_]
    rfl
  have market : MarketOf a dep.progId d.mkt.before.dex d.mkt.key := by
    rw [← at_, ← pid]
    exact ⟨r.2.1, r.2.2.1, r.2.2.2, rfl⟩
  have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep reached).2 d.mkt.before.dex
  have limits := (sane.2.2.1 d.mkt.key market).1
  rwa [same] at limits

/-- What is at `k` has a number above `n`, or has the number `n` and `P`. A history keeps this. -/
theorem g1_along (dep : Deployment) (dex k : Pubkey) (n : UInt64) (P : Rec.Market → Prop)
    (hP : ∀ m m', Audit.Never.OnlyMarketCounters m m' → m.status ≤ m'.status → m'.status ≤ STATUS_RESOLVED → P m → P m')
    (x y : Chain) (es : List TxEntry) (path : HistoryPath (EntryStep dep) x es y)
    (reached : Reached Percolator.Core.program dep x) (live : Proofs.Never.LiveDex x dep.progId dex)
    (below : n < (dexAt x dex).nextMarketId)
    (market : MarketOf x dep.progId dex k →
      n < (marketAt x k).marketId ∨ (n = (marketAt x k).marketId ∧ P (marketAt x k))) :
    MarketOf y dep.progId dex k →
      n < (marketAt y k).marketId ∨ (n = (marketAt y k).marketId ∧ P (marketAt y k)) := by
  have done := Proofs.Never.along Proofs.Never.opsStep
    (Inv := fun z => Proofs.Never.LiveDex z dep.progId dex ∧ n < (dexAt z dex).nextMarketId ∧
      (MarketOf z dep.progId dex k →
        n < (marketAt z k).marketId ∨ (n = (marketAt z k).marketId ∧ P (marketAt z k))))
    path reached (Proofs.Never.reached_numbered Proofs.Never.opsStep reached) ⟨live, below, market⟩ (by
      intro a b reachedA _ step how ⟨live, below, market⟩
      obtain ⟨now, up⟩ := step.dexes dex live
      refine ⟨now, UInt64.lt_of_lt_of_le below up, fun is => ?_⟩
      rcases step.markets dex k is with ⟨was, rules⟩ | ⟨_, fresh, _⟩
      · rcases market was with later | ⟨same, holds⟩
        · rw [Proofs.Never.counters_number rules]
          exact .inl later
        · refine .inr ⟨same.trans (Proofs.Never.counters_number rules).symm, ?_⟩
          rcases how with quiet | ⟨metas, sg, data, calls, -, one⟩
          · have data := quiet.data k was.1 is.1
            have eq : marketAt b k = marketAt a k := by
              unfold marketAt
              rw [data]
            rw [eq]
            exact holds
          · rcases Proofs.MarketEach.aMarketStaysUntilItHasEnded dep dex k a b _ ⟨reachedA, live.1, one⟩ was with
              ⟨-, counters, mono, top⟩ | ⟨-, gone⟩
            · exact hP _ _ counters mono top holds
            · have size := is.2.1
              rw [gone] at size
              exact absurd size (by decide)
      · exact .inl (UInt64.lt_of_lt_of_le below fresh))
  exact done.2.2.2

/-- A market that is there before and after a history was there all the way, and its status only moved forward. -/
theorem still_there (dep : Deployment) (dex k : Pubkey) (c a c' : Chain) (es fs : List TxEntry)
    (reached : Reached Percolator.Core.program dep c) (one : HistoryPath (EntryStep dep) c es a)
    (two : HistoryPath (EntryStep dep) a fs c') (at_ : MarketOf c dep.progId dex k)
    (end_ : MarketOf c' dep.progId dex k) (same : (marketAt c' k).marketId = (marketAt c k).marketId)
    (open_yet : (marketAt c' k).status ≠ STATUS_RESOLVED) :
    MarketOf a dep.progId dex k ∧ (marketAt a k).marketId = (marketAt c k).marketId ∧
    (marketAt a k).status ≠ STATUS_RESOLVED ∧ (marketAt a k).maxMoveBps = (marketAt c k).maxMoveBps ∧
    (marketAt a k).bankruptcyBufferAuth = (marketAt c k).bankruptcyBufferAuth := by
  have numbered := Proofs.Never.reached_numbered Proofs.Never.opsStep reached
  obtain ⟨live, below, -⟩ := numbered.markets dex k at_
  have reachedA : Reached Percolator.Core.program dep a := by
    obtain ⟨entry, ne, c₀, history, fresh, old⟩ := reached
    exact ⟨entry, ne, c₀, _, fresh, path_append old one⟩
  have first := g1_along dep dex k (marketAt c k).marketId (fun _ => True) (fun _ _ _ _ _ h => h) c a es one
    reached live below (fun _ => .inr ⟨rfl, trivial⟩)
  have liveA : Proofs.Never.LiveDex a dep.progId dex ∧ (marketAt c k).marketId < (dexAt a dex).nextMarketId := by
    have done := Proofs.Never.along Proofs.Never.opsStep
      (Inv := fun z => Proofs.Never.LiveDex z dep.progId dex ∧ (marketAt c k).marketId < (dexAt z dex).nextMarketId)
      one reached numbered ⟨live, below⟩ (by
        intro x y _ _ step _ ⟨live, below⟩
        obtain ⟨now, up⟩ := step.dexes dex live
        exact ⟨now, UInt64.lt_of_lt_of_le below up⟩)
    exact done.2
  have there : MarketOf a dep.progId dex k ∧ (marketAt a k).marketId = (marketAt c k).marketId := by
    apply Classical.byContradiction
    intro not
    have last := g1_along dep dex k (marketAt c k).marketId (fun _ => False) (fun _ _ _ _ _ h => h) a c' fs two
      reachedA liveA.1 liveA.2 (fun is => (first is).elim .inl fun h => absurd ⟨is, h.1.symm⟩ not) end_
    rcases last with later | ⟨-, no⟩
    · rw [same] at later
      exact UInt64.lt_irrefl _ later
    · exact no
  have open_a : (marketAt a k).status ≠ STATUS_RESOLVED := by
    intro resolved
    have last := g1_along dep dex k (marketAt c k).marketId (fun m => m.status = STATUS_RESOLVED)
      (fun m m' _ mono top h => UInt8.le_antisymm top (h ▸ mono)) a c' fs two
      reachedA liveA.1 liveA.2 (fun _ => .inr ⟨there.2.symm, resolved⟩) end_
    rcases last with later | ⟨-, stays⟩
    · rw [same] at later
      exact UInt64.lt_irrefl _ later
    · exact open_yet stays
  have rules := Proofs.Never.rulesNeverChange Proofs.Never.opsStep dep dex k c a reached at_ ⟨es, one⟩ there.1
    there.2
  unfold Audit.Never.OnlyMarketCounters at rules
  refine ⟨there.1, there.2, open_a, ?_, ?_⟩
  · rw [rules]
  · rw [rules]

/-- A step that is not a price update leaves the indices of an active market, and a winding one keeps them too. -/
theorem index_stays (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (quiet : ¬ UpdatesPrice k e) (side : UInt8) : index (marketAt b k) side = index (marketAt a k) side := by
  have live := ((Proofs.Never.reached_numbered Proofs.Never.opsStep s.reached).markets dex k s.before).1
  rcases Proofs.Lend.pricesMoveOnlyInAPriceUpdate dep dex k a b e ⟨s.reached, live.1, s.step⟩ s.before s.after with
    ⟨-, -, long, short⟩ | ⟨metas, sg, data, calls, rfl, byte, -⟩
  · unfold index
    rw [long, short]
  · by_cases named : ∃ m ∈ metas, m.key = k
    · exact absurd (show UpdatesPrice k (.ours metas sg data calls) = true by
        simp only [UpdatesPrice, decide_eq_true_eq]
        exact ⟨byte, named⟩) quiet
    · have no : metaIsWritable metas k ≠ true := fun w => by
        obtain ⟨m, mem, h⟩ := List.any_eq_true.mp w
        exact named ⟨m, mem, beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ h).1⟩
      have eq : marketAt b k = marketAt a k := by
        have step := s.step
        cases step
        unfold marketAt Chain.acctOrEmpty
        rw [Proofs.Committed.readOnly no]
      rw [eq]

/-- A price update changes no portfolio and not the bankruptcy buffer. -/
theorem price_leaves (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (price : UpdatesPrice k e) (p : Pubkey) (there : PortfolioOf b dep.progId dex p) :
    PortfolioOf a dep.progId dex p ∧ held b p k = held a p k ∧
    (marketAt b k).bankruptcyBuffer = (marketAt a k).bankruptcyBuffer := by
  cases e with
  | other q => exact absurd price (by simp [UpdatesPrice])
  | ours metas sg data calls =>
    simp only [UpdatesPrice, decide_eq_true_eq] at price
    have numbered := Proofs.Never.reached_numbered Proofs.Never.opsStep s.reached
    have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep s.reached).2
    have saneAfter := (Proofs.Never.opsStep dep a b metas sg data calls s.reached numbered sane s.step).2 dex
    have entry : dep.entrypoint = Percolator.Core.program := s.reached.1
    have all := Proofs.Pays.of_call Percolator.Core.itself (Q := fun b' => b' = b →
        PortfolioOf a dep.progId dex p ∧ held b p k = held a p k ∧
            (marketAt b k).bankruptcyBuffer = (marketAt a k).bankruptcyBuffer)
      entry price.1 s.step (fun d ok pid start _ _ done => by
        obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed Audit.Cranks.routes_price ok
        have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
        let call : Audit.Cranks.Price := { d with enough := Nat.le_of_eq count.symm }
        have works : call.ok := ok
        have lim := call_limits dep s.reached call start pid works
        obtain ⟨now, -, is, only⟩ := Audit.Cranks.price_effect call lim works
        have kept : ∀ x, (b.acctOrEmpty x).lamports ≠ 0 → call.after.acctOrEmpty x = b.acctOrEmpty x := by
          intro x funded
          rw [← done] at funded ⊢
          exact call.after_acct works (.inl funded)
        have rest : ∀ x, x ≠ call.mkt.key → call.after.acctOrEmpty x = a.acctOrEmpty x := fun x ne => by
          rw [← start]
          exact call.after_of_onlyChanges works only fun m => ne (List.mem_singleton.mp m)
        have atP := kept p (saneAfter.2.2.2 p (.inr (.inr there)))
        have atK := kept k (saneAfter.2.2.2 k (.inr (.inl s.after)))
        have ne : p ≠ call.mkt.key := fun eq => by
          have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
          have size : (call.after.acctOrEmpty call.mkt.key).data.size = Rec.Portfolio.accountSize.toNat := by
            rw [← eq, atP]
            exact there.2.1
          exact apart (is.2.2.1.symm.trans size)
        have eqP : b.acctOrEmpty p = a.acctOrEmpty p := atP.symm.trans (rest p ne)
        refine ⟨?_, ?_, ?_⟩
        · unfold PortfolioOf portfolioAt at there ⊢
          rwa [eqP] at there
        · unfold held sided positions
          rw [eqP]
        · unfold marketAt
          rw [← atK]
          by_cases here : k = call.mkt.key
          · rw [here]
            change (marketAt call.after call.mkt.key).bankruptcyBuffer = _
            rw [show marketAt call.after call.mkt.key = call.mkt.after from rfl, now, ← start]
            rfl
          · rw [rest k here])
    exact all rfl

open Percolator.Core.Audit.Cranks in
theorem g2_price_call (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (price : UpdatesPrice k e) : marketAt b k = marketAt a k ∨
      ∃ d : Price, d.ok ∧ d.c = a ∧ d.pid = dep.progId ∧ d.mkt.key = k ∧ marketAt b k = d.mkt.after := by
  cases e with
  | other _ => simp [UpdatesPrice] at price
  | ours metas sg data calls =>
    simp only [UpdatesPrice, decide_eq_true_eq] at price
    refine Proofs.Never.of_handler (op := IxOp.updateOracle) Percolator.Core.itself
      (Q := fun x y => x = a → marketAt y k = marketAt x k ∨
        ∃ d : Price, d.ok ∧ d.c = x ∧ d.pid = dep.progId ∧ d.mkt.key = k ∧ marketAt y k = d.mkt.after)
      s.reached price.1 s.step (fun d ok pid same _ => ?_) rfl
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have sane : Sane call.c call.pid dex := by
      change Sane d.c d.pid dex
      rw [same, pid]
      exact (Proofs.Never.reached_sane Proofs.Never.opsStep s.reached).2 dex
    have sane' := price_sane call done dex sane
    have lim := call_limits dep s.reached call same pid done
    obtain ⟨-, -, is, only⟩ := price_effect call lim done
    have rich : ∀ x ∈ [call.mkt.key], (d.after.acctOrEmpty x).lamports ≠ 0 := by
      intro x m
      obtain rfl := List.mem_singleton.mp m
      change (call.after.acctOrEmpty call.mkt.key).lamports ≠ 0
      have eq : call.after.acctOrEmpty call.mkt.key = call.mkt.new := rfl
      have old : Audit.MarketAt call.mkt.old call.pid := by
        have allowed := (price_works call lim).mp done
        exact allowed.2.2.2.2.2.1
      have was : (call.c.acctOrEmpty call.mkt.key).lamports ≠ 0 := by
        have := old.1
        exact this
      have keeps : call.mkt.OnlyDataChanges := (price_effect call lim done).2.1
      rw [eq, keeps.2.1]
      exact was
    have after : d.committed.acctOrEmpty k = d.after.acctOrEmpty k :=
      Proofs.Never.committed_after d ok only rich k
    have at_ : marketAt d.committed k = marketAt d.after k := by
      unfold marketAt
      rw [after]
    by_cases mine : call.mkt.key = k
    · refine .inr ⟨call, done, rfl, pid, mine, ?_⟩
      rw [at_, ← mine]
      rfl
    · refine .inl ?_
      exact congrArg (fun x => Rec.Market.readBytes x.data) (only k (by simpa using Ne.symm mine))

theorem g2_side (raw oi k rem step : Nat) (within : oi ≤ raw) (kl : Int)
    (is : kl = (((max 1 raw * k + min rem (max 1 raw - 1) : Nat) : Int) +
      (-1) * (((if raw = 0 then max 1 raw else oi) * step : Nat) : Int)) / ((max 1 raw : Nat) : Int))
    (some : raw ≠ 0) : (k : Int) - step ≤ kl := by
  have u : max 1 raw = raw := by omega
  rw [u, ite_eq_right some] at is
  rw [is]
  refine Int.le_ediv_of_mul_le (by omega) ?_
  have le : oi * step ≤ raw * step := Nat.mul_le_mul_right _ within
  have le' := Int.ofNat_le.mpr le
  simp only [Int.natCast_add, Int.natCast_mul, Int.sub_mul] at le' ⊢
  rw [Int.mul_comm (k : Int), Int.mul_comm (step : Int)]
  omega

open Percolator.Core.Audit.Cranks in
theorem g2_fall (d : Price) (wins : Bool) (oi raw k rem : UInt64) (within : oi ≤ raw) (some : raw ≠ 0) :
    (k.toNat : Int) - d.step ≤ d.exact wins oi raw k rem / ((max 1 raw.toNat : Nat) : Int) := by
  have le := UInt64.le_iff_toNat_le.mp within
  have some' : raw.toNat ≠ 0 := fun z => some (UInt64.toNat_inj.mp z)
  have u : max 1 raw.toNat = raw.toNat := by omega
  cases wins
  · refine g2_side raw.toNat oi.toNat k.toNat rem.toNat d.step le _ ?_ some'
    unfold Price.exact
    simp only [Bool.false_eq_true, false_and, or_false, ↓reduceIte, ← UInt64.toNat_inj, UInt64.toNat_zero]
  · have low : (k.toNat : Int) ≤ d.exact true oi raw k rem / ((max 1 raw.toNat : Nat) : Int) := by
      refine Int.le_ediv_of_mul_le (by omega) ?_
      unfold Price.exact
      simp only [↓reduceIte, Int.one_mul]
      rw [Int.mul_comm, ← Int.natCast_mul]
      omega
    omega

open Percolator.Core.Audit.Cranks in
theorem g2_step (d : Price) (lim : Positions.Limits d.mkt.before) (ok : d.ok) (side : UInt8) (units : Nat)
    (le : units ≤ (if side = SIDE_LONG then d.mkt.before.rawBasisLong else d.mkt.before.rawBasisShort).toNat)
    (pos : units ≠ 0) :
    d.step ≤ d.mkt.before.markPrice.toNat * d.mkt.before.maxMoveBps.toNat / 10000 * K_SCALE.toNat := by
  have allowed := (price_works d lim).mp ok
  unfold Price.Allowed at allowed
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, moves, -⟩ := allowed
  have full : ¬ d.empty := by
    rintro ⟨-, -, long, short⟩
    rw [long, short] at le
    simp only [UInt64.toNat_zero, ite_self] at le
    omega
  obtain ⟨-, within, -⟩ := moves.resolve_left full
  have budget : d.budget ≤ d.mkt.before.markPrice.toNat * d.mkt.before.maxMoveBps.toNat / 10000 := by
    unfold Price.budget
    refine Nat.div_le_div_right (Nat.mul_le_mul_left _ ?_)
    split <;> omega
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ budget)
  have fund : d.funding ≤ (d.budget - d.diff) * K_SCALE.toNat := by
    unfold Price.funding
    rw [ite_eq_right full]
    exact Nat.min_le_right _ _
  have signed : (d.owed.sign * d.funding).natAbs ≤ d.funding := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (Nat.le_of_eq (Nat.one_mul _))
    rcases Int.lt_trichotomy d.owed 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h]
      decide
    · simp [h]
    · rw [Int.sign_eq_one_of_pos h]
      decide
  have scale : K_SCALE.toNat = 10000 := rfl
  unfold Price.step Price.gain
  unfold Price.diff at within fund
  rw [scale] at fund ⊢
  omega

/-- In one price update a unit of either side loses at most the full step, cut side or not. A side that nobody holds
is left out: its price may jump. -/
theorem price_index (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (price : UpdatesPrice k e) (side : UInt8) (units : Nat)
    (some : units ≤ (if side = SIDE_LONG then (marketAt a k).rawBasisLong else (marketAt a k).rawBasisShort).toNat) :
    (units : Int) * ((index (marketAt a k) side).toNat - (index (marketAt b k) side).toNat) ≤
      units * ((marketAt a k).markPrice.toNat * (marketAt a k).maxMoveBps.toNat / 10000 * K_SCALE.toNat : Nat) := by
  rcases g2_price_call dep dex k a b e s price with same | ⟨d, ok, at_, pid, key, now⟩
  · rw [same, Int.sub_self, Int.mul_zero]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have before : d.mkt.before = marketAt a k := by
    rw [← at_, ← key]
    rfl
  rw [← before] at some ⊢
  by_cases zero : units = 0
  · subst zero
    simp
  have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep s.reached).2 dex
  have limits := (sane.2.2.1 k s.before).1
  rw [← before] at limits
  have bound := g2_step d limits ok side units some zero
  have allowed := (Audit.Cranks.price_works d limits).mp ok
  unfold Audit.Cranks.Price.Allowed at allowed
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, nonneg, nonnegS, fitsL, fitsS⟩ := allowed
  have withinL := limits.2.2.2.1
  have withinS := limits.2.2.2.2.1
  refine Int.mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
  have new : index (marketAt b k) side =
      if side = SIDE_LONG then UInt64.ofNat d.kLong.toNat else UInt64.ofNat d.kShort.toNat := by
    rw [now, (Audit.Cranks.price_effect d limits ok).1]
    rfl
  rw [new]
  unfold index
  by_cases long : side = SIDE_LONG
  · rw [ite_eq_left long] at some
    rw [ite_eq_left long, ite_eq_left long, UInt64.toNat_ofNat_of_lt' fitsL, Int.toNat_of_nonneg nonneg]
    have ne : d.mkt.before.rawBasisLong ≠ 0 := fun h => by
      rw [h, UInt64.toNat_zero] at some
      omega
    have fall := g2_fall d (decide (0 ≤ d.gain)) d.mkt.before.oiLong d.mkt.before.rawBasisLong d.mkt.before.kLong
      d.mkt.before.remLong withinL ne
    change _ ≤ d.kLong at fall
    omega
  · rw [ite_eq_right long] at some
    rw [ite_eq_right long, ite_eq_right long, UInt64.toNat_ofNat_of_lt' fitsS, Int.toNat_of_nonneg nonnegS]
    have ne : d.mkt.before.rawBasisShort ≠ 0 := fun h => by
      rw [h, UInt64.toNat_zero] at some
      omega
    have fall := g2_fall d (decide (d.gain < 0)) d.mkt.before.oiShort d.mkt.before.rawBasisShort d.mkt.before.kShort
      d.mkt.before.remShort withinS ne
    change _ ≤ d.kShort at fall
    omega

theorem g2_owes (m n : Rec.Market) (l : Rec.Leg) (fall : Int) (nonneg : 0 ≤ fall)
    (lost : open_ m l - open_ n l ≤ fall) :
    owes n l ≤ owes m l + fall := by
  unfold owes
  omega

theorem g2_list (m n : Rec.Market) (side : UInt8) (fall : Nat) : ∀ L : List Rec.Leg,
    (∀ l ∈ L, open_ m l - open_ n l ≤ (units side l : Int) * fall) →
    (L.map (owes n)).sum ≤ (L.map (owes m)).sum + ((L.map (units side)).sum : Nat) * (fall : Int)
  | [], _ => by simp
  | l :: L, each => by
    have rest := g2_list m n side fall L fun x h => each x (List.mem_cons_of_mem _ h)
    have one := g2_owes m n l _ (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (each l List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, Int.add_mul]
    omega

theorem g2_sublist_sum {L M : List Nat} (h : L.Sublist M) : L.sum ≤ M.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => rw [List.sum_cons]; omega
  | cons_cons x _ ih => rw [List.sum_cons, List.sum_cons]; omega

theorem g2_held (c : Chain) (p k : Pubkey) (f : Rec.Leg → Nat) :
    ((held c p k).map f).sum ≤ (((positions c p).filter (·.market = k)).map f).sum :=
  g2_sublist_sum ((List.filter_sublist.filter _).map f)

theorem g2_all (c : Chain) (k : Pubkey) (m n : Rec.Market) (side : UInt8) (fall : Nat) : ∀ ps : List Pubkey,
    (∀ p ∈ ps, ∀ l ∈ held c p k, open_ m l - open_ n l ≤ (units side l : Int) * fall) →
    (ps.map fun p => ((held c p k).map (owes n)).sum).sum ≤
      (ps.map fun p => ((held c p k).map (owes m)).sum).sum + (heldIn c ps k (units side) : Int) * fall
  | [], _ => by simp [heldIn]
  | p :: ps, each => by
    have rest := g2_all c k m n side fall ps fun x h => each x (List.mem_cons_of_mem _ h)
    have one := g2_list m n side fall (held c p k) (each p List.mem_cons_self)
    have le := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (g2_held c p k (units side)))
      (Int.natCast_nonneg fall)
    have split : heldIn c (p :: ps) k (units side) =
        (((positions c p).filter (·.market = k)).map (units side)).sum + heldIn c ps k (units side) := by
      simp [heldIn]
    rw [split]
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, Int.add_mul]
    omega

/-- When each unit of a side loses at most `fall` of the index, all portfolios together lose at most `fall` for every
unit that the market counts, on the one side that falls. -/
theorem sides_sum (dep : Deployment) (dex k : Pubkey) (a : Chain) (reached : Reached Percolator.Core.program dep a)
    (market : MarketOf a dep.progId dex k) (ps : List Pubkey) (once : ps.Nodup)
    (all : ∀ p ∈ ps, PortfolioOf a dep.progId dex p) (now : Rec.Market) (fall : Nat)
    (lost : ∀ side units, units ≤ (if side = SIDE_LONG then (marketAt a k).rawBasisLong
        else (marketAt a k).rawBasisShort).toNat →
      (units : Int) * ((index (marketAt a k) side).toNat - (index now side).toNat) ≤ units * (fall : Int))
    (one_side : (index (marketAt a k) SIDE_LONG).toNat ≤ (index now SIDE_LONG).toNat ∨
      (index (marketAt a k) SIDE_SHORT).toNat ≤ (index now SIDE_SHORT).toNat) :
    (ps.map fun p => ((held a p k).map (owes now)).sum).sum ≤ (ps.map (short a k)).sum +
      (max (marketAt a k).rawBasisLong.toNat (marketAt a k).rawBasisShort.toNat : Nat) * (fall : Int) := by
  have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep reached).2 dex
  -- `up` does not fall, `down` may
  have main : ∀ up down : UInt8, (up = SIDE_LONG ∨ up = SIDE_SHORT) → (down = SIDE_LONG ∨ down = SIDE_SHORT) →
      (∀ side, side = SIDE_LONG ∨ side = SIDE_SHORT → side = up ∨ side = down) →
      (index (marketAt a k) up).toNat ≤ (index now up).toNat →
      (ps.map fun p => ((held a p k).map (owes now)).sum).sum ≤ (ps.map (short a k)).sum +
        (max (marketAt a k).rawBasisLong.toNat (marketAt a k).rawBasisShort.toNat : Nat) * (fall : Int) := by
    intro up down _ isDown cover rises
    have bound : heldIn a ps k (units down) ≤
        max (marketAt a k).rawBasisLong.toNat (marketAt a k).rawBasisShort.toNat := by
      have h := sane.1 ps once all k market
      rcases isDown with rfl | rfl
      · exact Nat.le_trans h.1 (Nat.le_max_left ..)
      · exact Nat.le_trans h.2.1 (Nat.le_max_right ..)
    have each : ∀ p ∈ ps, ∀ l ∈ held a p k,
        open_ (marketAt a k) l - open_ now l ≤ (units down l : Int) * fall := by
      intro p mem l here
      obtain ⟨inSided, atK⟩ := List.mem_filter.mp here
      obtain ⟨inPos, -⟩ := List.mem_filter.mp inSided
      have leg := (sane.2.1 p (all p mem)).2.2.2 l inPos
      have isSide : l.side = SIDE_LONG ∨ l.side = SIDE_SHORT := by
        rcases leg.2.2.2.1 with flat | h
        · exact absurd flat (by simpa using (List.mem_filter.mp inSided).2)
        · exact h
      have diff : open_ (marketAt a k) l - open_ now l = (l.rawBasis.toNat : Int) *
          ((index (marketAt a k) l.side).toNat - (index now l.side).toNat) := by
        unfold open_
        rw [← Int.mul_sub]
        congr 1
        omega
      rw [diff]
      by_cases falls : l.side = down
      · have mine : units down l = l.rawBasis.toNat := ite_eq_left falls
        rw [mine]
        apply lost
        have h := sane.1 [p] (by simp) (by simpa using all p mem) k market
        have inMkt : l ∈ (positions a p).filter (·.market = k) := List.mem_filter.mpr ⟨inPos, atK⟩
        have single : ∀ side, l.side = side → l.rawBasis.toNat ≤ heldIn a [p] k (units side) := by
          intro side is
          have : units side l ∈ ((positions a p).filter (·.market = k)).map (units side) := List.mem_map_of_mem inMkt
          have le := g2_sublist_sum (List.singleton_sublist.mpr this)
          rw [List.sum_cons, List.sum_nil, Nat.add_zero] at le
          have u : units side l = l.rawBasis.toNat := ite_eq_left is
          simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          omega
        rcases isSide with is | is
        · rw [ite_eq_left is]
          exact Nat.le_trans (single _ is) h.1
        · rw [ite_eq_right (by rw [is]; decide)]
          exact Nat.le_trans (single _ is) h.2.1
      · have isUp : l.side = up := (cover _ isSide).resolve_right falls
        have mine : units down l = 0 := ite_eq_right falls
        rw [mine, Int.natCast_zero, Int.zero_mul, isUp]
        exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by omega)
    have total := g2_all a k (marketAt a k) now down fall ps each
    have le := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr bound) (Int.natCast_nonneg fall)
    exact Int.le_trans total (Int.add_le_add_left le _)
  rcases one_side with h | h
  · exact main SIDE_LONG SIDE_SHORT (.inl rfl) (.inr rfl) (fun _ h => h) h
  · exact main SIDE_SHORT SIDE_LONG (.inr rfl) (.inl rfl) (fun _ h => h.symm) h

open Percolator.Core.Audit.Cranks in
theorem g2_rises (d : Price) (oi raw k rem : UInt64) :
    (k.toNat : Int) ≤ d.exact true oi raw k rem / ((max 1 raw.toNat : Nat) : Int) := by
  refine Int.le_ediv_of_mul_le (by omega) ?_
  unfold Price.exact
  simp only [↓reduceIte, Int.one_mul]
  rw [Int.mul_comm, ← Int.natCast_mul]
  omega

/-- A price moves the two sides against each other. -/
theorem one_side_falls (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (price : UpdatesPrice k e) :
    (index (marketAt a k) SIDE_LONG).toNat ≤ (index (marketAt b k) SIDE_LONG).toNat ∨
    (index (marketAt a k) SIDE_SHORT).toNat ≤ (index (marketAt b k) SIDE_SHORT).toNat := by
  rcases g2_price_call dep dex k a b e s price with same | ⟨d, ok, at_, pid, key, now⟩
  · rw [same]
    exact .inl (Nat.le_refl _)
  have before : d.mkt.before = marketAt a k := by
    rw [← at_, ← key]
    rfl
  rw [← before]
  have limits := call_limits dep s.reached d at_ pid ok
  have allowed := (Audit.Cranks.price_works d limits).mp ok
  unfold Audit.Cranks.Price.Allowed at allowed
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, nonneg, nonnegS, fitsL, fitsS⟩ := allowed
  have newL : index (marketAt b k) SIDE_LONG = UInt64.ofNat d.kLong.toNat := by
    rw [now, (Audit.Cranks.price_effect d limits ok).1]
    rfl
  have newS : index (marketAt b k) SIDE_SHORT = UInt64.ofNat d.kShort.toNat := by
    rw [now, (Audit.Cranks.price_effect d limits ok).1]
    rfl
  rw [newL, newS, UInt64.toNat_ofNat_of_lt' fitsL, UInt64.toNat_ofNat_of_lt' fitsS]
  by_cases up : 0 ≤ d.gain
  · refine .inl ?_
    have rise := g2_rises d d.mkt.before.oiLong d.mkt.before.rawBasisLong d.mkt.before.kLong d.mkt.before.remLong
    have long : (d.mkt.before.kLong.toNat : Int) ≤ d.kLong := by
      unfold Audit.Cranks.Price.kLong Audit.Cranks.Price.long
      dsimp only
      rw [decide_eq_true up]
      exact rise
    change d.mkt.before.kLong.toNat ≤ d.kLong.toNat
    omega
  · refine .inr ?_
    have rise := g2_rises d d.mkt.before.oiShort d.mkt.before.rawBasisShort d.mkt.before.kShort d.mkt.before.remShort
    have short : (d.mkt.before.kShort.toNat : Int) ≤ d.kShort := by
      unfold Audit.Cranks.Price.kShort Audit.Cranks.Price.short
      dsimp only
      rw [decide_eq_true (show d.gain < 0 by omega)]
      exact rise
    change d.mkt.before.kShort.toNat ≤ d.kShort.toNat
    omega

/-- The full step of a whole side is within the allowance for one update. -/
theorem step_fits (raw price move value : Nat) (side : raw * price / 1000000 + 1 ≤ value) :
    raw * (price * move / 10000 * 10000) ≤ (value * move / 10000 + 1) * 10000000000 := by
  have half : raw * price < value * 1000000 := by omega
  have left : raw * (price * move / 10000 * 10000) ≤ value * move * 1000000 := by
    refine Nat.le_trans (Nat.mul_le_mul_left raw (Nat.div_mul_le_self _ _)) ?_
    rw [← Nat.mul_assoc, Nat.mul_right_comm value]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt half)
  refine Nat.le_trans left ?_
  omega

/-- A call of the refresh or of the closing: what it leaves on the chain is what it shows. -/
theorem g3_committed {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (x : Pubkey) : r.committed.acctOrEmpty x = r.after.acctOrEmpty x := by
  obtain ⟨only, own, others⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  refine Proofs.Never.committed_after r ok only (fun y m => ?_) x
  have rich : ∀ {R : Type} (a : AttemptAccount R), a.OnlyDataChanges → a.new.lamports ≠ 0 := by
    intro R a h
    rw [h.2.1]
    exact h.1
  rcases List.mem_cons.mp m with first | listed
  · rw [first]
    exact rich _ own
  · obtain ⟨a, inside, same⟩ := List.mem_map.mp listed
    have := rich _ (others a inside)
    obtain ⟨meta_, -, built⟩ := List.mem_map.mp inside
    subst built
    exact same ▸ this

/-- A settled position owes nothing. -/
theorem g3_settled (m : Rec.Market) (l : Rec.Leg) (settled : l.entryK = index m l.side) : owes m l = 0 := by
  have zero : open_ m l = 0 := by
    unfold open_
    rw [settled, Int.sub_self, Int.mul_zero]
  have pos : (0 : Int) ≤ (Positions.most : Int) * scale := by
    unfold scale
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have own : (0 : Int) ≤ (l.posPnl.toNat + l.lockedMm.toNat : Nat) * scale := by
    unfold scale
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  unfold owes
  rw [zero]
  omega

/-- Where the portfolio of a call, and every other one, is afterwards. -/
theorem g3_portfolios {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (dex p : Pubkey) (there : PortfolioOf r.committed r.pid dex p) :
    PortfolioOf r.c r.pid dex p ∧ (r.committed.acctOrEmpty p = r.c.acctOrEmpty p ∨
      (p = r.portfolio.key ∧ dex = r.dex.key)) := by
  have same := g3_committed r which h.1
  obtain ⟨only, own, others⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which h.1
  have whole := Proofs.PortfolioRan.wholePortfolio r which h
  by_cases mine : p ∈ r.portfolio.key :: r.markets.map (·.key)
  · rcases List.mem_cons.mp mine with first | listed
    · have now := (Proofs.PortfolioSane.headerStays r which h).2.2.2.1
      have dex_ : dex = r.dex.key := by
        have one := there.2.2.2
        unfold portfolioAt at one
        rw [same p, first] at one
        exact one.symm.trans now.2.2.2
      subst dex_
      exact ⟨first ▸ whole.2.1, .inr ⟨first, rfl⟩⟩
    · exfalso
      obtain ⟨a, inside, key⟩ := List.mem_map.mp listed
      have size := (others a inside).2.2
      have market : (r.c.acctOrEmpty p).data.size = Rec.Market.size.toNat := by
        have facts : ∀ a ∈ r.markets, MarketOf r.c r.pid r.dex.key a.key := by
          rcases which with w | w
          · cases w
            obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := (·.c)) (mk := fun _ next => next)
                Impl.PortfolioProgram.refresh.wellFormed r
              (Proofs.PortfolioRan.refresh_ran h.1)
            exact fun a m => (f.market a m).1
          · cases w
            obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := fun _ => 0) (mk :=
                Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c != 0))
                Impl.PortfolioProgram.closeBroken.wellFormed r
              (Proofs.PortfolioRan.close_ran h.1)
            exact fun a m => (f.market a m).1
        exact key ▸ (facts a inside).2.1
      have after : (r.after.acctOrEmpty p).data.size = (r.c.acctOrEmpty p).data.size := by
        obtain ⟨meta_, -, built⟩ := List.mem_map.mp inside
        subst built
        exact key ▸ size
      have portfolio := there.2.1
      rw [same p, after, market] at portfolio
      exact absurd portfolio (by decide)
  · have kept := only p mine
    refine ⟨?_, .inl kept⟩
    unfold PortfolioOf portfolioAt at there ⊢
    rwa [kept] at there

/-- After the call, the portfolio of the call is settled. -/
theorem g3_after {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (k : Pubkey) : ∀ l ∈ held r.committed r.portfolio.key k, l.entryK = index (marketAt r.committed k) l.side := by
  intro l member
  have same := g3_committed r which h.1
  unfold held sided at member
  obtain ⟨inSided, market⟩ := List.mem_filter.mp member
  obtain ⟨inside, side⟩ := List.mem_filter.mp inSided
  have positions_ : positions r.committed r.portfolio.key = positions r.after r.portfolio.key := by
    unfold positions
    rw [same]
  have market_ : marketAt r.committed k = marketAt r.after k := by
    unfold marketAt
    rw [same]
  rw [positions_] at inside
  have settled := (Proofs.PortfolioThen.upToDateAfterwards r which h).1 l inside (of_decide_eq_true side)
  rw [market_, ← of_decide_eq_true market]
  exact settled.1

/-- A step that is a refresh or a closing is such a call, on a sane DEX. -/
theorem g3_call (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b)
    (op : byteArrayRead data 0 = IxOp.refreshLeg ∨ byteArrayRead data 0 = IxOp.liquidate) (Q : Chain → Prop)
    (each : ∀ r : PortfolioText.Call (byteArrayRead data 0), r.isRefresh ∨ r.isClose → r.Happened → r.pid = dep.progId →
      r.c = a → r.sg = sg → Q r.committed) : Q b := by
  have entry : dep.entrypoint = Percolator.Core.program := by
    obtain ⟨entry, -⟩ := s.reached
    exact entry
  have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep s.reached).2
  refine Proofs.Pays.of_call (run := Percolator.Core.program) Percolator.Core.itself entry rfl s.step
    (fun d ok pid same _ sgs => ?_)
  have go : ∀ (count : PortfolioText.Accounts.count ≤ d.metas.length),
      byteArrayRead data 0 = IxOp.refreshLeg ∨ byteArrayRead data 0 = IxOp.liquidate → Q d.committed := by
    intro count which
    let r : PortfolioText.Call (byteArrayRead data 0) := { d with enough := count }
    have happened : r.Happened := ⟨ok, by
      change Sane d.c d.pid r.dex.key
      rw [same, pid]
      exact sane _⟩
    exact each r which happened pid same sgs
  refine go ?_ op
  have count : ∀ {o : UInt8} (e : Attempt Percolator.Core.program o 0), e.ok →
      o = IxOp.refreshLeg ∨ o = IxOp.liquidate →
      PortfolioText.Accounts.count ≤ e.metas.length := by
    intro o e ok_ which
    rcases which with rfl | rfl
    · exact Proofs.PortfolioRan.refresh_count ok_
    · exact Proofs.PortfolioRan.close_count ok_
  exact count d ok op

/-- Refresh and closing: the portfolio of the call is settled afterwards, and every other one is as before. -/
theorem settles_by_portfolio (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b)
    (op : byteArrayRead data 0 = IxOp.refreshLeg ∨ byteArrayRead data 0 = IxOp.liquidate)
    (p : Pubkey) (there : PortfolioOf b dep.progId dex p) :
    PortfolioOf a dep.progId dex p ∧ ∀ l ∈ held b p k, l ∈ held a p k ∨ l.entryK = index (marketAt b k) l.side := by
  refine g3_call dep dex k a b metas sg data calls s op (Q := fun b => PortfolioOf b dep.progId dex p →
    PortfolioOf a dep.progId dex p ∧ ∀ l ∈ held b p k, l ∈ held a p k ∨ l.entryK = index (marketAt b k) l.side)
    (fun r which h pid same _ there => ?_) there
  rw [← pid] at there ⊢
  rw [← same]
  obtain ⟨was, unchanged | ⟨mine, -⟩⟩ := g3_portfolios r which h dex p there
  · refine ⟨was, fun l member => .inl ?_⟩
    unfold held sided positions at member ⊢
    rwa [unchanged] at member
  · subst mine
    exact ⟨was, fun l member => .inr (g3_after r which h k l member)⟩

/-- What `settles_by_trade` says of a portfolio, from a chain before to a chain after. -/
def g4_Goal (pid dex k p : Pubkey) (a b : Chain) : Prop := PortfolioOf b pid dex p →
  PortfolioOf a pid dex p ∧ ∀ l ∈ held b p k, l ∈ held a p k ∨ l.entryK = index (marketAt b k) l.side

theorem g4_same {pid dex k p : Pubkey} {a b : Chain} (same : b.acctOrEmpty p = a.acctOrEmpty p) :
    g4_Goal pid dex k p a b := fun there => by
  refine ⟨?_, fun l inside => .inl ?_⟩
  · unfold PortfolioOf portfolioAt at there ⊢
    rwa [same] at there
  · unfold held sided positions at inside ⊢
    rwa [same] at inside

theorem g4_settled {pid dex k p : Pubkey} {a b : Chain} (was : PortfolioOf a pid dex p) (settled : Settled b p) :
    g4_Goal pid dex k p a b := fun _ => by
  refine ⟨was, fun l inside => .inr ?_⟩
  obtain ⟨sided_, at_⟩ := List.mem_filter.mp inside
  obtain ⟨here, side⟩ := List.mem_filter.mp sided_
  have now := (settled l here (of_decide_eq_true side)).1
  rwa [of_decide_eq_true at_] at now

theorem g4_trades {op : UInt8} {run : Ptr → SolanaM Unit} (d : Attempt run op 0) (ok : d.ok)
    (shows : TradeAttempts.Trades d) (sane : ∀ x, Sane d.c d.pid x) (dex k p : Pubkey) :
    g4_Goal d.pid dex k p d.c d.committed := by
  obtain ⟨home, others, there⟩ := shows
  obtain ⟨t, matcher, rfl, is⟩ := there (sane home)
  obtain ⟨still, done, -⟩ := is.over ok
  by_cases here : dex = t.dex
  rotate_left
  · intro isP
    exact g4_same (by rw [← still.1]; exact others dex p here (.inr (.inr (.inl (still.1 ▸ isP))))) isP
  subst here
  intro isP
  have was : PortfolioOf d.c d.pid t.dex p := (TradeDone.kinds_after done p).2.1.mp isP
  by_cases one : p = t.a ∨ p = t.b
  · exact g4_settled was (TradeDone.settled_after done (sane _) p (by simpa [TradeAttempts.dealOf] using one)) isP
  have same : positions d.committed p = positions d.c p :=
    (TradeDone.untouched done was (fun e => one (.inl e)) fun e => one (.inr e)).1
  refine ⟨was, fun l inside => .inl ?_⟩
  unfold held sided at inside ⊢
  rwa [same] at inside

theorem g4_takes {op : UInt8} {run : Ptr → SolanaM Unit} (d : Attempt run op 0) (ok : d.ok)
    (shows : TradeAttempts.Takes d) (sane : ∀ x, Sane d.c d.pid x) (dex k p : Pubkey) :
    g4_Goal d.pid dex k p d.c d.committed := by
  obtain ⟨home, others, there⟩ := shows
  obtain ⟨h, rfl, is⟩ := there (sane home)
  obtain ⟨still, done, -⟩ := is.over ok
  by_cases here : dex = h.dex
  rotate_left
  · intro isP
    exact g4_same (by rw [← still.1]; exact others dex p here (.inr (.inr (.inl (still.1 ▸ isP))))) isP
  subst here
  intro isP
  have was : PortfolioOf d.c d.pid h.dex p := (TakeoverDone.kinds_after done (sane _) p).2.1.mp isP
  by_cases one : p = h.loser ∨ p = h.taker
  · exact g4_settled was (TakeoverDone.settled_after done (sane _) p
      (by simpa [TradeAttempts.hitOf] using one)) isP
  have notM : p ≠ h.market := fun e => by
    have m := done.records.2.2
    have size : Rec.Portfolio.accountSize.toNat = Rec.Market.size.toNat := was.2.1.symm.trans (e ▸ m.2.1)
    exact absurd size (by decide)
  exact g4_same (TakeoverDone.stranger done (fun e => one (.inl e)) (fun e => one (.inr e)) notM) isP

/-- The three trades and the takeover: a position that changed is settled. -/
theorem settles_by_trade (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b)
    (op : byteArrayRead data 0 ∈ [IxOp.trade, IxOp.tradeWithMatcher, IxOp.takeover])
    (p : Pubkey) (there : PortfolioOf b dep.progId dex p) :
    PortfolioOf a dep.progId dex p ∧ ∀ l ∈ held b p k, l ∈ held a p k ∨ l.entryK = index (marketAt b k) l.side := by
  have sane := (Never.reached_sane Never.opsStep s.reached).2
  have entry : dep.entrypoint = Percolator.Core.program := s.reached.1
  have each : ∀ (op : UInt8) (run : Ptr → SolanaM Unit), Attempt.Routes Percolator.Core.program op run →
      byteArrayRead data 0 = op →
      (∀ d : Attempt run op 0, d.ok → (∀ x, Sane d.c d.pid x) → g4_Goal d.pid dex k p d.c d.committed) →
      g4_Goal dep.progId dex k p a b := fun op run routed byte goal =>
    Pays.of_call routed (Q := fun b => g4_Goal dep.progId dex k p a b) entry byte s.step fun d ok pid same _ _ => by
      have := goal d ok (fun x => by rw [pid, same]; exact sane x)
      rwa [pid, same] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at op
  rcases op with byte | byte | byte
  · exact each _ _ Percolator.Core.itself byte
      (fun d ok h => g4_trades d ok (TradeSignedAttempts.trades d ok) h dex k p) there
  · exact each _ _ Percolator.Core.itself byte
      (fun d ok h => g4_trades d ok (TradeWithMatcherAttempts.trades d ok) h dex k p) there
  · exact each _ _ Percolator.Core.itself byte
      (fun d ok h => g4_takes d ok (TakeoverAttempts.takes d ok) h dex k p) there

/-- A portfolio after the call has no position, or was one before and holds only what it held. -/
def g5_Keeps (c c' : Chain) (pid dex p : Pubkey) : Prop :=
  PortfolioOf c' pid dex p → sided c' p = [] ∨ (PortfolioOf c pid dex p ∧ ∀ l ∈ sided c' p, l ∈ sided c p)

theorem g5_same {c c' : Chain} {pid dex p : Pubkey} (eq : c'.acctOrEmpty p = c.acctOrEmpty p) :
    g5_Keeps c c' pid dex p := by
  intro is
  refine .inr ⟨?_, fun l m => ?_⟩
  · unfold PortfolioOf portfolioAt at is ⊢
    rwa [eq] at is
  · unfold sided positions at m ⊢
    rwa [eq] at m

theorem g5_lamports {c c' : Chain} {pid dex p : Pubkey} {n : UInt64}
    (eq : c'.acctOrEmpty p = { c.acctOrEmpty p with lamports := n }) : g5_Keeps c c' pid dex p := by
  have data : (c'.acctOrEmpty p).data = (c.acctOrEmpty p).data := by rw [eq]
  have owner : (c'.acctOrEmpty p).owner = (c.acctOrEmpty p).owner := by rw [eq]
  intro is
  refine .inr ⟨?_, fun l m => ?_⟩
  · unfold PortfolioOf portfolioAt at is ⊢
    rwa [data, owner] at is
  · unfold sided positions at m ⊢
    rwa [data] at m

theorem g5_size {c c' : Chain} {pid dex p : Pubkey}
    (size : (c'.acctOrEmpty p).data.size ≠ Rec.Portfolio.accountSize.toNat) : g5_Keeps c c' pid dex p :=
  fun is => absurd is.2.1 size

theorem g5_size_eq {c c' : Chain} {pid dex p : Pubkey} {n : Nat} (size : (c'.acctOrEmpty p).data.size = n)
    (other : n ≠ Rec.Portfolio.accountSize.toNat) : g5_Keeps c c' pid dex p :=
  g5_size (by rw [size]; exact other)

theorem g5_token {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {pid dex p : Pubkey} (now : (d.committed.acctOrEmpty p).data.size = 165) : g5_Keeps d.c d.after pid dex p := by
  refine g5_size ?_
  rcases Proofs.InitDex.emptied d.c d.committed p with eq | eq <;> rw [d.after_eq ok]
  · rw [eq, now]
    decide
  · rw [eq]
    decide

theorem g5_places {c c' : Chain} {pid dex p : Pubkey} (owner : (c.acctOrEmpty p).owner = pid)
    (size : (c.acctOrEmpty p).data.size = Rec.Portfolio.accountSize.toNat)
    (marker : byteArrayReadU32 (c.acctOrEmpty p).data 0 = Rec.Portfolio.marker)
    (dex' : (portfolioAt c' p).dex = (portfolioAt c p).dex)
    (places : ∀ j < 8, positionIn (c'.acctOrEmpty p).data j = positionIn (c.acctOrEmpty p).data j ∨
      (positionIn (c'.acctOrEmpty p).data j).active = 0 ∨
      (positionIn (c'.acctOrEmpty p).data j).side = SIDE_FLAT) : g5_Keeps c c' pid dex p := by
  intro is
  refine .inr ⟨⟨owner, size, marker, dex' ▸ is.2.2.2⟩, fun l m => ?_⟩
  unfold sided positions at m ⊢
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at m ⊢
  obtain ⟨⟨⟨j, low, rfl⟩, used⟩, sideOk⟩ := m
  rcases places j low with same | free | flat
  · exact ⟨⟨⟨j, low, same.symm⟩, used⟩, sideOk⟩
  · exact absurd free used
  · exact absurd flat sideOk

theorem g5_free {c c' : Chain} {pid dex p : Pubkey}
    (free : ∀ j < 8, (positionIn (c'.acctOrEmpty p).data j).active = 0) : g5_Keeps c c' pid dex p := by
  intro _
  refine .inl ?_
  unfold sided positions
  refine List.filter_eq_nil_iff.mpr fun l has => ?_
  obtain ⟨has, used⟩ := List.mem_filter.mp has
  obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
  exact absurd (free j (List.mem_range.mp within)) (of_decide_eq_true used)

/-- What a row has to show. -/
def g5_Row (op : UInt8) : Prop := ∀ (dep : Deployment) (a b : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → byteArrayRead data 0 = op →
  EntryStep dep a (.ours metas sg data calls) b → (∀ x, Sane a dep.progId x) → (∀ x, Sane b dep.progId x) →
  ∀ dex p, g5_Keeps a b dep.progId dex p

theorem g5_of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → (∀ x, Sane d.c d.pid x) → ∀ dex p, g5_Keeps d.c d.after d.pid dex p) :
    g5_Row op := by
  intro dep a b metas sg data calls entry byte step saneA saneB
  refine Proofs.Pays.of_call routed (Q := fun b => (∀ x, Sane b dep.progId x) → ∀ dex p, g5_Keeps a b dep.progId dex p)
    entry byte step (fun d ok pid same _ _ saneAfter dex p is => ?_) saneB
  have funded := (saneAfter dex).2.2.2 p (.inr (.inr is))
  have eq : d.after.acctOrEmpty p = d.committed.acctOrEmpty p := by
    rw [d.after_eq ok]
    cases get : d.committed.accts p with
    | none => simp [Chain.acctOrEmpty, removeEmptied, get]
    | some x =>
      have rich : x.lamports ≠ 0 := by simpa [Chain.acctOrEmpty, get] using funded
      simp [Chain.acctOrEmpty, removeEmptied, get, rich]
  have isAfter : PortfolioOf d.after dep.progId dex p := by
    unfold PortfolioOf portfolioAt at is ⊢
    rwa [eq]
  have sidedEq : sided d.after p = sided d.committed p := by
    unfold sided positions
    rw [eq]
  have this := each d ok (fun x => by rw [pid, same]; exact saneA x) dex p
  rw [pid, same] at this
  rw [← sidedEq]
  exact this isAfter

theorem g5_initDex : g5_Row IxOp.initDex :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    rcases Proofs.InitDex.untouched call ok p with same | ⟨-, now⟩
    · exact g5_same same
    · exact g5_size now.not_record.2

theorem g5_createMarket : g5_Row IxOp.createMarket :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    let call : Audit.CreateMarket.Call :=
      { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    obtain ⟨-, -, -, -, -, -, isDex, -, -, -⟩ := (Proofs.CreateMarket.works call).mp ok
    obtain ⟨-, record, -⟩ := Proofs.CreateMarket.exactlyAsAsked call ok
    obtain ⟨only, -, dexData, -⟩ := Proofs.CreateMarket.nothingElseChanges call ok
    by_cases mine : p ∈ [call.dex.key, call.market.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges ok only mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · exact g5_size_eq (dexData.2.2.trans isDex.2.2.1) (by decide)
    · exact g5_size_eq record.2.2.1 (by decide)

open Percolator.Core.Audit.PayIn in
theorem g5_deposit (kind : Audit.PayIn.Goal) : g5_Row kind.op :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := Audit.PayIn.onlyIf.1 kind call done
    obtain ⟨got, -, after, legs⟩ := Audit.PayIn.goalGetsIt kind call done
    obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind call done
    have moves := Audit.PayIn.tokensArrive kind call done
    by_cases mine : p ∈ [call.goal.key, call.source.key, call.vault.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl | rfl
    · cases kind with
      | portfolio =>
        have gained : Rec.Portfolio.readBytes call.goal.new.data = { Rec.Portfolio.readBytes call.goal.old.data with
            bankrupt := 0, capital := (Rec.Portfolio.readBytes call.goal.old.data).capital + call.amount } := got
        have dex' : (portfolioAt call.after call.goal.key).dex = (portfolioAt call.c call.goal.key).dex := by
          change (Rec.Portfolio.readBytes call.goal.new.data).dex = (Rec.Portfolio.readBytes call.goal.old.data).dex
          rw [gained]
        have old := takes.1
        exact g5_places old.2.1 old.2.2.1 old.2.2.2 dex' fun j within => .inl (legs rfl j within)
      | crossMarginBuffer => exact g5_size_eq after.1.2.2.1 (by decide)
      | bankruptcyBuffer => exact g5_size_eq after.1.2.2.1 (by decide)
    · exact g5_token done (moves.sourceBytes.2.1.trans moves.source.2.1)
    · exact g5_token done (moves.destinationBytes.2.1.trans moves.destination.2.1)

theorem g5_potPayout (pot : Audit.PotPayout.Pot) : g5_Row pot.op :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, after⟩ := Audit.PotPayout.onlyThisPotPays pot call done
    obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot call done
    have moves := Audit.PotPayout.tokensArrive pot call done
    by_cases mine : p ∈ [call.mkt.key, call.dest.key, call.vault.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl | rfl
    · exact g5_size_eq after.2.2.1 (by decide)
    · exact g5_token done (moves.destinationBytes.2.1.trans moves.destination.2.1)
    · exact g5_token done (moves.sourceBytes.2.1.trans moves.source.2.1)

open Percolator.Core.Audit.Withdraw in
theorem g5_withdraw : g5_Row IxOp.withdrawCollateral :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex a => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have done : call.ok := ok
    have p := Proofs.Withdraw.did (d := call) done
    have old := p.isPortfolio
    obtain ⟨now, -, legs, -⟩ := Proofs.Withdraw.yourFreeMoneyPays call done
    by_cases mine : a ∈ [call.pfl.key, call.dest.key, call.vault.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done p.only mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl | rfl
    · have dex' : (portfolioAt call.after call.pfl.key).dex = (portfolioAt call.c call.pfl.key).dex := by
        change call.pfl.after.dex = call.pfl.before.dex
        rw [now]
      exact g5_places old.2.1 old.2.2.1 old.2.2.2 dex' fun j within => .inl (legs j within)
    · exact g5_token done (p.paid.destinationBytes.2.1.trans p.paid.destination.2.1)
    · exact g5_token done (p.paid.sourceBytes.2.1.trans p.paid.source.2.1)

open Percolator.Core.Audit.Cranks in
theorem g5_newPfl : g5_Row IxOp.initPortfolio :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, empty, -, -, only⟩ := init_effect call done
    by_cases mine : p ∈ [call.pfl.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    obtain rfl := List.mem_singleton.mp mine
    refine g5_free fun j within => ?_
    have zero : positionIn (call.after.acctOrEmpty call.pfl.key).data j = noPosition := empty j within
    change (positionIn (call.after.acctOrEmpty call.pfl.key).data j).active = 0
    rw [zero]
    decide

open Percolator.Core.Audit.Cranks in
theorem g5_windDown : g5_Row IxOp.startWindDown :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, is, only⟩ := windDown_effect call done
    by_cases mine : p ∈ [call.mkt.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    obtain rfl := List.mem_singleton.mp mine
    exact g5_size_eq is.2.2.1 (by decide)

open Percolator.Core.Audit.Resolve in
theorem g5_resolve : g5_Row IxOp.resolveMarket :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, is, only⟩ := resolve_effect call done
    by_cases mine : p ∈ [call.mkt.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    obtain rfl := List.mem_singleton.mp mine
    exact g5_size_eq is.2.2.1 (by decide)

open Percolator.Core.Audit.Resolve in
theorem g5_claim : g5_Row IxOp.claimResolved :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, oldP, -⟩ := claim_onlyIf call done
    obtain ⟨pflNow, -, taken, others, -, -, mktRec, -, only⟩ := claim_effect call done
    by_cases mine : p ∈ [call.mkt.key, call.pfl.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · exact g5_size_eq mktRec.2.2.1 (by decide)
    have dex' : (portfolioAt call.after call.pfl.key).dex = (portfolioAt call.c call.pfl.key).dex := by
      change call.pfl.after.dex = call.pfl.before.dex
      rw [pflNow]
    refine g5_places oldP.2.1 oldP.2.2.1 oldP.2.2.2 dex' fun j within => ?_
    by_cases here : j = call.index
    · subst here
      refine .inr (.inl ?_)
      have now : positionIn (call.after.acctOrEmpty call.pfl.key).data call.index = noPosition := taken
      change (positionIn (call.after.acctOrEmpty call.pfl.key).data call.index).active = 0
      rw [now]
      decide
    · exact .inl (others j within here)

open Percolator.Core.Audit.OwnerOps in
theorem g5_matcher : g5_Row IxOp.setPortfolioMatcher :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (matcher_onlyIf call done).2.2.2.2.2.1
    obtain ⟨now, places, -, -, only⟩ := matcher_effect call done
    by_cases mine : p ∈ [call.pfl.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    obtain rfl := List.mem_singleton.mp mine
    have dex' : (portfolioAt call.after call.pfl.key).dex = (portfolioAt call.c call.pfl.key).dex := by
      change call.pfl.after.dex = call.pfl.before.dex
      rw [now]
    exact g5_places old.2.1 old.2.2.1 old.2.2.2 dex' fun j within => .inl (places j within)

open Percolator.Core.Audit.OwnerOps in
theorem g5_closePortfolio : g5_Row IxOp.closeAccount :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨closed, paid, -, only⟩ := portfolio_closed call done
    have size := (gone call done _ closed.2.1 closed.2.2).1
    by_cases mine : p ∈ [call.pfl.key, call.owner.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · exact g5_size_eq size (by decide)
    · exact g5_lamports paid

open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps in
theorem g5_closeEmptied : g5_Row IxOp.closeEmptied :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseEmptiedText.Call := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨shut, paid, -, only⟩ := CloseEmptiedText.closed call done
    have size := (gone call done _ shut.2.1 shut.2.2).1
    by_cases mine : p ∈ [call.pfl.key, call.taker.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · exact g5_size_eq size (by decide)
    · exact g5_lamports paid

open Percolator.Core.Audit.OwnerOps in
theorem g5_closeMarket : g5_Row IxOp.closeMarket :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨closed, paid, -, only⟩ := market_closed call done
    have size := (gone call done _ closed.2.1 closed.2.2).1
    by_cases mine : p ∈ [call.mkt.key, call.dest.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · exact g5_size_eq size (by decide)
    · exact g5_lamports paid

open Percolator.Core.Audit.ClearPosition Percolator.Core.Proofs.ClearPosition in
theorem g5_clear : g5_Row IxOp.clearDeadLeg :=
  g5_of_handler Percolator.Core.itself fun d ok sane dex p => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    have happened : r.Happened := ⟨ok, sane _⟩
    obtain ⟨i, l, n', f⟩ := facts r happened
    by_cases mine : p ∈ [r.mkt.key, r.pfl.key]
    rotate_left
    · exact g5_same (f.others p mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · obtain ⟨data, size, -, eq⟩ := f.marketData
      refine g5_size_eq (n := Rec.Market.size.toNat) ?_ (by decide)
      change (r.after.acctOrEmpty r.mkt.key).data.size = _
      rw [eq]
      change data.size = _
      rw [size]
    intro is
    have old := (portfolio_same f dex r.pfl.key).mp is
    refine .inr ⟨old, fun x m => ?_⟩
    unfold sided positions at m ⊢
    simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at m ⊢
    obtain ⟨⟨⟨j, low, rfl⟩, used⟩, sideOk⟩ := m
    change (positionIn (r.after.acctOrEmpty r.pfl.key).data j).active ≠ 0 at used
    change (positionIn (r.after.acctOrEmpty r.pfl.key).data j).side ≠ SIDE_FLAT at sideOk
    by_cases here : j = i
    · subst here
      by_cases gain : l.posPnl = 0
      · rw [f.places.2.2 gain] at used
        exact absurd rfl used
      · rw [f.places.2.1 gain] at sideOk
        exact absurd rfl sideOk
    · exact ⟨⟨⟨j, low, (f.places.1 j low here).symm⟩, used⟩, sideOk⟩

theorem g5_rows : ∀ byte ∈ Percolator.Core.rows.map Prod.fst, byte ∉ [IxOp.refreshLeg, IxOp.liquidate, IxOp.trade,
    IxOp.tradeWithMatcher, IxOp.takeover, IxOp.updateOracle] → g5_Row byte := by
  intro byte listed op
  simp only [Percolator.Core.rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact g5_initDex
    | exact g5_createMarket
    | exact g5_newPfl
    | exact g5_deposit .portfolio
    | exact g5_withdraw
    | exact g5_deposit .crossMarginBuffer
    | exact g5_potPayout .crossMarginBuffer
    | exact g5_clear
    | exact g5_windDown
    | exact g5_resolve
    | exact g5_claim
    | exact g5_closePortfolio
    | exact g5_closeEmptied
    | exact g5_potPayout .reward
    | exact g5_matcher
    | exact g5_deposit .bankruptcyBuffer
    | exact g5_potPayout .bankruptcyBuffer
    | exact g5_closeMarket
    | exact absurd (by simp) op

/-- All other rows: no position appears or changes. New portfolios are empty. -/
theorem settles_by_rest (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b)
    (op : byteArrayRead data 0 ∉ [IxOp.refreshLeg, IxOp.liquidate, IxOp.trade,
      IxOp.tradeWithMatcher, IxOp.takeover, IxOp.updateOracle])
    (p : Pubkey) (there : PortfolioOf b dep.progId dex p) :
    held b p k = [] ∨ PortfolioOf a dep.progId dex p ∧ ∀ l ∈ held b p k, l ∈ held a p k := by
  obtain ⟨bounds, ran⟩ := s.step.ran
  have entry := s.reached.1
  rw [entry] at ran
  have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
  have saneA := (Proofs.Never.reached_sane Proofs.Never.opsStep s.reached).2
  have reachedB : Reached Percolator.Core.program dep b := by
    obtain ⟨e, ne, c₀, history, fresh, old⟩ := s.reached
    exact ⟨e, ne, c₀, _, fresh, path_append old (.entry s.step (.nil _))⟩
  have saneB := (Proofs.Never.reached_sane Proofs.Never.opsStep reachedB).2
  have row := g5_rows _ listed op
  rcases row dep a b metas sg data calls entry rfl s.step saneA saneB dex p there with none_ | ⟨old, sub⟩
  · refine .inl ?_
    unfold held
    rw [none_]
    rfl
  · refine .inr ⟨old, fun l m => ?_⟩
    unfold held at m ⊢
    obtain ⟨inside, market⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨sub l inside, market⟩

/-- A step that is no instruction of the program changes no position and no bankruptcy buffer. -/
theorem settles_by_others (dep : Deployment) (dex k : Pubkey) (a b : Chain) (other : Pubkey)
    (s : Step dep dex k a (.other other) b) (p : Pubkey) (there : PortfolioOf b dep.progId dex p) :
    PortfolioOf a dep.progId dex p ∧ held b p k = held a p k ∧
        (marketAt b k).bankruptcyBuffer = (marketAt a k).bankruptcyBuffer := by
  have ours : dep.progId ≠ Pubkey.zero := s.reached.2.1
  have quiet := Proofs.Never.quiet_other ours s.step
  have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep s.reached).2 dex
  have owner := (quiet.records dex p (.inr (.inl there))).symm.trans there.1
  have data := quiet.data p owner there.1
  have header : portfolioAt b p = portfolioAt a p := by
    unfold portfolioAt
    rw [data]
  refine ⟨⟨owner, by rw [← data]; exact there.2.1, by rw [← data]; exact there.2.2.1, header ▸ there.2.2.2⟩, ?_, ?_⟩
  · unfold held sided positions
    rw [data]
  · have mOwner := (quiet.records dex k (.inl s.after)).symm.trans s.after.1
    have mData := quiet.data k mOwner s.after.1
    unfold marketAt
    rw [mData]

/-- The bankruptcy buffer falls only when a position is closed, unless its key signs. -/
theorem bankruptcyBuffer_stands (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b) (key : (marketAt a k).bankruptcyBufferAuth ∉ sg)
    (op : byteArrayRead data 0 ≠ IxOp.liquidate) : (marketAt a k).bankruptcyBuffer ≤ (marketAt b k).bankruptcyBuffer :=
        by
  obtain ⟨bounds, ran⟩ := s.step.ran
  have entry := s.reached.1
  rw [entry] at ran
  have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
  have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep s.reached).2 dex
  have falls := (Proofs.BankruptcyBuffer.bankruptcyBufferOpStep_all _ listed dep dex k a b metas sg data calls entry
      sane rfl s.step
    s.before (.inl key)).1 fun resolved => absurd resolved s.open_yet
  unfold Proofs.BankruptcyBuffer.payers at falls
  rw [ite_eq_right op] at falls
  exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_sub_eq_zero (Nat.le_zero.mp falls))

/-- A loss that cannot be paid is within what the position owes, rounded up. -/
theorem g3_missing {op : UInt8} (r : PortfolioText.Call op) (l : Rec.Leg) (broke : 0 < r.missing l) :
    l.side ≠ SIDE_FLAT ∧ (r.missing l : Int) * scale ≤ owes (r.m l) l + scale := by
  have le : r.missing l ≤ r.loss l - l.lockedMm.toNat := Nat.sub_le ..
  have loss : r.loss l = (-(l.posPnl.toNat + r.result l)).toNat := rfl
  have side : l.side ≠ SIDE_FLAT := by
    intro flat
    have zero : r.result l = 0 := by
      unfold PortfolioText.Call.result PortfolioText.resultOf
      exact ite_eq_left flat
    omega
  refine ⟨side, ?_⟩
  have pos : (0 : Int) < scale := by decide
  have result : r.result l = max (-(Positions.most : Int)) (min (open_ (r.m l) l / scale)
      (Positions.most - max (r.m l).totalPosPnl.toNat l.posPnl.toNat : Nat)) := by
    unfold PortfolioText.Call.result PortfolioText.resultOf
    rw [ite_eq_right side]
    unfold scale open_
    rw [Int.natCast_mul]
  have floor : open_ (r.m l) l < (open_ (r.m l) l / scale) * scale + scale :=
    by
      have := Int.lt_ediv_add_one_mul_self (open_ (r.m l) l) pos
      rwa [Int.add_mul, Int.one_mul] at this
  have first : (r.missing l : Int) ≤ -(open_ (r.m l) l / scale) - (l.posPnl.toNat + l.lockedMm.toNat : Nat) := by
    omega
  have second : (r.missing l : Int) ≤ (Positions.most : Int) - (l.posPnl.toNat + l.lockedMm.toNat : Nat) := by
    omega
  have one := Int.mul_le_mul_of_nonneg_right first (Int.le_of_lt pos)
  have two := Int.mul_le_mul_of_nonneg_right second (Int.le_of_lt pos)
  rw [Int.sub_mul, Int.neg_mul] at one
  rw [Int.sub_mul] at two
  unfold owes
  omega

/-- A position that is there after a refresh or a closing was there before, with the same market, side and units, and it
was not broke. -/
theorem g3_back {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (once : ((positions r.after r.portfolio.key).map (·.marketId)).Nodup) (l' : Rec.Leg)
    (inside : l' ∈ positions r.after r.portfolio.key) : ∃ l ∈ positions r.c r.portfolio.key, ¬ r.Broke l ∧
      l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis ∧
      OnlyMoneyMoved (r.m l) (marketAt r.after l.market) := by
  obtain ⟨each, back⟩ := Proofs.PortfolioThen.positionsStay r which h
  obtain ⟨l, member, number, whole, notDone, unspent⟩ := back l' inside
  obtain ⟨moved, stays⟩ := each l member whole unspent
  obtain ⟨x, x_mem, x_is⟩ := stays notDone
  have eq : l' = x := Lock.one_per_market.numbered_once once inside x_mem (by rw [x_is]; exact number.symm)
  refine ⟨l, member, whole, ?_, ?_, ?_, moved⟩ <;> rw [eq, x_is]

/-- A closing takes from the bankruptcy buffer no more than one portfolio owes beyond its own money, rounded up, and
    afterwards
that portfolio holds nothing in the market. -/
theorem closing_pays (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b) (_key : (marketAt a k).bankruptcyBufferAuth ∉ sg)
    (op : byteArrayRead data 0 = IxOp.liquidate) : (marketAt a k).bankruptcyBuffer ≤ (marketAt b k).bankruptcyBuffer ∨
    ∃ p, PortfolioOf a dep.progId dex p ∧ PortfolioOf b dep.progId dex p ∧ held b p k = [] ∧
      (((marketAt a k).bankruptcyBuffer.toNat : Int) - (marketAt b k).bankruptcyBuffer.toNat) * scale ≤ short a k p +
          scale := by
  have saneB : Sane b dep.progId dex := by
    obtain ⟨e, ne, c₀, history, fresh, old⟩ := s.reached
    exact (Proofs.Never.reached_sane Proofs.Never.opsStep
      ⟨e, ne, c₀, _, fresh, path_append old (.entry s.step (.nil _))⟩).2 dex
  refine g3_call dep dex k a b metas sg data calls s (.inr op) (Q := fun b => Sane b dep.progId dex →
    MarketOf b dep.progId dex k → (marketAt a k).bankruptcyBuffer ≤ (marketAt b k).bankruptcyBuffer ∨
      ∃ p, PortfolioOf a dep.progId dex p ∧ PortfolioOf b dep.progId dex p ∧ held b p k = [] ∧
        (((marketAt a k).bankruptcyBuffer.toNat : Int) - (marketAt b k).bankruptcyBuffer.toNat) * scale ≤ short a k p +
            scale)
    (fun r which h pid same _ saneAfter _ => ?_) saneB s.after
  have was := s.before
  rw [← pid] at was saneAfter ⊢
  rw [← same] at was ⊢
  have shown := g3_committed r which h.1
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which h.1
  have whole := Proofs.PortfolioRan.wholePortfolio r which h
  by_cases mine : k ∈ r.portfolio.key :: r.markets.map (·.key)
  rotate_left
  · left
    unfold marketAt
    rw [only k mine]
    exact UInt64.le_refl _
  rcases List.mem_cons.mp mine with first | listed
  · exact absurd (whole.2.1.2.1.symm.trans (first ▸ was.2.1)) (by decide)
  obtain ⟨a_, inside, key⟩ := List.mem_map.mp listed
  have dex_ : dex = r.dex.key := was.2.2.2.symm.trans (key ▸ (whole.2.2.2.2 a_ inside).2)
  obtain ⟨l, member, market⟩ := List.mem_map.mp (whole.2.2.1.mem_iff.mp listed)
  have market_ : marketAt r.committed k = marketAt r.after k := by
    unfold marketAt
    rw [shown]
  by_cases spent : r.Spent l
  · left
    have more := (Proofs.PortfolioMoney.marketMoney r which h l member).2.2.2.2.1 spent
    simp only [PortfolioText.Call.m, market] at more
    rw [market_]
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  have money := (Proofs.PortfolioMoney.marketMoney r which h l member).2.2.2.1 spent
  have paid : (marketAt r.after k).bankruptcyBuffer.toNat + min (r.missing l) (marketAt r.c k).bankruptcyBuffer.toNat =
      (marketAt r.c k).bankruptcyBuffer.toNat := by
    simp only [PortfolioText.Call.m, market] at money
    exact money
  rw [market_]
  by_cases none_ : r.missing l = 0
  · left
    rw [none_, Nat.zero_min, Nat.add_zero] at paid
    exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq paid.symm)
  right
  obtain ⟨side, owed⟩ := g3_missing r l (Nat.pos_of_ne_zero none_)
  refine ⟨r.portfolio.key, dex_ ▸ whole.2.1, ?_, ?_, ?_⟩
  · have now := (Proofs.PortfolioSane.headerStays r which h).2.2.2.1
    unfold PortfolioOf portfolioAt at now ⊢
    rw [shown, dex_]
    exact now
  · have is : PortfolioOf r.committed r.pid dex r.portfolio.key := by
      have now := (Proofs.PortfolioSane.headerStays r which h).2.2.2.1
      unfold PortfolioOf portfolioAt at now ⊢
      rw [shown, dex_]
      exact now
    have positions_ : positions r.committed r.portfolio.key = positions r.after r.portfolio.key := by
      unfold positions
      rw [shown]
    have once := (saneAfter.2.1 _ is).2.2.1
    rw [positions_] at once
    refine List.eq_nil_iff_forall_not_mem.mpr fun y inHeld => ?_
    unfold held sided at inHeld
    obtain ⟨inSided, atK⟩ := List.mem_filter.mp inHeld
    have inAfter := (List.mem_filter.mp inSided).1
    rw [positions_] at inAfter
    obtain ⟨x, x_mem, whole_, at_, -⟩ := g3_back r which h once y inAfter
    have eq : x = l := Lock.one_per_market h.2 whole.2.1 member x_mem
      ((at_.symm.trans (of_decide_eq_true atK)).trans market.symm)
    exact whole_ (eq ▸ Nat.pos_of_ne_zero none_)
  · have inHeld : l ∈ held r.c r.portfolio.key k := by
      unfold held sided
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨member, decide_eq_true side⟩, decide_eq_true market⟩
    have nonneg : ∀ (ls : List Int), (∀ x ∈ ls, 0 ≤ x) → ∀ x ∈ ls, x ≤ ls.sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons y ys ih =>
        intro all x m
        have rest : ∀ z ∈ ys, 0 ≤ z := fun z h => all z (List.mem_cons_of_mem _ h)
        have total : ∀ zs : List Int, (∀ z ∈ zs, 0 ≤ z) → 0 ≤ zs.sum := by
          intro zs
          induction zs with
          | nil => simp
          | cons w ws ih2 =>
            intro all2
            have := all2 w List.mem_cons_self
            have := ih2 fun z h => all2 z (List.mem_cons_of_mem _ h)
            rw [List.sum_cons]
            omega
        have := all y List.mem_cons_self
        have := total ys rest
        rw [List.sum_cons]
        rcases List.mem_cons.mp m with rfl | m
        · omega
        · have := ih rest x m
          omega
    have part : owes (marketAt r.c k) l ≤ short r.c k r.portfolio.key := by
      unfold short
      refine nonneg _ (fun x here => ?_) _ (List.mem_map_of_mem inHeld)
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp here
      unfold owes
      omega
    have drop : ((marketAt r.c k).bankruptcyBuffer.toNat : Int) - (marketAt r.after k).bankruptcyBuffer.toNat ≤
        r.missing l := by
      omega
    have pos : (0 : Int) ≤ scale := by decide
    have := Int.mul_le_mul_of_nonneg_right drop pos
    have same_ : r.m l = marketAt r.c k := by
      unfold PortfolioText.Call.m
      rw [market]
    rw [same_] at owed
    omega

/-- Time passes, or empty accounts are removed: the invariant stays. -/
theorem within_quiet (dep : Deployment) (dex k : Pubkey) (a b : Chain) (start allowed : Nat)
    (reached : Reached Percolator.Core.program dep a) (market : MarketOf a dep.progId dex k)
    (still : b = reapZeroLamportAccounts a ∨ (a.slot.toNat ≤ b.slot.toNat ∧ b.accts = a.accts))
    (now : MarketOf b dep.progId dex k) (within : Within a dep.progId dex k start allowed) :
    Within b dep.progId dex k start allowed := by
  have ours : dep.progId ≠ Pubkey.zero := reached.2.1
  have q : Never.Quiet dep.progId a b := by
    rcases still with rfl | ⟨-, accts⟩
    · exact Never.quiet_reap ours
    · exact Never.quiet_time accts
  have kData : (b.acctOrEmpty k).data = (a.acctOrEmpty k).data := q.data k market.1 now.1
  have sameM : marketAt b k = marketAt a k := by simp only [marketAt, kData]
  have old : ∀ p, PortfolioOf b dep.progId dex p →
      PortfolioOf a dep.progId dex p ∧ short b k p = short a k p := by
    intro p is
    have owner : (a.acctOrEmpty p).owner = dep.progId :=
      (q.records dex p (.inr (.inl is))).symm.trans is.1
    have data := q.data p owner is.1
    refine ⟨?_, ?_⟩
    · unfold PortfolioOf portfolioAt at is ⊢
      rw [data] at is
      exact ⟨owner, is.2⟩
    · simp only [short, held, sided, positions, sameM, data]
  intro ps once all
  rw [sameM, List.map_congr_left fun p here => (old p (all p here)).2]
  exact within ps once fun p here => (old p (all p here)).1

theorem g6_owes_nonneg (m : Rec.Market) (l : Rec.Leg) : 0 ≤ owes m l := by
  unfold owes
  omega

theorem g6_owes_index (m m' : Rec.Market) (l : Rec.Leg) (same : index m l.side = index m' l.side) :
    owes m l = owes m' l := by
  unfold owes open_
  rw [same]

/-- A position that is settled owes nothing. -/
theorem settled_owes_nothing (m : Rec.Market) (l : Rec.Leg) (settled : l.entryK = index m l.side) : owes m l = 0 := by
  have zero : open_ m l = 0 := by
    unfold open_
    rw [settled, Int.sub_self, Int.mul_zero]
  have h : scale = 10000000000 := by decide
  unfold owes
  rw [zero, h]
  omega

/-- At the start: nothing beyond own money, rounded up to whole units, is nothing at all. -/
theorem short_at_start (dep : Deployment) (dex k p : Pubkey) (c : Chain)
    (_reached : Reached Percolator.Core.program dep c) (_there : PortfolioOf c dep.progId dex p)
    (none : shortIn c k p = 0) : short c k p = 0 := by
  unfold short
  apply Proofs.Lent.sum_zero
  intro l here
  unfold held sided at here
  obtain ⟨here, atK⟩ := List.mem_filter.mp here
  obtain ⟨here, notFlat⟩ := List.mem_filter.mp here
  have atK : l.market = k := of_decide_eq_true atK
  have notFlat : l.side ≠ SIDE_FLAT := of_decide_eq_true notFlat
  have zero : shortBy c l = 0 := by
    have : shortBy c l ≤ shortIn c k p :=
      Proofs.SaneStep.le_sum (shortBy c) (List.mem_filter.mpr ⟨here, decide_eq_true atK⟩)
    omega
  unfold shortBy booked result PortfolioText.resultOf at zero
  rw [ite_eq_right notFlat, atK] at zero
  have hs : scale = 10000000000 := by decide
  have hS : ((POS_SCALE.toNat : Int) * (K_SCALE.toNat : Int)) = 10000000000 := by decide
  simp only [hS] at zero
  unfold owes open_
  rw [hs]
  generalize (l.rawBasis.toNat : Int) * ((index (marketAt c k) l.side).toNat - l.entryK.toNat) = y at zero ⊢
  generalize max (marketAt c k).totalPosPnl.toNat l.posPnl.toNat = w at zero
  generalize l.posPnl.toNat = g at zero ⊢
  generalize l.lockedMm.toNat = lk at zero ⊢
  generalize Positions.most = M at zero ⊢
  omega

/-! ## The sentence -/

theorem g6_reached_after (dep : Deployment) (a b : Chain) (e : TxEntry)
    (reached : Reached Percolator.Core.program dep a) (step : EntryStep dep a e b) :
    Reached Percolator.Core.program dep b := by
  obtain ⟨entry, ne, c₀, history, fresh, old⟩ := reached
  exact ⟨entry, ne, c₀, _, fresh, path_append old (.entry step (.nil _))⟩

theorem g6_held_one (c : Chain) (pid dex k p : Pubkey) (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) :
    (held c p k).length ≤ 1 := by
  obtain ⟨-, -, once, each⟩ := sane.2.1 p is
  have sub : (held c p k).Sublist (positions c p) := by
    unfold held sided
    generalize positions c p = P
    exact List.filter_sublist.trans List.filter_sublist
  have ids : ∀ l ∈ held c p k, l.marketId = (marketAt c k).marketId := by
    intro l here
    have atK : l.market = k := by
      unfold held at here
      exact of_decide_eq_true (List.mem_filter.mp here).2
    rw [(each l (sub.subset here)).2.1, atK]
  revert once sub ids
  generalize held c p k = L
  generalize positions c p = P
  generalize (marketAt c k).marketId = m
  intro once sub ids
  have nodup := (sub.map (fun l => l.marketId)).nodup once
  match L, nodup, ids with
  | [], _, _ => exact Nat.zero_le _
  | [_], _, _ => exact Nat.le_refl _
  | x :: y :: _, nodup, ids =>
    have hx := ids x List.mem_cons_self
    have hy := ids y (List.mem_cons_of_mem _ List.mem_cons_self)
    simp [hx, hy] at nodup

theorem g6_sum_nonneg {α : Type} (f : α → Int) (nonneg : ∀ x, 0 ≤ f x) : ∀ l : List α, 0 ≤ (l.map f).sum
  | [] => by simp
  | x :: l => by
    have := g6_sum_nonneg f nonneg l
    have := nonneg x
    simp only [List.map_cons, List.sum_cons]
    omega

theorem g6_mem_le_sum {α : Type} (f : α → Int) (nonneg : ∀ x, 0 ≤ f x) {x : α} :
    ∀ {l : List α}, x ∈ l → f x ≤ (l.map f).sum
  | y :: l, here => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp here with rfl | there
    · have := g6_sum_nonneg f nonneg l
      omega
    · have := g6_mem_le_sum f nonneg there
      have := nonneg y
      omega

theorem g6_sum_filter {α : Type} (f g : α → Int) (q : α → Bool) : ∀ l : List α,
    (∀ x ∈ l, q x = true → f x ≤ g x) → (∀ x ∈ l, q x = false → f x ≤ 0) →
    (l.map f).sum ≤ ((l.filter q).map g).sum
  | [], _, _ => by simp
  | x :: l, on, off => by
    have ih := g6_sum_filter f g q l (fun y h => on y (List.mem_cons_of_mem _ h))
      (fun y h => off y (List.mem_cons_of_mem _ h))
    cases h : q x
    · have := off x List.mem_cons_self h
      simp only [List.map_cons, List.sum_cons, List.filter_cons, h, Bool.false_eq_true, ↓reduceIte]
      omega
    · have := on x List.mem_cons_self h
      simp only [List.map_cons, List.sum_cons, List.filter_cons, h, ↓reduceIte]
      omega

/-- Removing the emptied accounts leaves an account or takes its data. -/
theorem g6_emptied (c c' : Chain) (a : Pubkey) : (removeEmptied c c').acctOrEmpty a = c'.acctOrEmpty a ∨
    ((removeEmptied c c').acctOrEmpty a).data.size = 0 := by
  cases get : c'.accts a with
  | none => exact .inl (by simp only [Chain.acctOrEmpty, removeEmptied, get])
  | some x =>
    by_cases gone : x.lamports = 0 ∧ ¬ SameAcct (c'.acctOrEmpty a) (c.acctOrEmpty a)
    · have removed : (removeEmptied c c').accts a = none := by
        simp only [removeEmptied, get, gone, not_false_eq_true, and_self, ↓reduceIte]
      exact .inr (by simp only [Chain.acctOrEmpty, removed]; rfl)
    · have found : (removeEmptied c c').accts a = some x := by
        simp only [removeEmptied, get, gone, ↓reduceIte]
      exact .inl (by simp only [Chain.acctOrEmpty, found, get])

/-- A price update of another market changes neither a portfolio nor the market `k`. -/
theorem g6_other_price (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b)
    (op : byteArrayRead data 0 = IxOp.updateOracle) (unnamed : ∀ m ∈ metas, m.key ≠ k) :
    (marketAt b k).bankruptcyBuffer = (marketAt a k).bankruptcyBuffer ∧
    ∀ p, PortfolioOf b dep.progId dex p → PortfolioOf a dep.progId dex p ∧ held b p k = held a p k := by
  refine Proofs.Pays.of_call (Q := fun b => (marketAt b k).bankruptcyBuffer = (marketAt a k).bankruptcyBuffer ∧
      ∀ p, PortfolioOf b dep.progId dex p → PortfolioOf a dep.progId dex p ∧ held b p k = held a p k)
    Percolator.Core.itself s.reached.1 op s.step (fun d ok pid same ms _ => ?_)
  obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed Cranks.routes_price ok
  have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
  let call : Cranks.Price := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have lim := call_limits dep s.reached call same pid done
  obtain ⟨-, -, record, only⟩ := Cranks.price_effect call lim done
  have named : ∃ m ∈ metas, m.key = call.mkt.key := by
    rw [← ms]
    exact ⟨_, List.getElem_mem _, rfl⟩
  obtain ⟨m, inMetas, isKey⟩ := named
  have other : k ≠ call.mkt.key := fun e => unnamed m inMetas (isKey.trans e.symm)
  have kSame : d.committed.acctOrEmpty k = a.acctOrEmpty k := by
    rw [← same]
    exact only k (by simpa using other)
  refine ⟨by simp only [marketAt, kSame], fun p is => ?_⟩
  have notMkt : p ≠ call.mkt.key := by
    intro e
    have size : (d.committed.acctOrEmpty p).data.size = Rec.Portfolio.accountSize.toNat := is.2.1
    have after : (d.after.acctOrEmpty call.mkt.key).data.size = Rec.Market.size.toNat := record.2.2.1
    have either : (d.after.acctOrEmpty p).data.size = (d.committed.acctOrEmpty p).data.size ∨
        (d.after.acctOrEmpty p).data.size = 0 := by
      rw [d.after_eq ok]
      rcases g6_emptied d.c d.committed p with h | h
      · exact .inl (by rw [h])
      · exact .inr h
    rw [← e] at after
    rcases either with h | h
    · rw [after, size] at h
      exact absurd h (by decide)
    · rw [after] at h
      exact absurd h (by decide)
  have pSame : d.committed.acctOrEmpty p = a.acctOrEmpty p := by
    rw [← same]
    exact only p (by simpa using notMkt)
  refine ⟨?_, by simp only [held, sided, positions, pSame]⟩
  unfold PortfolioOf portfolioAt at is ⊢
  rwa [pSame] at is

/-- A call that is no price update keeps the invariant, with one unit more for its rounding. -/
theorem within_call (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall) (start allowed : Nat)
    (s : Step dep dex k a (.ours metas sg data calls) b) (key : (marketAt a k).bankruptcyBufferAuth ∉ sg)
    (quiet : ¬ UpdatesPrice k (.ours metas sg data calls)) (within : Within a dep.progId dex k start allowed) :
    Within b dep.progId dex k start (allowed + 1) := by
  have reachedB := g6_reached_after dep a b _ s.reached s.step
  have saneA : Sane a dep.progId dex := (Never.reached_sane Never.opsStep s.reached).2 dex
  have saneB : Sane b dep.progId dex := (Never.reached_sane Never.opsStep reachedB).2 dex
  have scaleIs : scale = 10000000000 := by decide
  have nonneg : ∀ p, 0 ≤ short a k p := fun p => g6_sum_nonneg _ (g6_owes_nonneg _) _
  have stays : ∀ l : Rec.Leg, owes (marketAt b k) l = owes (marketAt a k) l := fun l =>
    g6_owes_index _ _ l (index_stays dep dex k a b _ s quiet l.side)
  have less : ∀ p, PortfolioOf b dep.progId dex p →
      (∀ l ∈ held b p k, l ∈ held a p k ∨ l.entryK = index (marketAt b k) l.side) → short b k p ≤ short a k p := by
    intro p is from_
    have one := g6_held_one b _ dex k p saneB is
    have sum : short b k p = ((held b p k).map (owes (marketAt b k))).sum := rfl
    rw [sum]
    generalize held b p k = L at one from_ ⊢
    match L, one, from_ with
    | [], _, _ => exact nonneg p
    | [l], _, from_ =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
      rcases from_ l List.mem_cons_self with old | settled
      · rw [stays]
        exact g6_mem_le_sum _ (g6_owes_nonneg _) old
      · rw [settled_owes_nothing _ _ settled]
        exact nonneg p
    | _ :: _ :: _, one, _ => exact absurd one (by simp)
  -- when no portfolio is closed
  have simple : (marketAt a k).bankruptcyBuffer ≤ (marketAt b k).bankruptcyBuffer →
      (∀ p, PortfolioOf b dep.progId dex p → short b k p = 0 ∨
        PortfolioOf a dep.progId dex p ∧ short b k p ≤ short a k p) →
      Within b dep.progId dex k start (allowed + 1) := by
    intro buf each ps once all
    have sum : (ps.map (short b k)).sum ≤
        ((ps.filter fun p => decide (PortfolioOf a dep.progId dex p)).map (short a k)).sum := by
      apply g6_sum_filter
      · intro p here is
        rcases each p (all p here) with zero | ⟨-, le⟩
        · rw [zero]
          exact nonneg p
        · exact le
      · intro p here isNot
        rcases each p (all p here) with zero | ⟨was, -⟩
        · omega
        · exact absurd was (of_decide_eq_false isNot)
    have old := within _ (List.filter_sublist.nodup once)
      (fun p here => of_decide_eq_true (List.mem_filter.mp here).2)
    have buf : (marketAt a k).bankruptcyBuffer.toNat ≤ (marketAt b k).bankruptcyBuffer.toNat :=
        UInt64.le_iff_toNat_le.mp buf
    rw [scaleIs] at old ⊢
    omega
  by_cases close : byteArrayRead data 0 = IxOp.liquidate
  · have each := fun p (is : PortfolioOf b dep.progId dex p) =>
      settles_by_portfolio dep dex k a b metas sg data calls s (.inr close) p is
    rcases closing_pays dep dex k a b metas sg data calls s key close with buf | ⟨p₀, was, _, gone, paid⟩
    · exact simple buf fun p is => .inr ⟨(each p is).1, less p is (each p is).2⟩
    intro ps once all
    have sum : (ps.map (short b k)).sum ≤ ((ps.filter fun p => decide (p ≠ p₀)).map (short a k)).sum := by
      apply g6_sum_filter
      · intro p here _
        exact less p (all p here) (each p (all p here)).2
      · intro p _ isNot
        have : p = p₀ := Classical.not_not.mp (of_decide_eq_false isNot)
        rw [this]
        unfold short
        rw [gone]
        exact Int.le_refl 0
    have old := within (p₀ :: ps.filter fun p => decide (p ≠ p₀))
      (List.nodup_cons.mpr ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2 rfl, List.filter_sublist.nodup once⟩)
      (fun p here => by
        rcases List.mem_cons.mp here with rfl | there
        · exact was
        · exact (each p (all p (List.mem_filter.mp there).1)).1)
    simp only [List.map_cons, List.sum_cons] at old
    rw [scaleIs] at old paid ⊢
    omega
  have buf := bankruptcyBuffer_stands dep dex k a b metas sg data calls s key close
  by_cases refresh : byteArrayRead data 0 = IxOp.refreshLeg
  · refine simple buf fun p is => ?_
    have h := settles_by_portfolio dep dex k a b metas sg data calls s (.inl refresh) p is
    exact .inr ⟨h.1, less p is h.2⟩
  by_cases trade : byteArrayRead data 0 ∈ [IxOp.trade, IxOp.tradeWithMatcher, IxOp.takeover]
  · refine simple buf fun p is => ?_
    have h := settles_by_trade dep dex k a b metas sg data calls s trade p is
    exact .inr ⟨h.1, less p is h.2⟩
  by_cases price : byteArrayRead data 0 = IxOp.updateOracle
  · have unnamed : ∀ m ∈ metas, m.key ≠ k := fun m inMetas e =>
      quiet (by simpa [UpdatesPrice, price] using ⟨m, inMetas, e⟩)
    have h := g6_other_price dep dex k a b metas sg data calls s price unnamed
    refine simple buf fun p is => .inr ⟨(h.2 p is).1, less p is fun l here => .inl ?_⟩
    rwa [(h.2 p is).2] at here
  refine simple buf fun p is => ?_
  have rest : byteArrayRead data 0 ∉ [IxOp.refreshLeg, IxOp.liquidate, IxOp.trade,
      IxOp.tradeWithMatcher, IxOp.takeover, IxOp.updateOracle] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at trade ⊢
    exact ⟨refresh, close, trade.1, trade.2.1, trade.2.2, price⟩
  rcases settles_by_rest dep dex k a b metas sg data calls s rest p is with empty | ⟨was, old⟩
  · exact .inl (by simp [short, empty])
  · exact .inr ⟨was, less p is fun l here => .inl (old l here)⟩

/-- A step that is no instruction of the program changes no market, with or without portfolios. -/
theorem g6_other_bankruptcyBuffer (dep : Deployment) (dex k : Pubkey) (a b : Chain) (other : Pubkey)
    (s : Step dep dex k a (.other other) b) : (marketAt b k).bankruptcyBuffer = (marketAt a k).bankruptcyBuffer := by
  have q : Never.Quiet dep.progId a b := Never.quiet_other s.reached.2.1 s.step
  have data := q.data k s.before.1 s.after.1
  simp only [marketAt, data]

/-- A step that is no instruction of the program keeps the invariant. -/
theorem within_other (dep : Deployment) (dex k : Pubkey) (a b : Chain) (other : Pubkey) (start allowed : Nat)
    (s : Step dep dex k a (.other other) b) (within : Within a dep.progId dex k start allowed) :
    Within b dep.progId dex k start (allowed + 1) := by
  have quiet : ¬ UpdatesPrice k (.other other) := by simp [UpdatesPrice]
  have old := fun p (is : PortfolioOf b dep.progId dex p) => settles_by_others dep dex k a b other s p is
  have same : ∀ p, PortfolioOf b dep.progId dex p → short b k p = short a k p := by
    intro p is
    unfold short
    rw [(old p is).2.1]
    exact congrArg List.sum (List.map_congr_left fun l _ =>
      g6_owes_index _ _ l (index_stays dep dex k a b _ s quiet l.side))
  intro ps once all
  have before := within ps once fun p here => (old p (all p here)).1
  have buf := g6_other_bankruptcyBuffer dep dex k a b other s
  have scaleIs : scale = 10000000000 := by decide
  rw [buf, List.map_congr_left fun p here => same p (all p here)]
  rw [scaleIs] at before ⊢
  omega

/-- A price update leaves the bankruptcy buffer, with or without portfolios. -/
theorem g6_price_bankruptcyBuffer (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a
    e b)
    (price : UpdatesPrice k e) : (marketAt b k).bankruptcyBuffer = (marketAt a k).bankruptcyBuffer := by
  cases e with
  | other => simp [UpdatesPrice] at price
  | ours metas sg data calls =>
    have op : byteArrayRead data 0 = IxOp.updateOracle := by
      simp only [UpdatesPrice, decide_eq_true_eq] at price
      exact price.1
    have after := s.after
    refine Proofs.Pays.of_call (Q := fun b => MarketOf b dep.progId dex k → (marketAt b k).bankruptcyBuffer =
      (marketAt a k).bankruptcyBuffer) Percolator.Core.itself s.reached.1 op s.step (fun d ok pid same _ _ is => ?_)
          after
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed Cranks.routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Cranks.Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have lim := call_limits dep s.reached call same pid done
    obtain ⟨now, -, record, only⟩ := Cranks.price_effect call lim done
    rw [← same]
    by_cases named : k = call.mkt.key
    · have size : (d.after.acctOrEmpty call.mkt.key).data.size = Rec.Market.size.toNat := record.2.2.1
      have kept : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
        rw [← named, d.after_eq ok] at size
        rw [d.after_eq ok]
        rcases g6_emptied d.c d.committed k with h | h
        · exact h
        · rw [h] at size
          exact absurd size (by decide)
      have eq : marketAt d.after call.mkt.key = call.mkt.after := rfl
      have before : marketAt d.c call.mkt.key = call.mkt.before := rfl
      have m : marketAt d.committed k = marketAt d.after k := by simp only [marketAt, kept]
      rw [m, named, eq, before, now]
    · have kSame : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := only k (by simpa using named)
      simp only [marketAt, kSame]

theorem g6_price_arith (after before paid : Int) (raw fall one allowed : Nat)
    (sum : after ≤ before + (raw : Int) * (fall : Int)) (fits : raw * fall ≤ one * 10000000000)
    (within : before + paid * 10000000000 ≤ (allowed : Int) * 10000000000) :
    after + paid * 10000000000 ≤ ((allowed + one : Nat) : Int) * 10000000000 := by
  have fits := Int.ofNat_le.mpr fits
  rw [Int.natCast_mul, Int.natCast_mul] at fits
  generalize (raw : Int) * (fall : Int) = lost at sum fits
  omega

/-- A price update adds at most one step. -/
theorem within_price (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (start allowed value : Nat)
    (s : Step dep dex k a e b) (price : UpdatesPrice k e) (worth : sideValue (marketAt a k) ≤ value)
    (within : Within a dep.progId dex k start allowed) :
    Within b dep.progId dex k start (allowed + oneStep value (marketAt a k)) := by
  have old := fun p (is : PortfolioOf b dep.progId dex p) => price_leaves dep dex k a b e s price p is
  intro ps once all
  have allA : ∀ p ∈ ps, PortfolioOf a dep.progId dex p := fun p here => (old p (all p here)).1
  have before := within ps once allA
  have buf : (marketAt b k).bankruptcyBuffer = (marketAt a k).bankruptcyBuffer :=
      g6_price_bankruptcyBuffer dep dex k a b e s price
  have after : ps.map (short b k) = ps.map fun p => ((held a p k).map (owes (marketAt b k))).sum :=
    List.map_congr_left fun p here => by
      unfold short
      rw [(old p (all p here)).2.1]
  have sum := sides_sum dep dex k a s.reached s.before ps once allA (marketAt b k)
    ((marketAt a k).markPrice.toNat * (marketAt a k).maxMoveBps.toNat / 10000 * K_SCALE.toNat)
    (fun side units some => price_index dep dex k a b e s price side units some)
    (one_side_falls dep dex k a b e s price)
  have fits := step_fits (max (marketAt a k).rawBasisLong.toNat (marketAt a k).rawBasisShort.toNat)
    (marketAt a k).markPrice.toNat (marketAt a k).maxMoveBps.toNat value (by
      have h : POS_SCALE.toNat = 1000000 := by decide
      unfold sideValue at worth
      rwa [h] at worth)
  have hK : K_SCALE.toNat = 10000 := by decide
  have scaleIs : scale = 10000000000 := by decide
  rw [hK] at sum
  rw [buf, after]
  unfold oneStep
  rw [scaleIs] at before ⊢
  exact g6_price_arith _ _ _ _ _ _ _ sum fits before

theorem plain_path {dep : Deployment} {k : Pubkey} {value : Nat} {a b : Chain} {fs : List TxEntry}
    (h : HistoryPath (StepWithin dep k value) a fs b) : HistoryPath (EntryStep dep) a fs b := by
  induction h with
  | nil => exact .nil _
  | entry step _ ih => exact .entry step.1 ih
  | reap _ ih => exact .reap ih
  | time slot accts _ ih => exact .time slot accts ih

/-- The invariant along a history, one step of the price more for each update. `c` is where the market is known. -/
theorem within_run (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (value start : Nat)
    (reached : Reached Percolator.Core.program dep c) (market : MarketOf c dep.progId dex k)
    (end_ : MarketOf c' dep.progId dex k) (sameId : (marketAt c' k).marketId = (marketAt c k).marketId)
    (open_ : (marketAt c' k).status ≠ STATUS_RESOLVED) :
    ∀ a fs b, HistoryPath (StepWithin dep k value) a fs b → b = c' →
      ∀ gone, HistoryPath (EntryStep dep) c gone a → KeySignsNothing (marketAt c k).bankruptcyBufferAuth fs → ∀ allowed,
      Within a dep.progId dex k start allowed →
      Within b dep.progId dex k start
        (allowed + (fs.filter (UpdatesPrice k)).length * oneStep value (marketAt c k) + fs.length) := by
  intro a fs b path
  have plain : ∀ {a b fs}, HistoryPath (StepWithin dep k value) a fs b → HistoryPath (EntryStep dep) a fs b :=
    plain_path
  induction path with
  | nil => intro _ _ _ _ allowed within; simpa using within
  | @entry a mid b e fs one rest ih =>
    intro isEnd gone before inside allowed within
    have reachedA : Reached Percolator.Core.program dep a := by
      obtain ⟨entry, ne, c₀, history, fresh, old⟩ := reached
      exact ⟨entry, ne, c₀, _, fresh, path_append old before⟩
    have thereA := still_there dep dex k c a c' gone _ reached before (plain (isEnd ▸ HistoryPath.entry one rest))
      market end_ sameId open_
    have after : HistoryPath (EntryStep dep) c (gone ++ [e]) mid := path_append before (.entry one.1 (.nil _))
    have thereB := still_there dep dex k c mid c' _ _ reached after (plain (isEnd ▸ rest)) market end_ sameId open_
    have s : Step dep dex k a e mid := ⟨reachedA, one.1, thereA.1, thereB.1, thereB.2.1.trans thereA.2.1.symm,
      thereB.2.2.1⟩
    have size : oneStep value (marketAt a k) = oneStep value (marketAt c k) := by
      unfold oneStep
      rw [thereA.2.2.2.1]
    have next : Within mid dep.progId dex k start
        (allowed + (if UpdatesPrice k e then oneStep value (marketAt c k) else 0) + 1) := by
      by_cases price : UpdatesPrice k e
      · rw [ite_eq_left price]
        have := within_price dep dex k a mid e _ allowed value s price (one.2 price) within
        rw [size] at this
        intro ps once all
        exact Int.le_trans (this ps once all) (Int.mul_le_mul_of_nonneg_right (by omega) (by decide))
      · rw [ite_eq_right price, Nat.add_zero]
        cases e with
        | ours metas sg data calls =>
          have key : (marketAt a k).bankruptcyBufferAuth ∉ sg := by
            rw [thereA.2.2.2.2]
            exact inside metas sg data calls List.mem_cons_self
          exact within_call dep dex k a mid metas sg data calls _ _ s key price within
        | other other => exact within_other dep dex k a mid other _ _ s within
    have done := ih isEnd _ after
      (fun metas sg data calls h => inside metas sg data calls (List.mem_cons_of_mem _ h)) _ next
    intro ps once all
    refine Int.le_trans (done ps once all) (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ?_) (by decide))
    rw [List.filter_cons]
    split <;> simp [Nat.add_mul] <;> omega
  | @reap a b fs rest ih =>
    intro isEnd gone before inside allowed within
    have reachedA : Reached Percolator.Core.program dep a := by
      obtain ⟨entry, ne, c₀, history, fresh, old⟩ := reached
      exact ⟨entry, ne, c₀, _, fresh, path_append old before⟩
    have after : HistoryPath (EntryStep dep) c gone (reapZeroLamportAccounts a) := by
      simpa using path_append before (.reap (.nil _))
    have thereA := still_there dep dex k c a c' gone _ reached before (plain (isEnd ▸ HistoryPath.reap rest))
      market end_ sameId open_
    have thereB := still_there dep dex k c _ c' gone _ reached after (plain (isEnd ▸ rest)) market end_ sameId open_
    exact ih isEnd gone after inside allowed
      (within_quiet dep dex k a _ _ _ reachedA thereA.1 (.inl rfl) thereB.1 within)
  | @time a mid b fs slot accts rest ih =>
    intro isEnd gone before inside allowed within
    have reachedA : Reached Percolator.Core.program dep a := by
      obtain ⟨entry, ne, c₀, history, fresh, old⟩ := reached
      exact ⟨entry, ne, c₀, _, fresh, path_append old before⟩
    have after : HistoryPath (EntryStep dep) c gone mid := by
      simpa using path_append before (.time slot accts (.nil _))
    have thereA := still_there dep dex k c a c' gone _ reached before (plain (isEnd ▸ HistoryPath.time slot accts rest))
      market end_ sameId open_
    have thereB := still_there dep dex k c mid c' gone _ reached after (plain (isEnd ▸ rest)) market end_ sameId open_
    exact ih isEnd gone after inside allowed
      (within_quiet dep dex k a _ _ _ reachedA thereA.1 (.inr ⟨slot, accts⟩) thereB.1 within)

/-- What the invariant says of the bankruptcy buffer alone. -/
theorem within_bankruptcyBuffer {c : Chain} {pid dex k : Pubkey} {start allowed : Nat}
    (within : Within c pid dex k start allowed) : start ≤ (marketAt c k).bankruptcyBuffer.toNat + allowed := by
  have last := within [] List.nodup_nil (by simp)
  simp only [List.map_nil, List.sum_nil, Int.zero_add] at last
  have pos : (0 : Int) < scale := by decide
  have := Int.le_of_mul_le_mul_right last pos
  omega

theorem oneStepPerUpdate : OneStepPerUpdate := by
  intro dep dex k c c' es value reached market none m path keys end_ sameId open_
  have start : Within c dep.progId dex k m.bankruptcyBuffer.toNat 0 := by
    intro ps once all
    have zero : (ps.map (short c k)).sum = 0 :=
      Proofs.Lent.sum_zero _ _ fun p here => short_at_start dep dex k p c reached (all p here) (none p (all p here))
    rw [zero]
    change 0 + ((m.bankruptcyBuffer.toNat : Int) - m.bankruptcyBuffer.toNat) * scale ≤ (0 : Int) * scale
    rw [Int.sub_self]
    simp
  have last := within_run dep dex k c c' value m.bankruptcyBuffer.toNat reached market end_ sameId open_ c es c' path
      rfl []
    (.nil _) keys 0 start
  have := within_bankruptcyBuffer last
  rw [Nat.zero_add, ← Nat.add_assoc] at this
  exact this

end Percolator.Core.Proofs.LateKeeper

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.LateKeeper."
