import Percolator.Core.Audit.Headline
import Percolator.Core.Proofs.ExactEach
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.PaysStep

/-!
# `LentCrossMarginBufferComesBack` (4b of the headline page) over the rows of the table

In an active market `S * (pool - lent - owed)` is at least what the open positions have not booked:
`units * (index - entryK)`, summed, plus the remainders of the price steps. Each operation owes that it keeps this (`Balanced`). With every position settled
the sum is 0, so the pool is at least what is lent; lending only happens from an empty pool, so nothing is lent.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exact Percolator.Core.Proofs.Never

/-- The positions of a portfolio on a side in market `k`. -/
def held (c : Chain) (p k : Pubkey) : List Rec.Leg := (sided c p).filter (·.market = k)

/-- What a position has not booked, scaled by `S = POS_SCALE * K_SCALE`. -/
def open_ (m : Rec.Market) (l : Rec.Leg) : Int :=
  (l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat)

def due (c : Chain) (p k : Pubkey) : Int := ((held c p k).map (open_ (marketAt c k))).sum

def dues (c : Chain) (ps : List Pubkey) (k : Pubkey) : Int := (ps.map fun p => due c p k).sum

/-- The market's money that no winner is owed and nobody has lent, scaled the same way, less what the price steps
have left over. -/
def room (m : Rec.Market) : Int :=
  (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
    ((m.realizedPool.toNat : Int) - m.crossMarginLent.toNat - m.totalPosPnl.toNat) -
    ((m.remLong.toNat : Int) + m.remShort.toNat)

/-- The invariant of one market. `ps` holds every portfolio that has something unbooked there. -/
def Balanced (c : Chain) (pid dex k : Pubkey) : Prop :=
  ∃ ps : List Pubkey, ps.Nodup ∧ (∀ p ∈ ps, PortfolioOf c pid dex p) ∧
    (∀ p, PortfolioOf c pid dex p → due c p k ≠ 0 → p ∈ ps) ∧ dues c ps k ≤ room (marketAt c k)

/-- What is kept: an active market is balanced. -/
def Owes (c : Chain) (pid dex k : Pubkey) : Prop :=
  MarketOf c pid dex k → (marketAt c k).status = STATUS_ACTIVE → Balanced c pid dex k

/-! ## The sum does not depend on the list -/

private theorem sum_nonzero (f : Pubkey → Int) : ∀ ps : List Pubkey,
    (ps.map f).sum = ((ps.filter (f · ≠ 0)).map f).sum
  | [] => rfl
  | p :: ps => by
    rw [List.map_cons, List.sum_cons, sum_nonzero f ps]
    by_cases zero : f p = 0
    · rw [List.filter_cons_of_neg (by simpa using zero), zero, Int.zero_add]
    · rw [List.filter_cons_of_pos (by simpa using zero), List.map_cons, List.sum_cons]

private theorem perm_sum {l l' : List Int} (h : l.Perm l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ first second => exact first.trans second

/-- Two lists that name the same portfolios with something unbooked have the same sum. -/
theorem sums_agree {f : Pubkey → Int} {ps qs : List Pubkey} (p : ps.Nodup) (q : qs.Nodup)
    (there : ∀ a ∈ ps, f a ≠ 0 → a ∈ qs) (back : ∀ a ∈ qs, f a ≠ 0 → a ∈ ps) :
    (ps.map f).sum = (qs.map f).sum := by
  rw [sum_nonzero f ps, sum_nonzero f qs]
  refine perm_sum (((List.perm_ext_iff_of_nodup (p.sublist List.filter_sublist)
    (q.sublist List.filter_sublist)).mpr fun a => ?_).map f)
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => ⟨there a h.1 h.2, h.2⟩, fun h => ⟨back a h.1 h.2, h.2⟩⟩

theorem sum_zero {α : Type} (f : α → Int) : ∀ l : List α, (∀ a ∈ l, f a = 0) → (l.map f).sum = 0
  | [], _ => rfl
  | a :: l, zero => by
    rw [List.map_cons, List.sum_cons, zero a List.mem_cons_self,
      sum_zero f l fun b m => zero b (List.mem_cons_of_mem _ m), Int.add_zero]

/-! ## The two ways a call keeps the balance -/

/-- Nothing unbooked changes, and the market keeps at least its room. -/
theorem Balanced.frame {c c' : Chain} {pid dex k : Pubkey} (bal : Balanced c pid dex k)
    (money : room (marketAt c k) ≤ room (marketAt c' k))
    (there : ∀ p, PortfolioOf c pid dex p → due c p k ≠ 0 → PortfolioOf c' pid dex p ∧ due c' p k = due c p k)
    (back : ∀ p, PortfolioOf c' pid dex p → due c' p k ≠ 0 → PortfolioOf c pid dex p ∧ due c' p k = due c p k) :
    Balanced c' pid dex k := by
  obtain ⟨ps, nodup, all, complete, le⟩ := bal
  refine ⟨ps.filter (PortfolioOf c' pid dex ·), nodup.sublist List.filter_sublist,
    fun p m => of_decide_eq_true (List.mem_filter.mp m).2, fun p is some => ?_, ?_⟩
  · obtain ⟨was, same⟩ := back p is some
    exact List.mem_filter.mpr ⟨complete p was (same ▸ some), decide_eq_true is⟩
  refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans le money)
  unfold dues
  have filtered : ((ps.filter (PortfolioOf c' pid dex ·)).map fun p => due c' p k) =
      (ps.filter (PortfolioOf c' pid dex ·)).map fun p => due c p k := by
    refine List.map_congr_left fun p m => ?_
    have is : PortfolioOf c' pid dex p := of_decide_eq_true (List.mem_filter.mp m).2
    have was := all p (List.mem_filter.mp m).1
    by_cases now : due c' p k = 0
    · by_cases old : due c p k = 0
      · rw [now, old]
      · exact (there p was old).2
    · exact (back p is now).2
  rw [filtered]
  refine (sums_agree nodup (nodup.sublist List.filter_sublist) (fun p m some => ?_)
    (fun p m _ => (List.mem_filter.mp m).1)).symm
  exact List.mem_filter.mpr ⟨m, decide_eq_true (there p (all p m) some).1⟩

/-- Some portfolios book all they had: the market's room falls by no more than that. -/
theorem Balanced.booked {c c' : Chain} {pid dex k : Pubkey} (bal : Balanced c pid dex k) (bs : List Pubkey)
    (bs_nodup : bs.Nodup) (was : ∀ p ∈ bs, PortfolioOf c pid dex p) (is : ∀ p ∈ bs, PortfolioOf c' pid dex p)
    (gone : ∀ p ∈ bs, due c' p k = 0) (money : room (marketAt c k) - dues c bs k ≤ room (marketAt c' k))
    (others : ∀ p, p ∉ bs → (PortfolioOf c pid dex p ↔ PortfolioOf c' pid dex p) ∧
      (PortfolioOf c pid dex p → due c' p k = due c p k)) : Balanced c' pid dex k := by
  obtain ⟨ps, nodup, all, complete, le⟩ := bal
  have rest : ∀ p ∈ ps.filter (· ∉ bs), p ∉ bs ∧ p ∈ ps := fun p m =>
    ⟨of_decide_eq_true (List.mem_filter.mp m).2, (List.mem_filter.mp m).1⟩
  have qs_nodup : (bs ++ ps.filter (· ∉ bs)).Nodup :=
    List.nodup_append.mpr ⟨bs_nodup, nodup.sublist List.filter_sublist, fun a m b n e => (rest b n).1 (e ▸ m)⟩
  have same : dues c ps k = dues c (bs ++ ps.filter (· ∉ bs)) k := by
    refine sums_agree nodup qs_nodup (fun p m _ => ?_) (fun p m some => ?_)
    · by_cases one : p ∈ bs
      · exact List.mem_append_left _ one
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨m, decide_eq_true one⟩)
    · rcases List.mem_append.mp m with one | m
      · exact complete p (was p one) some
      · exact (rest p m).2
  have split_ : ∀ (x : Chain) (l r : List Pubkey), dues x (l ++ r) k = dues x l k + dues x r k := fun x l r => by
    unfold dues
    rw [List.map_append, List.sum_append]
  have zero : dues c' bs k = 0 := sum_zero _ _ gone
  have after : dues c' (ps.filter (· ∉ bs)) k = dues c (ps.filter (· ∉ bs)) k := by
    unfold dues
    exact congrArg List.sum
      (List.map_congr_left fun p m => (others p (rest p m).1).2 (all p (rest p m).2))
  refine ⟨bs ++ ps.filter (· ∉ bs), qs_nodup, fun p m => ?_, fun p isP some => ?_, ?_⟩
  · rcases List.mem_append.mp m with one | m
    · exact is p one
    · exact (others p (rest p m).1).1.mp (all p (rest p m).2)
  · by_cases one : p ∈ bs
    · exact List.mem_append_left _ one
    · obtain ⟨iff, eq⟩ := others p one
      have before := iff.mpr isP
      exact List.mem_append_right _ (List.mem_filter.mpr
        ⟨complete p before (eq before ▸ some), decide_eq_true one⟩)
  · rw [split_, zero, after]
    rw [split_] at same
    omega

/-- A market in which nobody has anything unbooked and whose money is not short. -/
theorem Balanced.fresh {c : Chain} {pid dex k : Pubkey} (none : ∀ p, PortfolioOf c pid dex p → due c p k = 0)
    (money : 0 ≤ room (marketAt c k)) : Balanced c pid dex k :=
  ⟨[], List.nodup_nil, fun _ m => absurd m List.not_mem_nil, fun p is some => absurd (none p is) some, money⟩

/-! ## The obligation, and the history -/

/-- One for each `IxOp`. -/
def LentOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → (∀ x, Sane c dep.progId x) → (∀ x, Sane c' dep.progId x) →
  ExactCounts c dep.progId dex →
  LossesFit c dep.progId dex k → byteArrayRead data 0 = op → EntryStep dep c (.ours metas sg data calls) c' →
  Owes c dep.progId dex k → Owes c' dep.progId dex k

/-- The end of a transaction removes accounts without SOL; `Sane` says no record is one. -/
theorem owes_committed {c c' : Chain} {pid dex k : Pubkey} (sane : Sane c' pid dex)
    (was : Owes (removeEmptied c c') pid dex k) : Owes c' pid dex k := by
  have each : ∀ a, (removeEmptied c c').acctOrEmpty a = c'.acctOrEmpty a ∨
      ((removeEmptied c c').acctOrEmpty a).data.size = 0 ∧ (c'.acctOrEmpty a).lamports = 0 := by
    intro a
    cases get : c'.accts a with
    | none => exact .inl (by simp only [Chain.acctOrEmpty, removeEmptied, get])
    | some x =>
      by_cases gone : x.lamports = 0 ∧ ¬ SameAcct (c'.acctOrEmpty a) (c.acctOrEmpty a)
      · have removed : (removeEmptied c c').accts a = none := by
          simp only [removeEmptied, get, gone, not_false_eq_true, and_self, ↓reduceIte]
        refine .inr ⟨by simp only [Chain.acctOrEmpty, removed]; rfl, ?_⟩
        have now : c'.acctOrEmpty a = x := by simp only [Chain.acctOrEmpty, get]
        rw [now]
        exact gone.1
      · have found : (removeEmptied c c').accts a = some x := by
          simp only [removeEmptied, get, gone, ↓reduceIte]
        exact .inl (by simp only [Chain.acctOrEmpty, found, get])
  have same : ∀ a, MarketOf c' pid dex a ∨ PortfolioOf c' pid dex a ∨ MarketOf (removeEmptied c c') pid dex a ∨
      PortfolioOf (removeEmptied c c') pid dex a → c'.acctOrEmpty a = (removeEmptied c c').acctOrEmpty a := by
    intro a is
    rcases each a with eq | ⟨empty, broke⟩
    · exact eq.symm
    have none : ∀ n : Nat, ((removeEmptied c c').acctOrEmpty a).data.size = n → n = 0 := fun n h => h.symm.trans empty
    rcases is with h | h | h | h
    · exact absurd broke (sane.2.2.2 a (.inr (.inl h)))
    · exact absurd broke (sane.2.2.2 a (.inr (.inr h)))
    · exact absurd (none _ h.2.1) (by decide)
    · exact absurd (none _ h.2.1) (by decide)
  intro is active
  have eq := same k (.inl is)
  have market : marketAt c' k = marketAt (removeEmptied c c') k := by
    unfold marketAt
    rw [eq]
  have before : MarketOf (removeEmptied c c') pid dex k := by
    unfold MarketOf at is ⊢
    rwa [eq, market] at is
  have records : ∀ a, PortfolioOf c' pid dex a ∨ PortfolioOf (removeEmptied c c') pid dex a →
      (PortfolioOf c' pid dex a ∧ PortfolioOf (removeEmptied c c') pid dex a) ∧
      due c' a k = due (removeEmptied c c') a k := by
    intro a either
    have eq := same a (either.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inr h))))
    have iff : PortfolioOf c' pid dex a ↔ PortfolioOf (removeEmptied c c') pid dex a := by
      unfold PortfolioOf portfolioAt
      rw [eq]
    refine ⟨either.elim (fun h => ⟨h, iff.mp h⟩) (fun h => ⟨iff.mpr h, h⟩), ?_⟩
    unfold due held sided positions
    rw [eq, market]
  refine (was before (market ▸ active)).frame (Int.le_of_eq (by rw [market])) (fun a is_ _ => ?_) fun a is_ _ => ?_
  · have both := records a (.inr is_)
    exact ⟨both.1.1, both.2⟩
  · have both := records a (.inl is_)
    exact ⟨both.1.2, both.2⟩

theorem of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex k, (∀ x, Sane d.c d.pid x) → ExactCounts d.c d.pid dex →
      LossesFit d.c d.pid dex k → Owes d.c d.pid dex k → Owes d.after d.pid dex k) :
    LentOpStep op := by
  intro dep dex k c c' metas sg data calls entry sane sane' exact_ fits byte step owes
  refine Pays.of_call routed (Q := fun b => (∀ x, Sane b dep.progId x) → Owes b dep.progId dex k) entry byte step
    (fun d ok pid same _ _ saneAfter => ?_) sane'
  have := each d ok dex k (fun x => by rw [pid, same]; exact sane x) (by rw [pid, same]; exact exact_)
    (by rw [pid, same]; exact fits) (by rw [pid, same]; exact owes)
  rw [d.after_eq ok, pid] at this
  exact owes_committed (saneAfter dex) this

/-- A step without a call of this program. -/
theorem owes_quiet {pid dex k : Pubkey} {c c' : Chain} (quiet : Quiet pid c c') (sane : Sane c pid dex)
    (owes : Owes c pid dex k) : Owes c' pid dex k := by
  intro is active
  have market : MarketOf c pid dex k ∧ marketAt c' k = marketAt c k := by
    have owner := (quiet.records dex k (.inl is)).symm.trans is.1
    have data := quiet.data k owner is.1
    have same : marketAt c' k = marketAt c k := by
      unfold marketAt
      rw [data]
    refine ⟨⟨owner, ?_, ?_, same ▸ is.2.2.2⟩, same⟩
    · rw [← data]
      exact is.2.1
    · rw [← data]
      exact is.2.2.1
  have records : ∀ p, PortfolioOf c pid dex p → PortfolioOf c' pid dex p ∧ due c' p k = due c p k := by
    intro p was
    obtain ⟨owner, data, -⟩ := quiet.stays p was.1 (sane.2.2.2 p (.inr (.inr was)))
    have header : portfolioAt c' p = portfolioAt c p := by
      unfold portfolioAt
      rw [data]
    refine ⟨⟨owner, by rw [data]; exact was.2.1, by rw [data]; exact was.2.2.1, header ▸ was.2.2.2⟩, ?_⟩
    unfold due held sided positions
    rw [data, market.2]
  refine (owes market.1 (market.2 ▸ active)).frame (Int.le_of_eq (by rw [market.2]))
    (fun p was _ => records p was) fun p now _ => ?_
  have old : PortfolioOf c pid dex p := by
    have owner := (quiet.records dex p (.inr (.inl now))).symm.trans now.1
    have data := quiet.data p owner now.1
    have header : portfolioAt c' p = portfolioAt c p := by
      unfold portfolioAt
      rw [data]
    exact ⟨owner, by rw [← data]; exact now.2.1, by rw [← data]; exact now.2.2.1, header ▸ now.2.2.2⟩
  exact ⟨old, (records p old).2⟩

/-- On a way where every loss fits, an active market's money covers what is owed and not yet booked. -/
theorem owes_reached (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, LentOpStep op) {dep : Deployment}
    {dex k : Pubkey} {c : Chain} (way : ReachedWithLossesInFull dep dex k c) :
    Reached Percolator.Core.program dep c ∧ Owes c dep.progId dex k := by
  obtain ⟨entry, ne, c₀, history, fresh, path⟩ := way
  have ours : dep.progId ≠ Pubkey.zero := ne
  have start : Reached Percolator.Core.program dep c₀ := ⟨entry, ne, c₀, [], fresh, .nil _⟩
  have forward : ∀ a es b, HistoryPath (fun a e b => LossesFit a dep.progId dex k ∧ EntryStep dep a e b) a es b →
      Reached Percolator.Core.program dep a → Owes a dep.progId dex k →
      Reached Percolator.Core.program dep b ∧ Owes b dep.progId dex k := by
    intro a es b path
    induction path with
    | nil => exact fun reached owes => ⟨reached, owes⟩
    | @entry a b _ e rest one _ ih =>
      intro reached owes
      obtain ⟨fits, one⟩ := one
      have after : Reached Percolator.Core.program dep b := by
        obtain ⟨e1, ne1, c1, h1, fresh1, before⟩ := reached
        exact ⟨e1, ne1, c1, _, fresh1, path_append before (.entry one (.nil _))⟩
      have sane := (Never.reached_sane Never.opsStep reached).2
      have sane' := (Never.reached_sane Never.opsStep after).2
      have exact_ := Exact.reached_exact_of Never.opsStep reached
      have now : Owes b dep.progId dex k := by
        cases e with
        | ours metas sg data calls =>
          obtain ⟨bounds, ran⟩ := one.ran
          rw [entry] at ran
          have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
          exact each _ listed dep dex k a b metas sg data calls entry sane sane' (exact_ dex) fits rfl one
            owes
        | other p => exact owes_quiet (quiet_other ours one) (sane dex) owes
      exact ih after now
    | reap _ ih =>
      intro reached owes
      have sane := (Never.reached_sane Never.opsStep reached).2
      have now := owes_quiet (quiet_reap ours) (sane dex) owes
      obtain ⟨e1, ne1, c1, h1, fresh1, before⟩ := reached
      exact ih ⟨e1, ne1, c1, _, fresh1, path_append before (.reap (.nil _))⟩ now
    | time slot accts _ ih =>
      intro reached owes
      have sane := (Never.reached_sane Never.opsStep reached).2
      have now := owes_quiet (quiet_time accts) (sane dex) owes
      obtain ⟨e1, ne1, c1, h1, fresh1, before⟩ := reached
      exact ih ⟨e1, ne1, c1, _, fresh1, path_append before (.time slot accts (.nil _))⟩ now
  exact forward _ _ _ path start fun is _ => absurd is.1 (fresh.unowned k)

/-- A portfolio whose positions in market `k` are all settled has nothing left to book there. -/
theorem due_settled {c : Chain} {p k : Pubkey}
    (settled : ∀ l ∈ sided c p, l.market = k → l.entryK = index (marketAt c k) l.side) : due c p k = 0 := by
  refine sum_zero _ _ fun l inside => ?_
  obtain ⟨side, at_⟩ := List.mem_filter.mp inside
  have now := settled l side (of_decide_eq_true at_)
  unfold open_
  rw [now, Int.sub_self, Int.mul_zero]

/-- When nothing is left to book, the pool holds what the market has lent and every gain that it owes. -/
theorem Balanced.covers {c : Chain} {pid dex k : Pubkey} (bal : Balanced c pid dex k)
    (none : ∀ p, PortfolioOf c pid dex p → due c p k = 0) :
    (marketAt c k).crossMarginLent.toNat + (marketAt c k).totalPosPnl.toNat ≤ (marketAt c k).realizedPool.toNat := by
  obtain ⟨ps, -, all, -, le⟩ := bal
  have zero : dues c ps k = 0 := sum_zero _ _ fun p m => none p (all p m)
  rw [zero] at le
  unfold room at le
  rw [show (POS_SCALE.toNat * K_SCALE.toNat : Nat) = 10000000000 by decide] at le
  omega

/-- **4b of the headline page.** -/
theorem lentCrossMarginBufferComesBack (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst, LentOpStep op) :
    LentCrossMarginBufferComesBack := by
  intro dep dex k c way is active settled
  obtain ⟨reached, owes⟩ := owes_reached each way
  have held := (owes is active).covers fun p isP => due_settled (settled p isP)
  have lending := (((Never.reached_sane Never.opsStep reached).2 dex).2.2.1 k is).1
  have nothing : (marketAt c k).realizedPool = 0 ∨ (marketAt c k).crossMarginLent = 0 :=
    lending.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases nothing with empty | done
  · rw [empty, UInt64.toNat_zero] at held
    exact UInt64.toNat_inj.mp (show (marketAt c k).crossMarginLent.toNat = 0 by omega)
  · exact done

end Percolator.Core.Proofs.Lent
