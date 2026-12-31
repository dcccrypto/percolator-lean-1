import Percolator.Core.Proofs.PortfolioClosed
import Percolator.Core.Proofs.PortfolioTable

/-! # A successful refresh or mode 0, markets and portfolio together -/
set_option autoImplicit false
namespace Percolator.Core.Proofs.PortfolioAfter
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Proofs.PortfolioAttempt
open Percolator.Core.Audit (positionIn)
open Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio
open Percolator.Core.Proofs.PortfolioBooked Percolator.Core.Proofs.PortfolioLegs Percolator.Core.Proofs.PortfolioTable
open Percolator.Core.Impl.PortfolioWalk (walk Seen Place Written seen)

variable {len : UInt64} {chk : Query (Fin 2) len.toNat Unit} {dec : State → Scalar State}
  {comp : State → Seen → Place → Scalar Written} {words : Written → LeanSVM.Writes}
  {cap : State → UInt64} {marks : State → Bool}
  {entry : Ptr → SolanaM Unit} {op : UInt8}

/-- The records in use, by their places, are the records of the passed accounts. -/
theorem places_perm {t : ByteArray} {keys : List Pubkey} (once : keys.Nodup)
    (perm : keys.Perm (((List.range 8).map (positionIn t)).filter (·.active ≠ 0) |>.map (·.market))) :
    (keys.map (recordOf t)).Perm ((List.range 8).filter fun j => (positionIn t j).active ≠ 0) := by
  have distinct := perm.nodup_iff.mp once
  have used : (((List.range 8).map (positionIn t)).filter (·.active ≠ 0)).map (·.market) =
      ((List.range MAX_LEGS.toNat).filter fun j => (positionIn t j).active != 0).map fun j => (positionIn t
        j).market := by
    rw [List.filter_map, List.map_map]
    refine congrArg _ (List.filter_congr fun j _ => ?_)
    simp [Function.comp_apply, bne, Bool.beq_eq_decide_eq]
  rw [used] at perm distinct
  refine perm_of_subset (List.nodup_range.filter _) (fun j member => ?_) ?_
  · obtain ⟨inside, active⟩ := List.mem_filter.mp member
    have active : ((positionIn t j).active != 0) = true := by simpa using active
    refine List.mem_map.mpr ⟨(positionIn t j).market, perm.mem_iff.mpr (List.mem_map.mpr ⟨j,
      List.mem_filter.mpr ⟨inside, active⟩, rfl⟩), recordOf_eq distinct (List.mem_range.mp inside) active rfl⟩
  · rw [List.length_map, perm.length_eq, List.length_map]
    refine congrArg List.length (List.filter_congr fun j _ => ?_)
    simp [bne, Bool.beq_eq_decide_eq]

/-- **Everything that a successful call did.** `ps` is one position for each passed market. The first pass gives `s1`.
    `u` are the positions after their debts were paid, `r` after `last`; `after` are the records then, a free one
    if nothing is left. -/
structure Did (comp : State → Seen → Place → Scalar Written) (dec : State → Scalar State)
    (words : Written → LeanSVM.Writes) (cap : State → UInt64) (marks : State → Bool) (last : PortfolioWritten.Last)
    (tally : PortfolioBooked.Tally) (d : Attempt entry op 2) (s1 : State) (state : Nat → State) (settled u r : List
        Position) (after : List Rec.Leg) : Prop where
  first : (settleAll ⟨(portfolioAt d.c (d.key 1)).capital, 0⟩ (mine d)).eval = .ok (⟨s1.a, s1.b⟩, settled)
  decided : (dec s1).eval = .ok (state 0)
  slots : ∀ p < (d.passed Rec.Market.readBytes).length, (state p).d = d.c.slot
  before : ∃ free, (Portfolio.walk Scalar.pure (state 0).a (cap (state 0)) (mine d)).eval =
    .ok (free, (portfolioAt d.after (d.key 1)).capital, u)
  lengths : u.length = (d.passed Rec.Market.readBytes).length ∧ r.length = (d.passed Rec.Market.readBytes).length ∧
    after.length = (d.passed Rec.Market.readBytes).length
  each : ∀ (p : Nat) (lt : p < (d.passed Rec.Market.readBytes).length) (lu : p < u.length) (lr : p < r.length)
    (la : p < after.length), ∃ v, let a := (d.passed Rec.Market.readBytes)[p]
      Booked comp last tally (tableOf d) a.key a.old (state p) u[p] r[p] v ∧
      state (p + 1) = ⟨v.free, v.debt, v.spare, v.slot⟩ ∧
      a.new = { a.old with data := afterWrites a.old (words v).words } ∧
      after[p] = written (positionIn (tableOf d) (recordOf (tableOf d) a.key)) v
  positions : (positions d.after (d.key 1)).Perm (after.filter (·.active ≠ 0))
  size : (d.after.acctOrEmpty (d.key 1)).data.size = 904
  marker : byteArrayReadU32 (d.after.acctOrEmpty (d.key 1)).data 0 = byteArrayReadU32 (tableOf d) 0
  free : ∀ j < 8, (positionIn (tableOf d) j).active = 0 →
    positionIn (d.after.acctOrEmpty (d.key 1)).data j = positionIn (tableOf d) j
  records : ∀ j < 8, (positionIn (tableOf d) j).active ≠ 0 → ∃ (p : Nat) (lt :
    p < (d.passed Rec.Market.readBytes).length)
    (la : p < after.length), recordOf (tableOf d) (d.passed Rec.Market.readBytes)[p].key = j ∧
      after[p] = positionIn (d.after.acctOrEmpty (d.key 1)).data j
  header : let t' := (d.after.acctOrEmpty (d.key 1)).data
    ∃ free locked mm im : UInt64, portfolioAt d.after (d.key 1) = { portfolioAt d.c (d.key 1) with
      bankrupt := if marks (state (d.passed Rec.Market.readBytes).length) then 1 else (portfolioAt d.c (d.key
          1)).bankrupt
      capital := free, totalLockedMm := locked, totalMm := mm, totalIm := im } ∧
    locked.toNat = summed t' (·.lockedMm) ∧ mm.toNat = summed t' (·.cachedMm) ∧ im.toNat = summed t' (·.cachedIm)
  still : portfolioAt d.after (d.key 1) = portfolioAt d.c (d.key 1) →
    (∀ j < 8, positionIn (d.after.acctOrEmpty (d.key 1)).data j = positionIn (tableOf d) j) →
    (d.after.acctOrEmpty (d.key 1)).data = tableOf d

theorem did {last : PortfolioWritten.Last} {tally : PortfolioBooked.Tally} (one : Turn comp cap last tally)
    (slot : ∀ {s s'}, (dec s).eval = .ok s' → s'.d = s.d)
    (wf : (walk len chk dec comp words cap (markIf marks)).WellFormed) (d : Attempt entry op 2)
    (ran : RanCalling ((walk len chk dec comp words cap (markIf marks)).entry getClockSlot) d.c d.metas d.sg d.ix d.pid
      d.committed
      d.calls) (ok : d.ok) (sane : Sane d.c d.pid (d.key 0)) :
    ∃ s1 state settled u r after, Did comp dec words cap marks last tally d s1 state settled u r after := by
  have perm := markets_perm wf d ran sane
  obtain ⟨once, -, -⟩ := (walk len chk dec comp words cap (markIf marks)).attempt_each wf d ran Rec.Market.readBytes
  obtain ⟨s1, state, settled, free, spare, u, r, first, looked, decided, before, isSpare, slots, lu, lr, each⟩ :=
    booked one slot wf d ran ok
  obtain ⟨s1', state', js, looked', decided', now⟩ := table_after wf d ran ok
  obtain rfl := Except.ok.inj (looked.symm.trans looked')
  have zero := Except.ok.inj (decided.symm.trans decided')
  have places := places_perm once perm
  have distinct : (((List.range MAX_LEGS.toNat).filter fun j => (positionIn (tableOf d) j).active != 0).map
      fun j => (positionIn (tableOf d) j).market).Nodup := by
    have named := (walk len chk dec comp words cap (markIf marks)).attempt_named wf d ran Rec.Market.readBytes
    exact used_markets (len := len) (chk := chk) (dec := dec) (comp := comp) (words := words) (tableOf d) ▸
      named.nodup_iff.mpr once
  have isAt (p : Nat) (lt : p < (d.passed Rec.Market.readBytes).length) :
      js p = recordOf (tableOf d) (d.passed Rec.Market.readBytes)[p].key := by
    obtain ⟨inside, used, market, -⟩ := now.each p lt
    exact (recordOf_eq distinct inside (by simpa using used) market).symm
  -- both descriptions speak about the same states and the same numbers
  have same : ∀ p ≤ (d.passed Rec.Market.readBytes).length, state p = state' p := by
    intro p
    induction p with
    | zero => exact fun _ => zero
    | succ p ih =>
      intro lt
      obtain ⟨v, b, next, -⟩ := each p lt (by omega) (by omega)
      obtain ⟨-, -, -, v', computed, next', -⟩ := now.each p lt
      have c := b.computed
      unfold seenAt at c
      rw [ih (by omega), ← isAt p lt] at c
      rw [next, next', Except.ok.inj (c.symm.trans computed)]
  let t' := (d.after.acctOrEmpty (d.key 1)).data
  let after := (d.passed Rec.Market.readBytes).map fun a => positionIn t' (recordOf (tableOf d) a.key)
  obtain ⟨locked, mm, im, header, sums⟩ := now.header
  have ended : state' (d.passed Rec.Market.readBytes).length = state (d.passed Rec.Market.readBytes).length :=
    (same _ (Nat.le_refl _)).symm
  rw [ended] at header
  have capital : (portfolioAt d.after (d.key 1)).capital = spare := by
    rw [isSpare]
    exact congrArg Rec.Portfolio.capital header
  have others : ∀ j < 8, (positionIn (tableOf d) j).active = 0 → positionIn t' j = positionIn (tableOf d) j := by
    intro j lt none
    refine now.others j lt fun p lp eq => ?_
    exact (now.each p lp).2.1 (eq ▸ none)
  have places' : (after).Perm (((List.range 8).filter fun j => (positionIn (tableOf d) j).active ≠ 0).map (positionIn
    t')) := by
    have := places.map (positionIn t')
    rwa [List.map_map, List.map_map] at this
  refine ⟨s1, state, settled, u, r, after, first, decided, slots, ⟨_, capital ▸ before⟩,
    ⟨lu, lr, List.length_map ..⟩, fun p lt lu lr la => ?_, ?_, now.size, now.marker, others, fun j lt used => ?_,
    ⟨_, locked, mm, im, header, sums⟩, now.still⟩
  · obtain ⟨v, b, next, new⟩ := each p lt lu lr
    obtain ⟨-, -, -, v', computed, -, leg⟩ := now.each p lt
    have c := b.computed
    unfold seenAt at c
    rw [same p (by omega), ← isAt p lt] at c
    obtain rfl := Except.ok.inj (c.symm.trans computed)
    refine ⟨v, b, next, new, ?_⟩
    simp only [after, List.getElem_map]
    rw [← isAt p lt]
    exact leg
  · refine List.Perm.trans ?_ (places'.symm.filter _)
    refine List.Perm.of_eq ?_
    unfold Positions.positions
    rw [List.filter_map, List.filter_map, List.filter_filter]
    refine congrArg _ (List.filter_congr fun j m => ?_)
    have lt := List.mem_range.mp m
    by_cases none : (positionIn (tableOf d) j).active = 0
    · have := others j lt none
      simp only [Function.comp_apply, t'] at this ⊢
      rw [this]
      simp [none]
    · simp [none, t']
  · have listed := places.mem_iff.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr lt, by simpa using used⟩)
    obtain ⟨k, isKey, is⟩ := List.mem_map.mp listed
    obtain ⟨a, member, rfl⟩ := List.mem_map.mp isKey
    obtain ⟨p, lp, at_⟩ := List.mem_iff_getElem.mp member
    have la : p < after.length := (List.length_map (as := d.passed Rec.Market.readBytes) _).symm ▸ lp
    have there : after[p] = positionIn t' (recordOf (tableOf d) (d.passed Rec.Market.readBytes)[p].key) :=
      List.getElem_map ..
    rw [at_] at there
    exact ⟨p, lp, la, at_ ▸ is, there.trans (congrArg (positionIn t') is)⟩

end Percolator.Core.Proofs.PortfolioAfter
