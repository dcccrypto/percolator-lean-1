import Percolator.Core.Audit.Exit
import Percolator.Core.Proofs.Program
import Percolator.Core.Proofs.ExactSteps
import Percolator.Core.Proofs.Booked
import Percolator.Core.Proofs.ResolveStep
import Percolator.Core.Proofs.ClearPositionPromises
import Percolator.Core.Proofs.History

/-! # Nobody's money gets stuck: winding down, resolving and claiming -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Exit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact Percolator.Core.Audit.Exit ConstructiveChainAuto
open Percolator.Core.Audit.PortfolioText (resultOf)
open Percolator.Core.Audit.Resolve (Covered Room settled handOn looseBankruptcyBuffer looseToCrossMarginBuffer
    ResolveCall ClaimCall)
open Percolator.Core.Audit.Cranks (WindDown)

/-- A call of one entry that succeeds is a call of the program. -/
theorem of_call {entry : Ptr → SolanaM Unit} {op : UInt8} {n m : Nat} {c' : Chain}
    (routed : Attempt.Routes Percolator.Core.program op entry) (d : Attempt entry op n) (nobody : d.sg = [])
    (ok : d.ok) (rest : Unsigned d.pid d.after m c') : Unsigned d.pid d.c (m + 1) c' := by
  let p : Attempt Percolator.Core.program op 0 :=
    { c := d.c, pid := d.pid, sg := d.sg, ix := d.ix, metas := d.metas, cpi := d.cpi, linked := d.linked,
      returns := d.returns, enough := Nat.zero_le _, fits := d.fits, opcode := d.opcode, policy := d.policy,
      unlinked := d.unlinked }
  have same : Percolator.Core.program ACC_MEM_LO p.start = entry ACC_MEM_LO d.start :=
    routed d.c d.metas d.sg d.ix d.pid d.start d.fits rfl d.opcode.1 d.opcode.2
  have pOk : p.ok := by
    obtain ⟨post, run, accepted⟩ := ok
    exact ⟨post, same.trans run, accepted⟩
  have committed : p.committed = d.committed := by
    unfold Attempt.committed Attempt.result
    rw [same]
  have after : p.after = d.after := by
    unfold Attempt.after Attempt.result
    rw [same, committed]
  refine Unsigned.step p (pid := d.pid) rfl nobody pOk ?_
  rw [after]
  exact rest

/-- The account of one instruction. -/
def writable (k : Pubkey) : TxAccMeta := ⟨k, true⟩

/-- What the calls of the way out need of the chain, and keep. -/
structure Ready (c : Chain) (pid dex vault : Pubkey) : Prop where
  sane : Sane c pid dex
  exact : ExactCounts c pid dex
  backed : VaultCovers c pid dex vault
  token : (c.acctOrEmpty vault).data.size = 165
  few : tokens c vault < most
  sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH

theorem setup {c : Chain} {pid : Pubkey} {metas : List TxAccMeta} {ix : ByteArray}
    (sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) (count : metas.length ≤ 2)
    (small : ix.size ≤ 2) (keys : (metas.map TxAccMeta.key).Nodup) : AgaveTxBounds c metas [] ix :=
  LocalTxSetup.bounds (progId := pid)
    ⟨fun _ _ => sizes _, Nat.le_trans count (by decide), Nat.le_trans small (by decide), keys⟩

/-- A call that changes only the data of records, not their length, and books the money, keeps the chain ready. -/
theorem Ready.step {c c' : Chain} {pid dex vault : Pubkey} (r : Ready c pid dex vault) {mine : List Pubkey}
    (once : mine.Nodup) (records : ∀ k ∈ mine, MarketOf c pid dex k ∨ PortfolioOf c pid dex k)
    (only : ∀ k ∉ mine, c'.acctOrEmpty k = c.acctOrEmpty k)
    (length : ∀ k ∈ mine, (c'.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size)
    (sane : Sane c' pid dex) (counts : ExactCounts c' pid dex) (booked : MoneyBooked pid dex vault mine c c') :
    Ready c' pid dex vault := by
  have notVault : vault ∉ mine := fun m => by
    have size := r.token
    rcases records vault m with h | h
    · exact absurd (size.symm.trans h.2.1) (by decide)
    · exact absurd (size.symm.trans h.2.1) (by decide)
  have same := only vault notVault
  refine ⟨sane, counts, Booked.balanced_keeps once booked r.backed, same ▸ r.token, ?_, fun k => ?_⟩
  · have eq : tokens c' vault = tokens c vault := by
      unfold tokens
      rw [same]
    exact eq ▸ r.few
  by_cases m : k ∈ mine
  · rw [length k m]
    exact r.sizes k
  · rw [only k m]
    exact r.sizes k

/-- The money of one market is within the vault. -/
theorem market_money {c : Chain} {pid dex vault k : Pubkey} (r : Ready c pid dex vault) (is : MarketOf c pid dex k) :
    let m := marketAt c k
    m.realizedPool.toNat + m.crossMarginBuffer.toNat + m.rewardAccrued.toNat + m.bankruptcyBuffer.toNat < most := by
  intro m
  have all := r.backed [k] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
  have one : owedByAll c pid dex [k] = m.realizedPool.toNat + m.crossMarginBuffer.toNat + m.rewardAccrued.toNat +
      m.bankruptcyBuffer.toNat := by
    have eq : owedBy c pid dex k = m.realizedPool.toNat + m.crossMarginBuffer.toNat + m.rewardAccrued.toNat +
        m.bankruptcyBuffer.toNat := ite_eq_left is
    simp [owedByAll, eq]
  have few := r.few
  omega

theorem room {m : Rec.Market}
    (money : m.realizedPool.toNat + m.crossMarginBuffer.toNat + m.rewardAccrued.toNat + m.bankruptcyBuffer.toNat < most)
        : Room m := by
  have loose : (looseBankruptcyBuffer m).toNat ≤ m.bankruptcyBuffer.toNat := by
    unfold looseBankruptcyBuffer
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have to : (looseToCrossMarginBuffer m).toNat ≤ (looseBankruptcyBuffer m).toNat := by
    unfold looseToCrossMarginBuffer
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have le : (looseToCrossMarginBuffer m) ≤ looseBankruptcyBuffer m := UInt64.le_iff_toNat_le.mpr to
  have sub := UInt64.toNat_sub_of_le _ _ le
  unfold most at money
  unfold Room Fits
  split <;> omega

/-- What the way out needs of a chain, it has in every later slot too. -/
theorem Ready.later {c : Chain} {pid dex vault : Pubkey} (r : Ready c pid dex vault) {slot : UInt64}
    (le : c.slot ≤ slot) : Ready { c with slot := slot } pid dex vault :=
  ⟨Proofs.Never.sane_quiet (Proofs.Never.quiet_time (c := c) (c' := { c with slot := slot }) rfl) r.sane
    (UInt64.le_iff_toNat_le.mp le), r.exact, r.backed, r.token, r.few, r.sizes⟩

/-! ### What the calls leave -/

theorem slot_after {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok) :
    d.after.slot = d.c.slot := by
  rw [d.after_eq ok]
  unfold Attempt.committed
  obtain ⟨post, run, accepted⟩ := ok
  rw [d.result_of_run run accepted]
  rfl

/-- What no call of the way out touches: every account that is no market and no portfolio of the DEX, which of them
are markets and portfolios, who owns a portfolio, and in which markets it has positions. -/
structure Kept (c c' : Chain) (pid dex : Pubkey) : Prop where
  slot : c'.slot = c.slot
  market : ∀ k, MarketOf c' pid dex k ↔ MarketOf c pid dex k
  portfolio : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k
  others : ∀ k, ¬ MarketOf c pid dex k → ¬ PortfolioOf c pid dex k → c'.acctOrEmpty k = c.acctOrEmpty k
  owner : ∀ p, PortfolioOf c pid dex p → (portfolioAt c' p).owner = (portfolioAt c p).owner
  legs : ∀ p, PortfolioOf c pid dex p → ∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.market = l'.market

theorem Kept.refl (c : Chain) (pid dex : Pubkey) : Kept c c pid dex :=
  ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ l m => ⟨l, m, rfl⟩⟩

theorem Kept.trans {a b c : Chain} {pid dex : Pubkey} (x : Kept a b pid dex) (y : Kept b c pid dex) :
    Kept a c pid dex := by
  refine ⟨y.slot.trans x.slot, fun k => (y.market k).trans (x.market k),
    fun k => (y.portfolio k).trans (x.portfolio k), fun k m p => ?_, fun p is => ?_, fun p is l has => ?_⟩
  · exact (y.others k (fun h => m ((x.market k).mp h)) fun h => p ((x.portfolio k).mp h)).trans (x.others k m p)
  · exact (y.owner p ((x.portfolio p).mpr is)).trans (x.owner p is)
  · obtain ⟨l1, has1, same1⟩ := y.legs p ((x.portfolio p).mpr is) l has
    obtain ⟨l0, has0, same0⟩ := x.legs p is l1 has1
    exact ⟨l0, has0, same0.trans same1⟩

/-- A call that changes only `mine`, records of this DEX that stay what they were. -/
theorem Kept.of_mine {c c' : Chain} {pid dex : Pubkey} {mine : List Pubkey} (slot : c'.slot = c.slot)
    (only : ∀ k ∉ mine, c'.acctOrEmpty k = c.acctOrEmpty k)
    (records : ∀ k ∈ mine, MarketOf c pid dex k ∧ MarketOf c' pid dex k ∨
      PortfolioOf c pid dex k ∧ PortfolioOf c' pid dex k ∧ (portfolioAt c' k).owner = (portfolioAt c k).owner ∧
        ∀ l' ∈ positions c' k, ∃ l ∈ positions c k, l.market = l'.market) : Kept c c' pid dex := by
  have apart : ∀ {d e : Chain} {k}, MarketOf d pid dex k → PortfolioOf e pid dex k →
      (d.acctOrEmpty k).data.size = (e.acctOrEmpty k).data.size → False := fun m p same => by
    exact absurd (m.2.1.symm.trans (same.trans p.2.1)) (by decide)
  refine ⟨slot, fun k => ?_, fun k => ?_, fun k m p => only k fun inside => ?_, fun k is => ?_, fun k is => ?_⟩
  · by_cases inside : k ∈ mine
    · rcases records k inside with ⟨was, now⟩ | ⟨was, now, -⟩
      · exact iff_of_true now was
      · exact iff_of_false (fun m => apart m now rfl) fun m => apart m was rfl
    · unfold MarketOf marketAt
      rw [only k inside]
  · by_cases inside : k ∈ mine
    · rcases records k inside with ⟨was, now⟩ | ⟨was, now, -⟩
      · exact iff_of_false (fun p => apart now p rfl) fun p => apart was p rfl
      · exact iff_of_true now was
    · unfold PortfolioOf portfolioAt
      rw [only k inside]
  · rcases records k inside with ⟨was, -⟩ | ⟨was, -⟩
    · exact m was
    · exact p was
  · by_cases inside : k ∈ mine
    · rcases records k inside with ⟨was, -⟩ | ⟨-, -, owner, -⟩
      · exact (apart was is rfl).elim
      · exact owner
    · unfold portfolioAt
      rw [only k inside]
  · by_cases inside : k ∈ mine
    · rcases records k inside with ⟨was, -⟩ | ⟨-, -, -, legs⟩
      · exact (apart was is rfl).elim
      · exact legs
    · unfold positions
      rw [only k inside]
      exact fun l m => ⟨l, m, rfl⟩

/-! ### The money of one holder -/

/-- A portfolio has at most one position in a market. -/
theorem one_here {c : Chain} {pid dex mkt p : Pubkey} (sane : Sane c pid dex) (_is : MarketOf c pid dex mkt)
    (isP : PortfolioOf c pid dex p) {l : Rec.Leg} (inside : l ∈ positions c p) (here : l.market = mkt) :
    (positions c p).filter (·.market = mkt) = [l] := by
  have shape := sane.2.1 p isP
  have number : ∀ x ∈ (positions c p).filter (·.market = mkt), x.marketId = (marketAt c mkt).marketId := fun x m => by
    obtain ⟨has, its⟩ := List.mem_filter.mp m
    have its : x.market = mkt := by simpa using its
    rw [(shape.2.2.2 x has).2.1, its]
  have once : (((positions c p).filter (·.market = mkt)).map (·.marketId)).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) shape.2.2.1
  have mine : l ∈ (positions c p).filter (·.market = mkt) := List.mem_filter.mpr ⟨inside, by simpa using here⟩
  revert number once mine
  generalize (positions c p).filter (·.market = mkt) = found
  intro number once mine
  match found, number, once, mine with
  | [], _, _, mine => exact absurd mine List.not_mem_nil
  | [a], _, _, mine => rw [List.mem_singleton.mp mine]
  | a :: b :: _, number, once, _ =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at once
    exact absurd ((number a (by simp)).trans (number b (by simp)).symm) once.1.1

/-- What a portfolio has as an unpaid gain in a market is part of what the market owes. -/
theorem gainKept_le {c : Chain} {pid dex mkt p : Pubkey} (sane : Sane c pid dex) (is : MarketOf c pid dex mkt)
    (isP : PortfolioOf c pid dex p) : gainKept c mkt p ≤ (marketAt c mkt).totalPosPnl.toNat := by
  have sum := (sane.1 [p] (by simp) (fun q m => List.mem_singleton.mp m ▸ isP) mkt is).2.2.1
  simpa [heldIn, gainKept] using sum

/-- A loss does not depend on what the market owes. -/
theorem loss_of_price (m m' : Rec.Market) (owed owed' : Nat) (l : Rec.Leg) (same : index m' l.side = index m l.side) :
    (-(l.posPnl.toNat + resultOf m' owed' l)).toNat = (-(l.posPnl.toNat + resultOf m owed l)).toNat := by
  unfold resultOf
  rw [same]
  split
  · rfl
  dsimp only
  generalize (l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat) /
    (POS_SCALE.toNat * K_SCALE.toNat) = x
  omega

theorem lossNow_same {c c' : Chain} {p : Pubkey} (same : positions c' p = positions c p)
    (price : ∀ l ∈ positions c p, index (marketAt c' l.market) l.side = index (marketAt c l.market) l.side) :
    lossNow c' p = lossNow c p := by
  unfold lossNow
  rw [same]
  refine congrArg List.sum (List.map_congr_left fun l m => ?_)
  unfold Headline.booked Headline.result
  exact loss_of_price _ _ _ _ l (price l m)

/-- A result that is not cut is the raw result, down to the largest loss. -/
theorem uncut (m : Rec.Market) (owed : Nat) (l : Rec.Leg) (room : owed + (rawResult m l).toNat ≤ most)
    (mine : l.posPnl.toNat ≤ owed) :
    resultOf m owed l = max (-(most : Int)) (rawResult m l) ∨
      (l.side = SIDE_FLAT ∧ resultOf m owed l = 0) := by
  unfold resultOf rawResult at *
  split
  · next flat => exact .inr ⟨flat, rfl⟩
  next open_ =>
    rw [ite_eq_right open_] at room
    refine .inl ?_
    dsimp only
    revert room
    generalize (l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat) /
      (POS_SCALE.toNat * K_SCALE.toNat) = x
    intro room
    omega

theorem result_le_raw (m : Rec.Market) (owed : Nat) (l : Rec.Leg) :
    (resultOf m owed l).toNat ≤ (rawResult m l).toNat := by
  unfold resultOf rawResult
  split
  · exact Nat.le_refl _
  dsimp only
  generalize (l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat) /
    (POS_SCALE.toNat * K_SCALE.toNat) = x
  omega

/-! ### Op 14: wind down -/

theorem windDown {c : Chain} {pid dex vault mkt : Pubkey} (r : Ready c pid dex vault) (is : MarketOf c pid dex mkt)
    (active : (marketAt c mkt).status = STATUS_ACTIVE)
    (stale : (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat) :
    ∃ d : WindDown, d.c = c ∧ d.pid = pid ∧ d.sg = [] ∧ d.ok ∧ Ready d.after pid dex vault ∧
      d.after.slot = c.slot ∧ MarketOf d.after pid dex mkt ∧
      marketAt d.after mkt = { marketAt c mkt with status := STATUS_WINDDOWN, windDownSlot := c.slot } ∧
      ∀ k, k ≠ mkt → d.after.acctOrEmpty k = c.acctOrEmpty k := by
  have fits : AgaveTxBounds c [writable mkt] [] (ByteArray.mk #[IxOp.startWindDown]) :=
    setup (pid := pid) r.sizes (by simp) (by decide) (by simp)
  let d : WindDown := {
    c := c, pid := pid, sg := [], ix := ByteArray.mk #[IxOp.startWindDown], metas := [writable mkt],
    cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none, enough := Nat.le_refl _, fits := fits,
    opcode := by decide, policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }
  have lives := r.sane.2.2.2 mkt (.inr (.inl is))
  have record : Audit.MarketAt d.mkt.old d.pid := ⟨lives, is.1, is.2.1, is.2.2.1⟩
  have up : d.mkt.writable := by
    change metaIsWritable [writable mkt] mkt = true
    simp [metaIsWritable, writable]
  have ok : d.ok := (Cranks.windDown_works d).mpr ⟨rfl, rfl, up, record, active, stale⟩
  obtain ⟨now, data, after, only⟩ := Cranks.windDown_effect d ok
  have out : ∀ k, k ≠ mkt → d.after.acctOrEmpty k = c.acctOrEmpty k := fun k ne =>
    d.after_of_onlyChanges ok only fun h => ne (List.mem_singleton.mp h)
  have moved : marketAt d.after mkt = { marketAt c mkt with status := STATUS_WINDDOWN, windDownSlot := c.slot } := now
  have size : (d.after.acctOrEmpty mkt).data.size = (c.acctOrEmpty mkt).data.size := data.2.2
  have ready : Ready d.after pid dex vault := by
    refine r.step (mine := [mkt]) (by simp) (fun k m => .inl (List.mem_singleton.mp m ▸ is))
      (fun k out' => out k (by simpa using out')) (fun k m => List.mem_singleton.mp m ▸ size)
      (Cranks.windDown_sane d ok dex r.sane) (Exact.windDown_keeps d ok dex r.sane r.exact)
      (Cranks.windDown_money d ok dex vault)
  refine ⟨d, rfl, rfl, rfl, ok, ready, ?_, ?_, moved, out⟩
  · rw [d.after_eq ok]
    unfold Attempt.committed
    obtain ⟨post, run, accepted⟩ := ok
    rw [d.result_of_run run accepted]
    rfl
  · have owner : (d.after.acctOrEmpty mkt).owner = pid := after.2.1
    refine ⟨owner, after.2.2.1, after.2.2.2, ?_⟩
    rw [moved]
    exact is.2.2.2

private theorem sum_zero_list : ∀ {l : List Nat}, (∀ n ∈ l, n = 0) → l.sum = 0
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.sum_cons, h x (List.mem_cons_self ..), sum_zero_list fun n m => h n (List.mem_cons_of_mem _ m)]

private theorem sum_zero {c : Chain} {ps : List Pubkey} {k : Pubkey} {f : Rec.Leg → Nat}
    (none : ∀ p ∈ ps, ∀ x ∈ ((positions c p).filter (·.market = k)).map f, x = 0) : heldIn c ps k f = 0 := by
  unfold heldIn
  refine sum_zero_list fun n m => ?_
  obtain ⟨p, mem, rfl⟩ := List.mem_map.mp m
  exact sum_zero_list (none p mem)

/-! ### Op 16: resolve -/

theorem resolve {c : Chain} {pid dex vault mkt : Pubkey} (r : Ready c pid dex vault) (is : MarketOf c pid dex mkt)
    (winding : (marketAt c mkt).status = STATUS_WINDDOWN) (later : (marketAt c mkt).windDownSlot < c.slot)
    (holders : List Pubkey) (_covered : ∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = mkt) →
      p ∈ holders)
    (flat : ∀ p, PortfolioOf c pid dex p → ∀ l ∈ positions c p, l.market = mkt → l.side = SIDE_FLAT) :
    ∃ d : ResolveCall, d.c = c ∧ d.pid = pid ∧ d.sg = [] ∧ d.ok ∧ Ready d.after pid dex vault ∧
      MarketOf d.after pid dex mkt ∧ (marketAt d.after mkt).status = STATUS_RESOLVED ∧
      (marketAt d.after mkt).resolvedNum ≤ (marketAt d.after mkt).resolvedDen ∧
      ((marketAt d.after mkt).resolvedNum = min (marketAt c mkt).realizedPool (marketAt c mkt).totalPosPnl ∧
        (marketAt d.after mkt).resolvedDen = (marketAt c mkt).totalPosPnl) ∧
      ∀ k, k ≠ mkt → d.after.acctOrEmpty k = c.acctOrEmpty k := by
  have fits : AgaveTxBounds c [writable mkt] [] (ByteArray.mk #[IxOp.resolveMarket]) :=
    setup (pid := pid) r.sizes (by simp) (by decide) (by simp)
  let d : ResolveCall := {
    c := c, pid := pid, sg := [], ix := ByteArray.mk #[IxOp.resolveMarket], metas := [writable mkt],
    cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none, enough := Nat.le_refl _, fits := fits,
    opcode := by decide, policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }
  -- nothing is left to count
  obtain ⟨ps, once, are, all, counted⟩ := r.exact.1
  have zero : ∀ f : Rec.Leg → Nat, (∀ l : Rec.Leg, l.side = SIDE_FLAT → l.rawBasis = 0 → f l = 0) →
      heldIn c ps mkt f = 0 := by
    intro f none
    refine sum_zero fun p mem x mx => ?_
    obtain ⟨l, has, rfl⟩ := List.mem_map.mp mx
    obtain ⟨has, here⟩ := List.mem_filter.mp has
    have here : l.market = mkt := by simpa using here
    have side := flat p (are p mem) l has here
    exact none l side ((((r.sane.2.1 p (are p mem)).2.2.2 l has).2.2.2.2.1).mp side)
  have old := counted mkt is
  unfold Counted at old
  obtain ⟨long, short, count⟩ := old
  have longZ : (marketAt c mkt).rawBasisLong = 0 := by
    refine UInt64.toNat_inj.mp (long.symm.trans (zero _ fun l _ raw => ?_))
    simp [units, raw]
  have shortZ : (marketAt c mkt).rawBasisShort = 0 := by
    refine UInt64.toNat_inj.mp (short.symm.trans (zero _ fun l _ raw => ?_))
    simp [units, raw]
  have countZ : (marketAt c mkt).activeLegs = 0 := by
    refine UInt64.toNat_inj.mp (count.symm.trans (zero _ fun l side _ => ?_))
    simp [side]
  have limits := (r.sane.2.2.1 mkt is).1
  have oiL : (marketAt c mkt).oiLong = 0 := by
    have le := UInt64.le_iff_toNat_le.mp limits.2.2.2.1
    rw [longZ] at le
    exact UInt64.toNat_inj.mp (Nat.le_zero.mp le)
  have oiS : (marketAt c mkt).oiShort = 0 := by
    have le := UInt64.le_iff_toNat_le.mp limits.2.2.2.2.1
    rw [shortZ] at le
    exact UInt64.toNat_inj.mp (Nat.le_zero.mp le)
  have lives := r.sane.2.2.2 mkt (.inr (.inl is))
  have record : Audit.MarketAt d.mkt.old d.pid := ⟨lives, is.1, is.2.1, is.2.2.1⟩
  have up : d.mkt.writable := by
    change metaIsWritable [writable mkt] mkt = true
    simp [metaIsWritable, writable]
  have money := market_money r is
  have ok : d.ok := Audit.Resolve.resolve_works d
    ⟨rfl, rfl, up, record, winding, oiL, oiS, longZ, shortZ, countZ, later, fun _ => room money⟩
  obtain ⟨now, data, after, only⟩ := Audit.Resolve.resolve_effect d ok
  have out : ∀ k, k ≠ mkt → d.after.acctOrEmpty k = c.acctOrEmpty k := fun k ne =>
    d.after_of_onlyChanges ok only fun h => ne (List.mem_singleton.mp h)
  have size : (d.after.acctOrEmpty mkt).data.size = (c.acctOrEmpty mkt).data.size := data.2.2
  have ready : Ready d.after pid dex vault := by
    refine r.step (mine := [mkt]) (by simp) (fun k m => .inl (List.mem_singleton.mp m ▸ is))
      (fun k out' => out k (by simpa using out')) (fun k m => List.mem_singleton.mp m ▸ size)
      (Proofs.EndSane.resolve_sane d ok dex r.sane) (Exact.resolve_keeps d ok dex r.sane r.exact)
      (Audit.Resolve.resolve_money d ok dex vault)
  have moved : marketAt d.after mkt = settled d.resolved := now
  have kept : (settled d.resolved).status = STATUS_RESOLVED ∧ (settled d.resolved).dex = (marketAt c mkt).dex := by
    unfold settled handOn ResolveCall.resolved
    split <;> (try split) <;> exact ⟨rfl, rfl⟩
  have ratio : (settled d.resolved).resolvedNum ≤ (settled d.resolved).resolvedDen := by
    have least : min (marketAt c mkt).realizedPool (marketAt c mkt).totalPosPnl ≤ (marketAt c mkt).totalPosPnl := by
      rw [UInt64.min_def]
      split
      · assumption
      · exact UInt64.le_refl _
    unfold settled handOn ResolveCall.resolved
    split <;> (try split) <;> exact least
  have fixed : (settled d.resolved).resolvedNum = min (marketAt c mkt).realizedPool (marketAt c mkt).totalPosPnl ∧
      (settled d.resolved).resolvedDen = (marketAt c mkt).totalPosPnl := by
    unfold settled handOn ResolveCall.resolved
    split <;> (try split) <;> exact ⟨rfl, rfl⟩
  refine ⟨d, rfl, rfl, rfl, ok, ready, ⟨after.2.1, after.2.2.1, after.2.2.2, ?_⟩, moved ▸ kept.1, moved ▸ ratio,
    moved ▸ fixed, out⟩
  rw [moved, kept.2]
  exact is.2.2.2

/-! ### Op 17: claim -/

theorem claim {c : Chain} {pid dex vault mkt p : Pubkey} (r : Ready c pid dex vault) (is : MarketOf c pid dex mkt)
    (resolved : (marketAt c mkt).status = STATUS_RESOLVED) (isP : PortfolioOf c pid dex p)
    {l : Rec.Leg} (has : l ∈ positions c p) (here : l.market = mkt) (flat : l.side = SIDE_FLAT)
    (free : l.lockedMm = 0) :
    ∃ d : ClaimCall, d.c = c ∧ d.pid = pid ∧ d.sg = [] ∧ d.ok ∧ Ready d.after pid dex vault ∧
      MarketOf d.after pid dex mkt ∧ (marketAt d.after mkt).status = STATUS_RESOLVED ∧
      PortfolioOf d.after pid dex p ∧ (∀ x ∈ positions d.after p, x.market ≠ mkt) ∧
      (∀ k, k ≠ mkt → k ≠ p → d.after.acctOrEmpty k = c.acctOrEmpty k) ∧
      (marketAt d.after mkt).resolvedNum = (marketAt c mkt).resolvedNum ∧
      (marketAt d.after mkt).resolvedDen = (marketAt c mkt).resolvedDen ∧
      Headline.money d.after p = Headline.money c p +
        gainKept c mkt p * (marketAt c mkt).resolvedNum.toNat / (marketAt c mkt).resolvedDen.toNat ∧
      Kept c d.after pid dex ∧ (∀ x ∈ positions d.after p, x ∈ positions c p) ∧
      (∀ x ∈ positions c p, x.market ≠ mkt → x ∈ positions d.after p) := by
  obtain ⟨j, small, rfl, used⟩ : ∃ j < 8, l = positionIn (c.acctOrEmpty p).data j ∧
      (positionIn (c.acctOrEmpty p).data j).active ≠ 0 := by
    obtain ⟨mem, used⟩ := List.mem_filter.mp has
    obtain ⟨j, within, eq⟩ := List.mem_map.mp mem
    exact ⟨j, List.mem_range.mp within, eq.symm, by rw [eq]; simpa using used⟩
  have apart : mkt ≠ p := fun e => by
    have size : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
    exact size (is.2.1.symm.trans (e ▸ isP).2.1)
  have shape := r.sane.2.1 p isP
  have own := shape.2.2.2 _ has
  have ix1 : byteArrayRead (ByteArray.mk #[IxOp.claimResolved, UInt8.ofNat j]) 1 = UInt8.ofNat j := rfl
  have fits : AgaveTxBounds c [writable mkt, writable p] [] (ByteArray.mk #[IxOp.claimResolved, UInt8.ofNat j]) :=
    setup (pid := pid) r.sizes (by simp) (by simp [ByteArray.size]) (by simpa [writable] using apart)
  let d : ClaimCall := {
    c := c, pid := pid, sg := [], ix := ByteArray.mk #[IxOp.claimResolved, UInt8.ofNat j],
    metas := [writable mkt, writable p], cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none,
    enough := Nat.le_refl _, fits := fits, opcode := ⟨by simp [ByteArray.size], rfl⟩,
    policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }
  have index : d.index = j := by
    change (byteArrayRead (ByteArray.mk #[IxOp.claimResolved, UInt8.ofNat j]) 1).toNat = j
    rw [ix1]
    exact UInt8.toNat_ofNat_of_lt' (by change j < 256; omega)
  have leg : d.leg = positionIn (c.acctOrEmpty p).data j := by
    change positionIn (c.acctOrEmpty p).data d.index = _
    rw [index]
  have gain : (positionIn (c.acctOrEmpty p).data j).posPnl ≤ (marketAt c mkt).totalPosPnl := by
    have sum := (r.sane.1 [p] (by simp) (fun q m => List.mem_singleton.mp m ▸ isP) mkt is).2.2.1
    refine UInt64.le_iff_toNat_le.mpr (Nat.le_trans ?_ sum)
    have mem : positionIn (c.acctOrEmpty p).data j ∈ (positions c p).filter (·.market = mkt) :=
      List.mem_filter.mpr ⟨has, by simpa using here⟩
    have one : ∀ {xs : List Rec.Leg} {x}, x ∈ xs → x.posPnl.toNat ≤ (xs.map (·.posPnl.toNat)).sum := by
      intro xs x m
      induction xs with
      | nil => exact absurd m List.not_mem_nil
      | cons y ys ih =>
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp m with rfl | m
        · exact Nat.le_add_right ..
        · exact Nat.le_trans (ih m) (Nat.le_add_left ..)
    simpa [heldIn] using one mem
  have money := market_money r is
  have pool : d.pay ≤ (marketAt c mkt).realizedPool.toNat := by
    unfold ClaimCall.pay
    change (if (marketAt c mkt).resolvedDen = 0 then 0 else d.leg.posPnl.toNat * (marketAt c mkt).resolvedNum.toNat /
      (marketAt c mkt).resolvedDen.toNat) ≤ _
    split
    · exact Nat.zero_le _
    · next some =>
        rw [leg]
        exact Audit.Resolve.claim_poolCovers _ _ (r.exact.2 mkt is resolved) gain some
  have two : (marketAt c mkt).realizedPool.toNat + (portfolioAt c p).capital.toNat < most := by
    have all := r.backed [mkt, p] (by simpa using apart)
    have m : owedBy c pid dex mkt = (marketAt c mkt).realizedPool.toNat + (marketAt c mkt).crossMarginBuffer.toNat +
        (marketAt c mkt).rewardAccrued.toNat + (marketAt c mkt).bankruptcyBuffer.toNat := ite_eq_left is
    have q : owedBy c pid dex p = (portfolioAt c p).capital.toNat + (portfolioAt c p).totalLockedMm.toNat :=
      (Booked.owedBy_portfolio isP).trans (ite_eq_left rfl)
    simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, m, q] at all
    have few := r.few
    omega
  have livesM := r.sane.2.2.2 mkt (.inr (.inl is))
  have livesP := r.sane.2.2.2 p (.inr (.inr isP))
  have record : Audit.MarketAt d.mkt.old d.pid := ⟨livesM, is.1, is.2.1, is.2.2.1⟩
  have pRecord : Audit.PortfolioAt d.pfl.old d.pid := ⟨livesP, isP.1, isP.2.1, isP.2.2.1⟩
  have up : d.mkt.writable ∧ d.pfl.writable := by
    change metaIsWritable [writable mkt, writable p] mkt = true ∧ metaIsWritable [writable mkt, writable p] p = true
    simp [metaIsWritable, writable]
  have distinct : d.Distinct := by
    change [mkt, p].Nodup
    simpa using apart
  have capital : Fits (d.pfl.before.capital.toNat + d.pay) := by
    change (portfolioAt c p).capital.toNat + d.pay < 2 ^ 64
    unfold most at two
    omega
  have roomy : d.paid.totalPosPnl = 0 → Room d.paid := fun _ => by
    refine room (Nat.lt_of_le_of_lt ?_ money)
    have le : UInt64.ofNat d.pay ≤ (marketAt c mkt).realizedPool := by
      refine UInt64.le_iff_toNat_le.mpr ?_
      rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt pool (UInt64.toNat_lt _))]
      exact pool
    have less : d.paid.realizedPool.toNat ≤ (marketAt c mkt).realizedPool.toNat := by
      change ((marketAt c mkt).realizedPool - UInt64.ofNat d.pay).toNat ≤ _
      rw [UInt64.toNat_sub_of_le _ _ le]
      exact Nat.sub_le ..
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right less _) _) _
  have inRange : d.index < MAX_LEGS.toNat := by
    rw [index]
    exact small
  have legUsed : d.leg.active ≠ 0 := by
    rw [leg]
    exact used
  have legHere : d.leg.market = d.mkt.key := by
    rw [leg]
    exact here
  have legFlat : d.leg.side = SIDE_FLAT := by
    rw [leg]
    exact flat
  have legEmpty : d.leg.rawBasis = 0 := by
    rw [leg]
    exact (own.2.2.2.2.1).mp flat
  have legFree : d.leg.lockedMm = 0 := by
    rw [leg]
    exact free
  have legGain : d.leg.posPnl ≤ d.mkt.before.totalPosPnl := by
    rw [leg]
    exact gain
  have ok : d.ok := Audit.Resolve.claim_works d ⟨rfl, distinct, rfl, up.1, up.2, record, pRecord,
    (isP.2.2.2.trans is.2.2.2.symm), resolved, inRange, legUsed, legHere, legFlat, legEmpty, legFree, pool,
    legGain, capital, roomy⟩
  obtain ⟨pflNow, mktNow, taken, others, mktData, pflData, mktRec, pflRec, only⟩ := Audit.Resolve.claim_effect d ok
  have out : ∀ k, k ≠ mkt → k ≠ p → d.after.acctOrEmpty k = c.acctOrEmpty k := fun k a b =>
    d.after_of_onlyChanges ok only fun h => by
      rcases List.mem_cons.mp h with h | h
      · exact a h
      · exact b (List.mem_singleton.mp h)
  have ready : Ready d.after pid dex vault := by
    refine r.step (mine := [mkt, p]) (by simpa using apart) (fun k m => ?_) (fun k out' => ?_) (fun k m => ?_)
      (Proofs.EndSane.claim_sane d ok dex r.sane) (Exact.claim_keeps d ok dex r.sane r.exact)
      (by
        have booked := Audit.Resolve.claim_money d ok vault
        rwa [show d.mkt.before.dex = dex from is.2.2.2] at booked)
    · rcases List.mem_cons.mp m with rfl | m
      · exact .inl is
      · exact .inr (List.mem_singleton.mp m ▸ isP)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out'
      exact out k out'.1 out'.2
    · rcases List.mem_cons.mp m with rfl | m
      · exact mktData.2.2
      · rw [List.mem_singleton.mp m]
        exact pflData.2.2
  have moved : marketAt d.after mkt = settled d.paid := mktNow
  have kept : (settled d.paid).status = STATUS_RESOLVED ∧ (settled d.paid).dex = (marketAt c mkt).dex := by
    unfold settled handOn ClaimCall.paid
    split <;> (try split) <;> exact ⟨resolved, rfl⟩
  have newP : PortfolioOf d.after pid dex p := by
    refine ⟨pflRec.2.1, pflRec.2.2.1, pflRec.2.2.2, ?_⟩
    change d.pfl.after.dex = dex
    rw [pflNow]
    exact isP.2.2.2
  have ratio : (settled d.paid).resolvedNum = (marketAt c mkt).resolvedNum ∧
      (settled d.paid).resolvedDen = (marketAt c mkt).resolvedDen := by
    unfold settled handOn ClaimCall.paid
    split <;> (try split) <;> exact ⟨rfl, rfl⟩
  have paid : Headline.money d.after p = Headline.money c p +
      gainKept c mkt p * (marketAt c mkt).resolvedNum.toNat / (marketAt c mkt).resolvedDen.toNat := by
    have one : gainKept c mkt p = (positionIn (c.acctOrEmpty p).data j).posPnl.toNat := by
      unfold gainKept
      rw [one_here r.sane is isP has here]
      simp
    have pay : d.pay = gainKept c mkt p * (marketAt c mkt).resolvedNum.toNat /
        (marketAt c mkt).resolvedDen.toNat := by
      rw [one, ← leg]
      change (if (marketAt c mkt).resolvedDen = 0 then 0 else _) = _
      split
      · next none => simp [none]
      · rfl
    have now : portfolioAt d.after p = { portfolioAt c p with
        capital := (portfolioAt c p).capital + UInt64.ofNat d.pay } := pflNow
    have fits : (portfolioAt c p).capital.toNat + d.pay < 2 ^ 64 := capital
    have added : ((portfolioAt c p).capital + UInt64.ofNat d.pay).toNat = (portfolioAt c p).capital.toNat + d.pay := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.le_add_left ..) fits),
        Nat.mod_eq_of_lt fits]
    unfold Headline.money
    rw [now, ← pay]
    dsimp only
    rw [added]
    omega
  have stay : ∀ x ∈ positions d.after p, x ∈ positions c p ∧ x.market ≠ mkt := by
    intro x mx
    obtain ⟨mem, live⟩ := List.mem_filter.mp mx
    obtain ⟨i, within, rfl⟩ := List.mem_map.mp mem
    have within := List.mem_range.mp within
    by_cases mine : i = j
    · have now : positionIn (d.after.acctOrEmpty p).data i = noPosition := mine ▸ index ▸ taken
      rw [now] at live
      exact absurd live (by decide)
    have same : positionIn (d.after.acctOrEmpty p).data i = positionIn (c.acctOrEmpty p).data i :=
      others i within (index ▸ mine)
    rw [same] at live ⊢
    have there : positionIn (c.acctOrEmpty p).data i ∈ positions c p :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i, List.mem_range.mpr within, rfl⟩, live⟩
    refine ⟨there, fun eq => ?_⟩
    have numbers : (positionIn (c.acctOrEmpty p).data i).marketId =
        (positionIn (c.acctOrEmpty p).data j).marketId := by
      rw [(shape.2.2.2 _ there).2.1, own.2.1, eq, here]
    exact mine (Proofs.ClearPosition.one_place shape.2.2.1 within small (by simpa using live) used numbers)
  have newM : MarketOf d.after pid dex mkt := by
    refine ⟨mktRec.2.1, mktRec.2.2.1, mktRec.2.2.2, ?_⟩
    change (marketAt d.after mkt).dex = dex
    rw [moved, kept.2]
    exact is.2.2.2
  have stays : Kept c d.after pid dex := by
    refine Kept.of_mine (mine := [mkt, p]) (slot_after d ok) (fun k no => ?_) fun k m => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
      exact out k no.1 no.2
    rcases List.mem_cons.mp m with first | m
    · exact .inl (first ▸ ⟨is, newM⟩)
    obtain rfl := List.mem_singleton.mp m
    refine .inr ⟨isP, newP, ?_, fun x mx => ⟨x, (stay x mx).1, rfl⟩⟩
    exact congrArg (·.owner) (show portfolioAt d.after k = { portfolioAt c k with
      capital := (portfolioAt c k).capital + UInt64.ofNat d.pay } from pflNow)
  refine ⟨d, rfl, rfl, rfl, ok, ready, newM, moved ▸ kept.1, newP, fun x mx => (stay x mx).2, out,
    moved ▸ ratio.1, moved ▸ ratio.2, paid, stays, fun x mx => (stay x mx).1, fun x mx ne => ?_⟩
  obtain ⟨mem, live⟩ := List.mem_filter.mp mx
  obtain ⟨i, within, rfl⟩ := List.mem_map.mp mem
  have mine : i ≠ j := fun e => ne (e ▸ here)
  have same : positionIn (d.after.acctOrEmpty p).data i = positionIn (c.acctOrEmpty p).data i :=
    others i (List.mem_range.mp within) (index ▸ mine)
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i, within, same⟩, live⟩

/-- Every holder claims, one after the other. -/
theorem claims {pid dex vault mkt : Pubkey} : ∀ (todo : List Pubkey) {c : Chain}, Ready c pid dex vault →
    MarketOf c pid dex mkt → (marketAt c mkt).status = STATUS_RESOLVED →
    (∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = mkt) → p ∈ todo) →
    (∀ p, PortfolioOf c pid dex p → ∀ l ∈ positions c p, l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0) →
    todo.Nodup → (∀ p ∈ todo, PortfolioOf c pid dex p) →
    ∃ n c', n ≤ todo.length ∧ Unsigned pid c n c' ∧ MarketOf c' pid dex mkt ∧
      (marketAt c' mkt).status = STATUS_RESOLVED ∧
      (∀ p, PortfolioOf c' pid dex p → ∀ l ∈ positions c' p, l.market ≠ mkt) ∧
      (marketAt c' mkt).resolvedNum = (marketAt c mkt).resolvedNum ∧
      (marketAt c' mkt).resolvedDen = (marketAt c mkt).resolvedDen ∧
      (∀ p ∈ todo, Headline.money c' p = Headline.money c p +
        gainKept c mkt p * (marketAt c mkt).resolvedNum.toNat / (marketAt c mkt).resolvedDen.toNat) ∧
      (∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      Ready c' pid dex vault ∧ Kept c c' pid dex := by
  intro todo
  induction todo with
  | nil =>
    intro c ready is resolved covered _ _ _
    exact ⟨0, c, Nat.le_refl _, .done c, is, resolved, fun p isP l has here =>
      absurd (covered p isP ⟨l, has, here⟩) List.not_mem_nil, rfl, rfl, fun p x => absurd x List.not_mem_nil,
      fun _ _ _ => rfl, ready, .refl ..⟩
  | cons p rest ih =>
    intro c r is resolved covered closed once all
    have apart := List.nodup_cons.mp once
    have isHead := all p (List.mem_cons_self ..)
    by_cases holds : PortfolioOf c pid dex p ∧ ∃ l ∈ positions c p, l.market = mkt
    · obtain ⟨isP, l, has, here⟩ := holds
      obtain ⟨flat, free⟩ := closed p isP l has here
      obtain ⟨d, rfl, rfl, nobody, ok, ready, is', resolved', newP, gone, out, num, den, paid, stays, -, -⟩ :=
        claim r is resolved isP has here flat free
      have other : ∀ q, q ≠ p → PortfolioOf d.after d.pid dex q →
          PortfolioOf d.c d.pid dex q ∧ positions d.after q = positions d.c q := by
        intro q ne isQ
        have notM : q ≠ mkt := fun e => by
          have size : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
          exact size (is'.2.1.symm.trans (e ▸ isQ).2.1)
        have same := out q notM ne
        refine ⟨?_, by unfold positions; rw [same]⟩
        unfold PortfolioOf portfolioAt at isQ ⊢
        rwa [same] at isQ
      have kept : ∀ q ∈ rest, d.after.acctOrEmpty q = d.c.acctOrEmpty q := fun q member => by
        have ne : q ≠ p := fun e => apart.1 (e ▸ member)
        have isQ := all q (List.mem_cons_of_mem _ member)
        refine out q (fun e => ?_) ne
        exact absurd (is.2.1.symm.trans (e ▸ isQ.2.1)) (by decide)
      have still : ∀ q ∈ rest, PortfolioOf d.after d.pid dex q := fun q member => by
        have isQ := all q (List.mem_cons_of_mem _ member)
        unfold PortfolioOf portfolioAt at isQ ⊢
        rwa [kept q member]
      obtain ⟨n, c', le, run, is'', resolved'', done, num', den', money, untouched, ready', stays'⟩ :=
        ih ready is' resolved' (fun q isQ ⟨x, hx, ex⟩ => by
          by_cases e : q = p
          · exact absurd ex (gone x (e ▸ hx))
          obtain ⟨old, same⟩ := other q e isQ
          exact (List.mem_cons.mp (covered q old ⟨x, same ▸ hx, ex⟩)).resolve_left e)
        (fun q isQ x hx ex => by
          by_cases e : q = p
          · exact absurd ex (gone x (e ▸ hx))
          obtain ⟨old, same⟩ := other q e isQ
          exact closed q old x (same ▸ hx) ex) apart.2 still
      refine ⟨n + 1, c', Nat.succ_le_succ le,
        of_call Percolator.Core.itself d
          nobody ok run, is'', resolved'', done, num'.trans num, den'.trans den, fun q member => ?_,
        fun q no isQ => ?_, ready', stays.trans stays'⟩
      · rcases List.mem_cons.mp member with first | member
        · subst first
          have eq : c'.acctOrEmpty q = d.after.acctOrEmpty q := untouched q apart.1 newP
          have same : Headline.money c' q = Headline.money d.after q := by
            unfold Headline.money portfolioAt
            rw [eq]
          rw [same, paid]
        · have before : Headline.money d.after q = Headline.money d.c q := by
            unfold Headline.money portfolioAt
            rw [kept q member]
          have gains : gainKept d.after mkt q = gainKept d.c mkt q := by
            unfold gainKept positions
            rw [kept q member]
          rw [money q member, before, gains, num, den]
      · have ne : q ≠ p := fun e => no (e ▸ List.mem_cons_self ..)
        have same : d.after.acctOrEmpty q = d.c.acctOrEmpty q :=
          out q (fun e => absurd (is.2.1.symm.trans (e ▸ isQ.2.1)) (by decide)) ne
        refine (untouched q (fun m => no (List.mem_cons_of_mem _ m)) ?_).trans same
        unfold PortfolioOf portfolioAt at isQ ⊢
        rwa [same]
    · obtain ⟨n, c', le, run, is'', resolved'', done, num, den, money, untouched, ready', stays'⟩ :=
        ih r is resolved (fun q isQ some => by
          refine (List.mem_cons.mp (covered q isQ some)).resolve_left fun e => ?_
          exact holds ⟨e ▸ isQ, e ▸ some⟩) closed apart.2 (fun q m => all q (List.mem_cons_of_mem _ m))
      refine ⟨n, c', Nat.le_succ_of_le le, run, is'', resolved'', done, num, den, fun q member => ?_,
        fun q no isQ => untouched q (fun m => no (List.mem_cons_of_mem _ m)) isQ, ready', stays'⟩
      rcases List.mem_cons.mp member with first | member
      · subst first
        have none : gainKept c mkt q = 0 := by
          unfold gainKept
          have empty : (positions c q).filter (·.market = mkt) = [] := by
            refine List.filter_eq_nil_iff.mpr fun x m => ?_
            simp only [decide_eq_true_eq]
            exact fun here => holds ⟨isHead, x, m, here⟩
          rw [empty]
          rfl
        have same : Headline.money c' q = Headline.money c q := by
          unfold Headline.money portfolioAt
          rw [untouched q apart.1 isHead]
        rw [same, none, Nat.zero_mul, Nat.zero_div, Nat.add_zero]
      · exact money q member

end Percolator.Core.Proofs.Exit
