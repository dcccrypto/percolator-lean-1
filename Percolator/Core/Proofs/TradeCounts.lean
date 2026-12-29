import Percolator.Core.Audit.ExactCounts
import Percolator.Core.Proofs.ExactCounts
import Percolator.Core.Proofs.GrowthStep
import Percolator.Core.Proofs.TradeSentences

/-!
# What a trade owes the histories, from `TradeDone.Done`

Both trades keep `ExactCounts` (`exactCounts`), make no market (`was_market`), and grow positions only of the two
traders (`growth`). That a market stays one is in `MarketTrade.lean`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.Exact Percolator.Core.Audit.Never
open Percolator.Core.Audit.Resolve (Covered)
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeBatch (Offer Result batch)

/-! ### What changes: the two portfolios and the traded markets -/

/-- A record of the program that is neither a traded market nor one of the two portfolios is left as it was. -/
theorem kept {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {k : Pubkey}
    (mine : (d.before.acctOrEmpty k).owner = d.pid ∨ ((d.after.acctOrEmpty k).owner = d.pid ∧
      byteArrayReadU32 (d.after.acctOrEmpty k).data 0 ≠ MAGIC_MRET))
    (a : k ≠ d.a) (b : k ≠ d.b) (traded : k ∉ d.fills.map (·.market)) :
    d.after.acctOrEmpty k = d.before.acctOrEmpty k := by
  obtain ⟨rs, x, y, -, written⟩ := done.calculation
  refine written.only k fun has => ?_
  simp only [List.cons_append, List.mem_cons, List.mem_append] at has
  rcases has with h | h | h | h
  · exact a h
  · exact b h
  · exact (written.stranger k h).elim fun before after => mine.elim before fun now => now.2 after
  · exact traded h

/-- A traded market after the call: the same account, with the numbers of the fill. -/
theorem market_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {f : Fill} (mem : f ∈ d.fills) :
    SameAccount d.before d.after f.market ∧ ∃ m, marketAt d.after f.market = marketWith (f.m d.before) m := by
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  obtain ⟨rs, x, y, run, written⟩ := done.calculation
  have len : rs.length = d.fills.length := by
    obtain ⟨offers, -⟩ := Proofs.TradeBatch.batch_iff.mp run
    simpa using congrArg List.length offers
  obtain ⟨n, hn, at_⟩ := List.mem_iff_getElem.mp mem
  have pair : (f, rs[n]'(by omega)) ∈ d.fills.zip rs :=
    List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip]; omega, by rw [List.getElem_zip, at_]⟩
  exact ⟨(written.markets _ pair).1, m', fd.market⟩

/-- One of the two portfolios: the same account and the same DEX. -/
theorem trader {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {p : Pubkey} (one : p = d.a ∨ p = d.b) :
    PortfolioOf d.before d.pid d.dex p ∧ PortfolioOf d.after d.pid d.dex p ∧
    ∀ k, k ∉ d.fills.map (·.market) → legsIn d.after p k = legsIn d.before p k := by
  obtain ⟨rs, x, y, -, written⟩ := done.calculation
  have was : PortfolioOf d.before d.pid d.dex p := by
    rcases one with rfl | rfl
    · exact done.records.1
    · exact done.records.2
  have is : ∃ w ys, Trader d p w ys := by
    rcases one with rfl | rfl
    · exact ⟨_, _, written.first⟩
    · exact ⟨_, _, written.second⟩
  obtain ⟨w, ys, t⟩ := is
  refine ⟨was, ⟨t.account.1.trans was.1, t.account.2.2.1.trans was.2.1, t.account.2.2.2.trans was.2.2.1, ?_⟩,
    t.others⟩
  rw [t.header]
  exact was.2.2.2

/-! ### The markets stay -/

/-- A market before or after the call is a traded one, or it is left as it was. -/
theorem traded_or_kept {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {k : Pubkey}
    (long : (d.before.acctOrEmpty k).data.size = Rec.Market.size.toNat ∨
      (d.after.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (mine : (d.before.acctOrEmpty k).owner = d.pid ∨ ((d.after.acctOrEmpty k).owner = d.pid ∧
      byteArrayReadU32 (d.after.acctOrEmpty k).data 0 ≠ MAGIC_MRET)) :
    k ∈ d.fills.map (·.market) ∨ d.after.acctOrEmpty k = d.before.acctOrEmpty k := by
  have apart : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  by_cases traded : k ∈ d.fills.map (·.market)
  · exact .inl traded
  have no : ∀ p, p = d.a ∨ p = d.b → k ≠ p := by
    intro p one eq
    subst eq
    obtain ⟨was, is, -⟩ := trader done one
    rcases long with h | h
    · exact apart (was.2.1.symm.trans h)
    · exact apart (is.2.1.symm.trans h)
  exact .inr (kept done mine (no _ (.inl rfl)) (no _ (.inr rfl)) traded)

/-- The call makes no market. -/
theorem was_market {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {dex k : Pubkey}
    (is : MarketOf d.after d.pid dex k) : MarketOf d.before d.pid dex k := by
  have record : byteArrayReadU32 (d.after.acctOrEmpty k).data 0 ≠ MAGIC_MRET := by
    rw [is.2.2.1]
    decide
  rcases traded_or_kept done (.inr is.2.1) (.inr ⟨is.1, record⟩) with traded | same
  · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    have was := (done.markets f mem).1
    obtain ⟨-, m, now⟩ := market_after done mem
    have dexSame : d.dex = dex := by
      have := is.2.2.2
      rw [now] at this
      exact was.2.2.2.symm.trans this
    exact dexSame ▸ was
  · unfold MarketOf marketAt at is ⊢
    rwa [same] at is

/-! ### Only the two traders' positions grow -/

/-- **Sentence 6 for a trade.** Both traders consented: each signed, or their matcher was called. -/
theorem growth {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {e : TxEntry}
    (first : Consented d.before d.a e) (second : Consented d.before d.b e) :
    Proofs.Never.GrowthAllowed d.pid d.before d.after e := by
  intro dex p is grew
  have apart : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  by_cases one : p = d.a ∨ p = d.b
  · obtain ⟨was, now, -⟩ := trader done one
    have same : d.dex = dex := now.2.2.2.symm.trans is.2.2.2
    refine ⟨same ▸ was, ?_⟩
    rcases one with rfl | rfl
    · exact first
    · exact second
  · have view : d.after.acctOrEmpty p = d.before.acctOrEmpty p := by
      have record : byteArrayReadU32 (d.after.acctOrEmpty p).data 0 ≠ MAGIC_MRET := by
        rw [is.2.2.1]
        decide
      refine kept done (.inr ⟨is.1, record⟩) (fun h => one (.inl h)) (fun h => one (.inr h)) fun traded => ?_
      obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
      have market := (market_after done mem).1.2.2.1.trans (done.markets f mem).1.2.1
      exact apart (is.2.1.symm.trans market)
    refine absurd grew (Proofs.Never.not_grew ?_)
    unfold positions
    rw [view]

/-! ### The markets count what the portfolios hold -/

/-- 1 for a position with a side. -/
private abbrev one (l : Rec.Leg) : Nat := if l.side = SIDE_FLAT then 0 else 1

private theorem share_legs (c : Chain) (p k : Pubkey) (f : Rec.Leg → Nat) :
    Proofs.Exact.share c p k f = ((legsIn c p k).map f).sum := rfl

/-- A position, as the three counts read it. -/
private structure Counts (c : Chain) (p k : Pubkey) (y : Position) : Prop where
  long : Proofs.Exact.share c p k (units SIDE_LONG) = y.long.toNat
  short : Proofs.Exact.share c p k (units SIDE_SHORT) = y.short.toNat
  count : Proofs.Exact.share c p k one = Proofs.TradeEffects.hasUnits y

private theorem no_leg {c : Chain} {p k : Pubkey} {y : Position} (none : legsIn c p k = []) (long : y.long = 0)
    (short : y.short = 0) : Counts c p k y := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [share_legs, none, long, short, Proofs.TradeEffects.hasUnits]

private theorem counts_before {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex)
    (is : PortfolioOf c pid dex p) (k : Pubkey) : Counts c p k (read c p k) := by
  rcases one_record (k := k) sane is with e | ⟨l, e, mem, -⟩
  · have nothing : read c p k = ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
      unfold read
      rw [e]
    exact no_leg e (by rw [nothing]) (by rw [nothing])
  have rules := (sane.2.1 p is).2.2.2 l mem
  have flat := rules.2.2.2.1
  have empty := rules.2.2.2.2.1
  have eq : read c p k = positionOf l := by
    unfold read
    rw [e]
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  rw [eq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [share_legs, e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, units,
      positionOf]
    split <;> rfl
  · simp only [share_legs, e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, units,
      positionOf]
    split <;> rfl
  · simp only [share_legs, e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, one,
      positionOf, Proofs.TradeEffects.hasUnits]
    rcases flat with h | h | h
    · simp [h, d.1, d.2.1]
    · have some : l.rawBasis ≠ 0 := fun z => d.1 ((empty.mpr z).symm.trans h)
      simp [h, d.1.symm, d.2.2.2, some]
    · have some : l.rawBasis ≠ 0 := fun z => d.2.1 ((empty.mpr z).symm.trans h)
      simp [h, d.2.1.symm, d.2.2.1, some]

private theorem counts_after {c : Chain} {p k : Pubkey} {id : UInt64} {y : Position} (stored : Stored c p k id y)
    (oneSide : y.long = 0 ∨ y.short = 0) : Counts c p k y := by
  have d : SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT ∧ SIDE_SHORT ≠ SIDE_LONG ∧ SIDE_LONG ≠ SIDE_SHORT := by
    decide
  unfold Stored at stored
  split at stored
  · rename_i gone
    exact no_leg stored gone.1 gone.2.1
  obtain ⟨l, e, holds⟩ := stored
  have side := holds.side
  have raw := holds.numbers.1
  have sides : (l.side = SIDE_LONG ∧ l.rawBasis = y.long ∧ y.long ≠ 0 ∧ y.short = 0) ∨
      (l.side = SIDE_SHORT ∧ l.rawBasis = y.short ∧ y.long = 0 ∧ y.short ≠ 0) ∨
      (l.side = SIDE_FLAT ∧ y.long = 0 ∧ y.short = 0) := by
    by_cases long : y.long = 0
    · by_cases short : y.short = 0
      · exact .inr (.inr ⟨by rw [side]; simp [long, short], long, short⟩)
      · refine .inr (.inl ⟨by rw [side]; simp [long, short], ?_, long, short⟩)
        rw [raw, long, UInt64.zero_add]
    · have short : y.short = 0 := oneSide.resolve_left long
      refine .inl ⟨by rw [side]; simp [long], ?_, long, short⟩
      rw [raw, short, UInt64.add_zero]
  have total : ∀ f : Rec.Leg → Nat, Proofs.Exact.share c p k f = f l := fun f => by
    simp only [share_legs, e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rcases sides with ⟨h, r, long, short⟩ | ⟨h, r, long, short⟩ | ⟨h, long, short⟩
  · have sum : y.long + y.short ≠ 0 := by rw [short, UInt64.add_zero]; exact long
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [total, one, units, show Proofs.TradeEffects.hasUnits y = 1 from ite_eq_right sum, h, r, short, d.1.symm,
        d.2.2.2, ite_true, ite_false] <;> rfl
  · have sum : y.long + y.short ≠ 0 := by rw [long, UInt64.zero_add]; exact short
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [total, one, units, show Proofs.TradeEffects.hasUnits y = 1 from ite_eq_right sum, h, r, long, d.2.1.symm,
        d.2.2.1, ite_true, ite_false] <;> rfl
  · have sum : y.long + y.short = 0 := by rw [long, short, UInt64.add_zero]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [total, one, units, show Proofs.TradeEffects.hasUnits y = 0 from ite_eq_left sum, h, long, short, d.1,
        d.2.1, ite_true, ite_false] <;> rfl

/-- Taking one portfolio out of a list with no double. -/
private theorem sum_without (g : Pubkey → Nat) (p : Pubkey) : ∀ ps : List Pubkey, ps.Nodup → (p ∉ ps → g p = 0) →
    (ps.map g).sum = g p + ((ps.filter (· ≠ p)).map g).sum := by
  intro ps once zero
  by_cases mem : p ∈ ps
  · induction ps with
    | nil => cases mem
    | cons q qs ih =>
      obtain ⟨fresh, once⟩ := List.nodup_cons.mp once
      by_cases same : q = p
      · have all : qs.filter (· ≠ p) = qs :=
          List.filter_eq_self.mpr fun x has => decide_eq_true fun (e : x = p) => fresh (same ▸ e ▸ has)
        have out : (q :: qs).filter (· ≠ p) = qs := by
          rw [List.filter_cons_of_neg (by simp [same]), all]
        rw [out, List.map_cons, List.sum_cons, same]
      · have inside : p ∈ qs := (List.mem_cons.mp mem).resolve_left fun e => same e.symm
        have keep : (q :: qs).filter (· ≠ p) = q :: qs.filter (· ≠ p) := by
          simp only [List.filter_cons, ne_eq, same, not_false_eq_true, decide_true, ite_true]
        rw [keep, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
          ih once (fun out => absurd inside out) inside]
        omega
  · have all : ps.filter (· ≠ p) = ps :=
      List.filter_eq_self.mpr fun x has => decide_eq_true fun (e : x = p) => mem (e ▸ has)
    rw [all, zero mem, Nat.zero_add]

theorem exactCounts {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) (was : ExactCounts d.before d.pid d.dex) :
    ExactCounts d.after d.pid d.dex := by
  have apart : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  obtain ⟨⟨ps, once, are, all, counted⟩, resolved⟩ := was
  have both : ∀ p, p = d.a ∨ p = d.b → PortfolioOf d.before d.pid d.dex p ∧ PortfolioOf d.after d.pid d.dex p ∧
      ∀ k, k ∉ d.fills.map (·.market) → legsIn d.after p k = legsIn d.before p k := fun p one => trader done one
  -- the other portfolios are left as they were
  have others : ∀ p, p ≠ d.a → p ≠ d.b →
      PortfolioOf d.before d.pid d.dex p ∨ PortfolioOf d.after d.pid d.dex p →
      d.after.acctOrEmpty p = d.before.acctOrEmpty p := by
    intro p a b is
    have size : (d.before.acctOrEmpty p).data.size = Rec.Portfolio.accountSize.toNat ∨
        (d.after.acctOrEmpty p).data.size = Rec.Portfolio.accountSize.toNat :=
      is.imp (·.2.1) (·.2.1)
    refine kept done (is.imp (·.1) fun now => ⟨now.1, fun h =>
      (by decide : Rec.Portfolio.marker ≠ MAGIC_MRET) (now.2.2.1.symm.trans h)⟩) a b fun traded => ?_
    obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    have market := (done.markets f mem).1.2.1
    have after := (market_after done mem).1.2.2.1.trans market
    rcases size with h | h
    · exact apart (h.symm.trans market)
    · exact apart (h.symm.trans after)
  have same : ∀ p, d.after.acctOrEmpty p = d.before.acctOrEmpty p →
      (PortfolioOf d.after d.pid d.dex p ↔ PortfolioOf d.before d.pid d.dex p) ∧
        positions d.after p = positions d.before p := by
    intro p eq
    unfold PortfolioOf portfolioAt positions
    rw [eq]
    exact ⟨Iff.rfl, rfl⟩
  let rest := (ps.filter (· ≠ d.a)).filter (· ≠ d.b)
  have rest_mem : ∀ p ∈ rest, p ∈ ps ∧ p ≠ d.a ∧ p ≠ d.b := fun p has => by
    simp only [rest, List.mem_filter, decide_eq_true_eq] at has
    exact ⟨has.1.1, has.1.2, has.2⟩
  have nodup : (d.a :: d.b :: rest).Nodup := by
    refine List.nodup_cons.mpr ⟨fun has => ?_, List.nodup_cons.mpr ⟨fun has => ?_, (once.filter _).filter _⟩⟩
    · rcases List.mem_cons.mp has with eq | has
      · exact done.two eq
      · exact (rest_mem _ has).2.1 rfl
    · exact (rest_mem _ has).2.2 rfl
  refine ⟨⟨d.a :: d.b :: rest, nodup, fun p has => ?_, fun p is full => ?_, fun k is => ?_⟩, fun k is now => ?_⟩
  · rcases List.mem_cons.mp has with eq | has
    · exact (both p (.inl eq)).2.1
    rcases List.mem_cons.mp has with eq | has
    · exact (both p (.inr eq)).2.1
    obtain ⟨mem, a, b⟩ := rest_mem p has
    exact (same p (others p a b (.inl (are p mem)))).1.mpr (are p mem)
  · by_cases a : p = d.a
    · exact a ▸ List.mem_cons_self
    by_cases b : p = d.b
    · exact b ▸ List.mem_cons_of_mem _ List.mem_cons_self
    have eq := others p a b (.inr is)
    have held := all p ((same p eq).1.mp is) ((same p eq).2 ▸ full)
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
    simp only [rest, List.mem_filter, decide_eq_true_eq]
    exact ⟨⟨held, a⟩, b⟩
  · -- the market was one before, and the sums change by what the two portfolios change
    have isBefore := was_market done is
    have split : ∀ f : Rec.Leg → Nat,
        heldIn d.before ps k f =
            Proofs.Exact.share d.before d.a k f + Proofs.Exact.share d.before d.b k f + heldIn d.before rest k f ∧
        heldIn d.after (d.a :: d.b :: rest) k f =
          Proofs.Exact.share d.after d.a k f + Proofs.Exact.share d.after d.b k f + heldIn d.before rest k f := by
      intro f
      have empty : ∀ p, PortfolioOf d.before d.pid d.dex p → p ∉ ps → Proofs.Exact.share d.before p k f = 0 := by
        intro p is out
        have none : positions d.before p = [] := Classical.byContradiction fun full => out (all p is full)
        unfold Proofs.Exact.share
        rw [none]
        rfl
      have unchanged : heldIn d.after rest k f = heldIn d.before rest k f := by
        refine congrArg List.sum (List.map_congr_left fun p has => ?_)
        obtain ⟨mem, a, b⟩ := rest_mem p has
        rw [(same p (others p a b (.inl (are p mem)))).2]
      constructor
      · have first := sum_without (fun p => Proofs.Exact.share d.before p k f) d.a ps once (empty d.a done.records.1)
        have second := sum_without (fun p => Proofs.Exact.share d.before p k f) d.b (ps.filter (· ≠ d.a))
          (once.filter _)
          (fun out => empty d.b done.records.2 fun mem =>
            out (List.mem_filter.mpr ⟨mem, decide_eq_true done.two.symm⟩))
        have e : heldIn d.before ps k f = (ps.map fun p => Proofs.Exact.share d.before p k f).sum := rfl
        have e' : heldIn d.before rest k f = (rest.map fun p => Proofs.Exact.share d.before p k f).sum := rfl
        rw [e, e', first, second, Nat.add_assoc]
      · rw [← unchanged]
        change Proofs.Exact.share d.after d.a k f + (Proofs.Exact.share d.after d.b k f + heldIn d.after rest k f) = _
        rw [Nat.add_assoc]
    have old := counted k isBefore
    unfold Counted at old ⊢
    dsimp only at old ⊢
    rw [(split _).1, (split _).1, (split _).1] at old
    rw [(split _).2, (split _).2, (split _).2]
    by_cases traded : k ∈ d.fills.map (·.market)
    · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
      obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
      have so := sound done sane mem
      have sides := Proofs.TradeEffects.one_side_after fd.run so
      obtain ⟨legs, long, short⟩ := Proofs.TradeEffects.fill_counts fd.run so
      have who := (done.markets f mem).2
      have are' : PortfolioOf d.before d.pid d.dex f.buyer ∧ PortfolioOf d.before d.pid d.dex f.seller := by
        rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
        · exact done.records
        · exact done.records.symm
      have x := counts_before sane are'.1 f.market
      have y := counts_before sane are'.2 f.market
      have x' := counts_after (y := { a' with lock := lockB }) fd.buyer sides.1
      have y' := counts_after (y := { b' with lock := lockS }) fd.seller sides.2
      have now : marketAt d.after f.market = marketWith (f.m d.before) m' := fd.market
      have l : (marketAt d.after f.market).rawBasisLong = m'.long.units := by rw [now]; rfl
      have s : (marketAt d.after f.market).rawBasisShort = m'.short.units := by rw [now]; rfl
      have n : (marketAt d.after f.market).activeLegs = m'.openLegs := by rw [now]; rfl
      have l0 : (bookOf (f.m d.before)).long.units = (marketAt d.before f.market).rawBasisLong := rfl
      have s0 : (bookOf (f.m d.before)).short.units = (marketAt d.before f.market).rawBasisShort := rfl
      have n0 : (bookOf (f.m d.before)).openLegs = (marketAt d.before f.market).activeLegs := rfl
      have lock : Proofs.TradeEffects.hasUnits { a' with lock := lockB } = Proofs.TradeEffects.hasUnits a' := rfl
      have lock' : Proofs.TradeEffects.hasUnits { b' with lock := lockS } = Proofs.TradeEffects.hasUnits b' := rfl
      rw [l0] at long
      rw [s0] at short
      rw [n0] at legs
      rw [l, s, n]
      rcases who with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at x x' <;> rw [h2] at y y' <;>
        rw [x.long, y.long, x.short, y.short, x.count, y.count] at old <;>
        rw [x'.long, y'.long, x'.short, y'.short, x'.count, y'.count, lock, lock'] <;>
        rw [h1, h2] at long short legs <;> dsimp only <;> omega
    · have view : d.after.acctOrEmpty k = d.before.acctOrEmpty k :=
        (traded_or_kept done (.inl isBefore.2.1) (.inl isBefore.1)).resolve_left traded
      have market : marketAt d.after k = marketAt d.before k := by
        unfold marketAt
        rw [view]
      have mine : ∀ (p : Pubkey), p = d.a ∨ p = d.b → ∀ f : Rec.Leg → Nat,
          Proofs.Exact.share d.after p k f = Proofs.Exact.share d.before p k f :=
        fun p one f => by rw [share_legs, share_legs, (both p one).2.2 k traded]
      rw [market, mine d.a (.inl rfl), mine d.a (.inl rfl), mine d.a (.inl rfl), mine d.b (.inr rfl),
        mine d.b (.inr rfl), mine d.b (.inr rfl)]
      exact old
  · have old := was_market done is
    by_cases traded : k ∈ d.fills.map (·.market)
    · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
      obtain ⟨-, m, eq⟩ := market_after done mem
      have active := (done.header f mem).market.2
      rw [eq] at now
      have before : (f.m d.before).status = STATUS_RESOLVED := now
      rcases active with h | h <;> exact absurd (h.symm.trans before) (by decide)
    · have view : d.after.acctOrEmpty k = d.before.acctOrEmpty k :=
        (traded_or_kept done (.inl old.2.1) (.inl old.1)).resolve_left traded
      have market : marketAt d.after k = marketAt d.before k := by
        unfold marketAt
        rw [view]
      rw [market] at now ⊢
      exact resolved k old now

end Percolator.Core.Proofs.TradeDone
