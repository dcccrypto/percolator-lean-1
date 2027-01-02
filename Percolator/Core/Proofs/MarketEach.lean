import Percolator.Core.Proofs.MarketStep
import Percolator.Core.Proofs.HistoryOps

/-! # Every row of the table keeps a market a market until it has ended (`MarketOpStep`) -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.MarketEach

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never

/-- What a market of before must be afterwards. -/
def Good (c c' : Chain) (k : Pubkey) : Prop :=
  OnlyMarketCounters (marketAt c k) (marketAt c' k) ∧ (marketAt c k).status ≤ (marketAt c' k).status ∧
  (marketAt c' k).status ≤ STATUS_RESOLVED ∧ Dated c.slot (marketAt c k) (marketAt c' k)

/-- One account: a market stays one, and a new one is active. -/
def Last (c c' : Chain) (pid k : Pubkey) : Prop :=
  (∀ dex, MarketOf c pid dex k → MarketOf c' pid dex k ∧ Good c c' k) ∧
  (∀ dex, MarketOf c' pid dex k → MarketOf c pid dex k ∨ (marketAt c' k).status = STATUS_ACTIVE)

theorem markets_of {c c' : Chain} {pid : Pubkey} (each : ∀ k, Last c c' pid k) : MarketsLast pid c c' :=
  ⟨fun dex k is =>
      have ⟨now, rules, up, most, _⟩ := (each k).1 dex is
      .inl ⟨now, rules, up, most⟩,
    fun dex k is => (each k).2 dex is, fun dex k is _ => ((each k).1 dex is).2.2.2.2⟩

/-! ### The kinds of account -/

/-- The data and the owner are what they were. -/
theorem Last.same {c c' : Chain} {pid k : Pubkey} (statuses : Statuses c pid)
    (data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner) : Last c c' pid k := by
  have market : marketAt c' k = marketAt c k := by
    unfold marketAt
    rw [data]
  have is : ∀ dex, MarketOf c' pid dex k ↔ MarketOf c pid dex k := fun dex => by
    unfold MarketOf marketAt
    rw [data, owner]
  refine ⟨fun dex old => ⟨(is dex).mpr old, ?_⟩, fun dex new => .inl ((is dex).mp new)⟩
  unfold Good
  rw [market]
  exact ⟨rfl, UInt8.le_refl _, statuses dex k old, .inl ⟨rfl, rfl, rfl, rfl, fun _ => UInt64.le_refl _⟩⟩

/-- Neither before nor afterwards an account of a market's length. -/
theorem Last.none {c c' : Chain} {pid k : Pubkey} (before : (c.acctOrEmpty k).data.size ≠ Rec.Market.size.toNat)
    (after : (c'.acctOrEmpty k).data.size ≠ Rec.Market.size.toNat) : Last c c' pid k :=
  ⟨fun _ is => absurd is.2.1 before, fun _ is => absurd is.2.1 after⟩

/-- A market before and after, whose counters changed. -/
theorem Last.market {c c' : Chain} {pid dex k : Pubkey} (statuses : Statuses c pid) (was : MarketOf c pid dex k)
    (owner : (c'.acctOrEmpty k).owner = pid) (size : (c'.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (marker : byteArrayReadU32 (c'.acctOrEmpty k).data 0 = Rec.Market.marker)
    (rules : OnlyMarketCounters (marketAt c k) (marketAt c' k))
    (dated : Dated c.slot (marketAt c k) (marketAt c' k)) :
    Last c c' pid k := by
  have dexSame : (marketAt c' k).dex = (marketAt c k).dex := by
    change (marketAt c' k).dex = (marketAt c k).dex
    rw [rules]
  have new : ∀ x, MarketOf c pid x k → MarketOf c' pid x k := fun x is =>
    ⟨owner, size, marker, dexSame.trans is.2.2.2⟩
  refine ⟨fun x is => ⟨new x is, rules, ?_⟩, fun x is => .inl ⟨was.1, was.2.1, was.2.2.1, dexSame ▸ is.2.2.2⟩⟩
  refine And.imp_right (fun most => ⟨most, dated⟩) ?_
  rcases dated with ⟨kept, -⟩ | ⟨before, after, -⟩ | ⟨before, after, -⟩
  · exact ⟨kept ▸ UInt8.le_refl _, kept ▸ statuses x k is⟩
  · rw [before, after]
    decide
  · rw [before, after]
    decide

/-- No market before; afterwards it is active, if it is one. -/
theorem Last.new {c c' : Chain} {pid k : Pubkey} (none : ∀ dex, ¬ MarketOf c pid dex k)
    (active : (marketAt c' k).status = STATUS_ACTIVE) : Last c c' pid k :=
  ⟨fun dex is => absurd is (none dex), fun _ _ => .inr active⟩

/-- Only the accounts in `keys` change. -/
theorem of_keys {c c' : Chain} {pid : Pubkey} (statuses : Statuses c pid) (keys : List Pubkey)
    (rest : ∀ k ∉ keys, c'.acctOrEmpty k = c.acctOrEmpty k) (each : ∀ k ∈ keys, Last c c' pid k) :
    ∀ k, Last c c' pid k := fun k => by
  by_cases mine : k ∈ keys
  · exact each k mine
  · exact .same statuses (by rw [rest k mine]) (by rw [rest k mine])

/-! ### From the instruction to the end of the transaction -/

theorem of_after {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    (sane : ∀ dex, Sane d.committed d.pid dex) (each : ∀ k, Last d.c d.after d.pid k) :
    MarketsLast d.pid d.c d.committed := by
  have there : ∀ k, (d.after.acctOrEmpty k).data.size = Rec.Market.size.toNat →
      d.committed.acctOrEmpty k = d.after.acctOrEmpty k := fun k long => by
    rw [d.after_eq ok] at long ⊢
    cases get : d.committed.accts k with
    | none => simp only [Chain.acctOrEmpty, removeEmptied, get]
    | some a =>
      by_cases gone : a.lamports = 0 ∧ ¬ SameAcct (d.committed.acctOrEmpty k) (d.c.acctOrEmpty k)
      · have removed_ : (removeEmptied d.c d.committed).accts k = Option.none := by
          simp only [removeEmptied, get, gone, not_false_eq_true, and_self, ↓reduceIte]
        simp only [Chain.acctOrEmpty, removed_] at long
        exact absurd (show (0 : Nat) = Rec.Market.size.toNat from long) (by decide)
      · have found : (removeEmptied d.c d.committed).accts k = some a := by
          simp only [removeEmptied, get, gone, ↓reduceIte]
        simp only [Chain.acctOrEmpty, found, get]
  refine ⟨fun dex k is => .inl ?_, fun dex k is => ?_, fun dex k is _ => ?_⟩
  rotate_left 2
  · obtain ⟨now, -, -, -, dated⟩ := (each k).1 dex is
    have view : marketAt d.committed k = marketAt d.after k := by
      unfold marketAt
      rw [there k now.2.1]
    exact view ▸ dated
  · obtain ⟨now, good⟩ := (each k).1 dex is
    have eq := there k now.2.1
    obtain ⟨rules, up, most, -⟩ := good
    unfold MarketOf marketAt at *
    rw [eq]
    exact ⟨now, rules, up, most⟩
  · have lives : (d.committed.acctOrEmpty k).lamports ≠ 0 := (sane dex).2.2.2 k (.inr (.inl is))
    have eq : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := d.after_acct ok (.inl lives)
    have new : MarketOf d.after d.pid dex k := by
      unfold MarketOf marketAt at is ⊢
      rw [eq]
      exact is
    rcases (each k).2 dex new with old | active
    · exact .inl old
    · unfold marketAt at active ⊢
      rw [eq] at active
      exact .inr active

/-- About the handler's own attempts, and about the chain right after the instruction. -/
theorem of_attempts {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → (∀ dex, Sane d.c d.pid dex) → Statuses d.c d.pid →
      (∀ dex, Sane d.committed d.pid dex) → MarketsLast d.pid d.c d.committed) : MarketOpStep op :=
  fun dep c c' metas sg data calls reached numbered sane statuses byte step => by
    have after := (saneOpStep_all op dep c c' metas sg data calls reached numbered sane byte step).2
    exact of_handler routed (Q := fun a b => a = c → (∀ dex, Sane b dep.progId dex) → MarketsLast dep.progId a b)
      reached byte step (fun d ok pid _ same saneAfter => by
        rw [← pid] at saneAfter ⊢
        exact each d ok (fun x => by rw [pid, same]; exact sane x) (by rw [pid, same]; exact statuses) saneAfter)
      rfl after

theorem of_each {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ d : Attempt run op 0, d.ok → (∀ dex, Sane d.c d.pid dex) → Statuses d.c d.pid →
      ∀ k, Last d.c d.after d.pid k) : MarketOpStep op :=
  of_attempts routed fun d ok sane statuses saneAfter => of_after d ok saneAfter (each d ok sane statuses)

end Percolator.Core.Proofs.MarketEach
