import Percolator.Core.Proofs.NoRug
import Percolator.Core.Proofs.PaysStep
import Percolator.Core.Proofs.TradeLock
import Percolator.Core.Proofs.OtherDexes
import Percolator.Core.Proofs.TakeoverSane
import Percolator.Core.Proofs.TakeoverTaker

/-!
# Every call settles what it touches

`NoRug.Settles`: a position that keeps its market and side is left as it was, or it is now settled at the index that its
market had. Here the general step, and the trades and the takeover.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.NoRug

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.TradeText (Deal legsIn)
open Percolator.Core.Audit.TakeoverText (Hit)

/-- One for each `IxOp`. -/
def SettlesOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → Sane c dep.progId dex → byteArrayRead data 0 = op →
  EntryStep dep c (.ours metas sg data calls) c' → PortfolioOf c dep.progId dex p → Settles c c' p

theorem settles_of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex p, Sane d.c d.pid dex → PortfolioOf d.c d.pid dex p →
      Settles d.c d.committed p) :
    SettlesOpStep op := by
  intro dep dex p c c' metas sg data calls entry sane byte step is
  refine Pays.of_call routed (Q := fun b => Settles c b p) entry byte step (fun d ok pid same _ _ => ?_)
  have := each d ok dex p (by rw [pid, same]; exact sane) (by rw [pid, same]; exact is)
  rwa [same] at this

/-- Each position that `p` holds afterwards on a side was there before, or is at the index its market had. -/
theorem settles_of_now {a b : Chain} {pid dex p : Pubkey} (sane : Sane a pid dex) (is : PortfolioOf a pid dex p)
    (each : ∀ l' ∈ positions b p, l'.side ≠ SIDE_FLAT →
      l' ∈ positions a p ∨ l'.entryK = index (marketAt a l'.market) l'.side) : Settles a b p := by
  intro l first l' second market side
  obtain ⟨has, open_⟩ := List.mem_filter.mp second
  rcases each l' has (of_decide_eq_true open_) with held | now
  · exact .inl (Proofs.Lock.one_per_market sane is (List.mem_filter.mp first).1 held market)
  · exact .inr (by rw [now, market, side])

theorem settles_of_subset {a b : Chain} {pid dex p : Pubkey} (sane : Sane a pid dex) (is : PortfolioOf a pid dex p)
    (held : ∀ l' ∈ sided b p, l' ∈ sided a p) : Settles a b p :=
  settles_of_now sane is fun l' has open_ =>
    .inl (List.mem_filter.mp (held l' (List.mem_filter.mpr ⟨has, decide_eq_true open_⟩))).1

theorem settles_of_positions {a b : Chain} {pid dex p : Pubkey} (sane : Sane a pid dex) (is : PortfolioOf a pid dex p)
    (same : positions b p = positions a p) : Settles a b p :=
  settles_of_now sane is fun _ has _ => .inl (same ▸ has)

open Proofs.TradeDone in
theorem trade_settles {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {p : Pubkey}
    (sane : Sane d.before d.pid d.dex) (is : PortfolioOf d.before d.pid d.dex p) : Settles d.before d.after p := by
  by_cases one : p = d.a ∨ p = d.b
  rotate_left
  · have out : p ∉ d.fills.map (·.market) := fun traded => by
      obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
      have long := (done.markets f mem).1.2.1
      rw [is.2.1] at long
      exact absurd long (by decide)
    refine settles_of_positions sane is (positions_kept ?_)
    rw [kept done (.inl is.1) (fun e => one (.inl e)) (fun e => one (.inr e)) out]
  refine settles_of_now sane is fun l' has open_ => ?_
  by_cases traded : l'.market ∈ d.fills.map (·.market)
  rotate_left
  · have inLegs : l' ∈ legsIn d.after p l'.market := List.mem_filter.mpr ⟨has, decide_eq_true rfl⟩
    rw [(trader done one).2.2 l'.market traded] at inLegs
    exact .inl (List.mem_filter.mp inLegs).1
  have now := (settled_after done sane p (by rcases one with h | h <;> simp [h]) l' has open_).1
  obtain ⟨f, mem, at_⟩ := List.mem_map.mp traded
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have market : marketAt d.after l'.market = marketWith (f.m d.before) m' := by
    rw [← at_]
    exact fd.market
  have old : f.m d.before = marketAt d.before l'.market := by
    rw [← at_]
    rfl
  rw [market] at now
  refine .inr (now.trans ?_)
  rw [← old]
  rfl

open Proofs.TakeoverDone in
theorem takeover_settles {h : Hit} (done : Done h) {dex p : Pubkey} (sane : Sane h.before h.pid dex)
    (is : PortfolioOf h.before h.pid dex p) : Settles h.before h.after p := by
  by_cases one : p = h.loser ∨ p = h.taker
  rotate_left
  · have notMarket : p ≠ h.market := fun e =>
      (by decide : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat)
        (is.2.1.symm.trans (e ▸ done.records.2.2.2.1))
    refine settles_of_positions sane is (positions_kept ?_)
    rw [stranger done (fun e => one (.inl e)) (fun e => one (.inr e)) notMarket]
  obtain ⟨-, -, others, -, -, was⟩ := party done one
  have here : dex = h.dex := Proofs.OtherDexes.one_dex (.inr is) (.inr was)
  rw [here] at sane is
  refine settles_of_now sane is fun l' has open_ => ?_
  by_cases traded : l'.market = h.market
  rotate_left
  · have inLegs : l' ∈ legsIn h.after p l'.market := List.mem_filter.mpr ⟨has, decide_eq_true rfl⟩
    rw [others l'.market traded] at inLegs
    exact .inl (List.mem_filter.mp inLegs).1
  have now := (settled_after done sane p (by rcases one with h | h <;> simp [h]) l' has open_).1
  obtain ⟨-, rawLong, rawShort, legs, market⟩ := market_after done sane
  rw [traded, market] at now
  refine .inr (now.trans ?_)
  rw [traded]
  rfl

end Percolator.Core.Proofs.NoRug
