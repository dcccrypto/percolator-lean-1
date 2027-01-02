import Percolator.Core.Proofs.LentTrade
import Percolator.Core.Proofs.TakeoverTable
import Percolator.Core.Proofs.TakeoverTaker

/-!
# A takeover keeps the books, from `TakeoverDone.Done`

The fill inside books for each of the two at most what had accrued, the market's room changes by exactly what is
booked, and both are settled in this market afterwards. Positions in other markets stay.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Audit.Headline
open Percolator.Core.Audit.TakeoverText (Hit)
open Percolator.Core.Impl.TradeFill Percolator.Core.Impl.Settle
open Percolator.Core.Proofs.Lent
open Percolator.Core.Proofs.TradeReduces (asTrader)
open Percolator.Core.Proofs.TradeDone (bookOf marketWith Stored fill_room read_due)

/-- What a portfolio is due in a market depends on its records there and on the market's indexes. -/
private theorem due_legs {c c' : Chain} {p k : Pubkey} (legs : legsIn c' p k = legsIn c p k)
    (index_ : ∀ s, index (marketAt c' k) s = index (marketAt c k) s) : due c' p k = due c p k := by
  have swap : ∀ L : List Rec.Leg, (L.filter (·.side ≠ SIDE_FLAT)).filter (·.market = k) =
      (L.filter (·.market = k)).filter (·.side ≠ SIDE_FLAT) := fun L => by
    rw [List.filter_filter, List.filter_filter]
    exact List.filter_congr fun _ _ => Bool.and_comm _ _
  have places : (positions c' p).filter (·.market = k) = (positions c p).filter (·.market = k) := legs
  unfold due held sided
  rw [swap, swap, places]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  unfold open_
  rw [index_]

private theorem lock_unread (m : Impl.TradeFill.Book) (pool : Pool) (r : Position) (lock : UInt64) :
    Proofs.Settle.booked (Proofs.TradeEffects.indexOf m { r with lock }) pool (asTrader { r with lock }) =
      Proofs.Settle.booked (Proofs.TradeEffects.indexOf m r) pool (asTrader r) := rfl

/-- Afterwards both are settled in this market. -/
private theorem settled {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {p : Pubkey}
    (party_ : p = h.loser ∨ p = h.taker) : due h.after p h.market = 0 := by
  refine sum_zero _ _ fun l inside => ?_
  have two : l ∈ sided h.after p ∧ decide (l.market = h.market) = true := List.mem_filter.mp inside
  have three : l ∈ positions h.after p ∧ decide (l.side ≠ SIDE_FLAT) = true := List.mem_filter.mp two.1
  have now := (settled_after done sane p (by simpa using party_) l three.1 (of_decide_eq_true three.2)).1
  rw [of_decide_eq_true two.2] at now
  unfold open_
  rw [now, Int.sub_self, Int.mul_zero]

/-- **A takeover keeps the books.** -/
theorem keepsBooks {X : Nat} {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {dex k : Pubkey}
    (fits : LossesFit h.before h.pid dex k) (owes : Books X h.before h.pid dex k) : Books X h.after h.pid dex k := by
  refine owes.of_same (Nat.le_refl X) ?_
  intro is
  have was := was_market done sane is
  have apart : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  have notPortfolio : ∀ p, PortfolioOf h.before h.pid h.dex p → k ≠ p := fun p before e =>
    apart (before.2.1.symm.trans (e ▸ was.2.1))
  -- whoever is neither of the two keeps their records
  have third : ∀ q, q ≠ h.loser → q ≠ h.taker → PortfolioOf h.before h.pid dex q →
      positions h.after q = positions h.before q := fun q a b isQ => by
    have notM : q ≠ h.market := fun e => apart (isQ.2.1.symm.trans (e ▸ done.records.2.2.2.1))
    unfold positions
    rw [stranger done a b notM]
  have portfolio : ∀ q, PortfolioOf h.before h.pid dex q ↔ PortfolioOf h.after h.pid dex q := fun q => by
    by_cases party_ : q = h.loser ∨ q = h.taker
    · have before : PortfolioOf h.before h.pid h.dex q := (party done party_).2.2.2.2.2
      have after := (kinds_after done sane q).2.1.mpr before
      exact ⟨fun x => (OtherDexes.one_dex (.inr x) (.inr before)) ▸ after,
        fun x => (OtherDexes.one_dex (.inr x) (.inr after)) ▸ before⟩
    by_cases isM : q = h.market
    · subst isM
      have market := (kinds_after done sane h.market).1.mpr done.records.2.2
      exact ⟨fun x => absurd (x.2.1.symm.trans done.records.2.2.2.1) apart,
        fun x => absurd (x.2.1.symm.trans market.2.1) apart⟩
    have same := stranger done (fun e => party_ (.inl e)) (fun e => party_ (.inr e)) isM
    unfold PortfolioOf portfolioAt
    rw [same]
  by_cases traded : k = h.market
  rotate_left
  · have market : marketAt h.after k = marketAt h.before k := by
      unfold marketAt
      rw [stranger done (notPortfolio _ done.records.1) (notPortfolio _ done.records.2.1) traded]
    refine ⟨was, by rw [market], by rw [market], by rw [market],
      fun _ => by rw [market]; exact Nat.le_refl _, fun live => (owes.live was live).booked [] List.nodup_nil
      (fun _ m => absurd m List.not_mem_nil)
      (fun _ m => absurd m List.not_mem_nil) (fun _ m => absurd m List.not_mem_nil) ?_
      fun q _ => ⟨portfolio q, fun isQ => due_legs ?_ (fun s => by rw [market])⟩⟩
    · rw [market]
      exact Int.le_of_eq (by simp [dues])
    by_cases party_ : q = h.loser ∨ q = h.taker
    · exact (party done party_).2.2.1 k traded
    · unfold legsIn
      rw [third q (fun e => party_ (.inl e)) (fun e => party_ (.inr e)) isQ]
  subst traded
  have here : dex = h.dex := is.2.2.2.symm.trans ((kinds_after done sane h.market).1.mpr done.records.2.2).2.2.2
  subst here
  obtain ⟨gains, other, o, b, f⟩ := filled done sane
  have market : marketAt h.after h.market = marketWith h.m o.m := f.market.2
  have index_ : ∀ s, index (marketAt h.after h.market) s = index (marketAt h.before h.market) s := fun s => by
    rw [market]
    rfl
  have both : ∀ p ∈ [h.loser, h.taker], PortfolioOf h.before h.pid h.dex p := fun p m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact done.records.1
    · rw [List.mem_singleton.mp m]
      exact done.records.2.1
  have pair : [h.loser, h.taker].Nodup := by simp [done.two]
  suffices money : room (marketAt h.before h.market) - dues h.before [h.loser, h.taker] h.market ≤
      room (marketAt h.after h.market) by
    have active : (marketAt h.before h.market).status = STATUS_ACTIVE := done.active.1
    refine ⟨was, by rw [market]; rfl, by rw [market]; rfl, by rw [market]; rfl,
      fun e => absurd (active.symm.trans e) (by decide), fun live => (owes.live was live).booked
      [h.loser, h.taker] pair both (fun p m => (portfolio p).mp (both p m))
      (fun p m => settled done sane ((List.mem_cons.mp m).imp id List.mem_singleton.mp)) (by omega) fun q out => ?_⟩
    have out : q ≠ h.loser ∧ q ≠ h.taker := by simpa using out
    refine ⟨portfolio q, fun isQ => due_legs ?_ index_⟩
    unfold legsIn
    rw [third q out.1 out.2 isQ]
  have sum : dues h.before [h.loser, h.taker] h.market =
      due h.before h.loser h.market + due h.before h.taker h.market := by simp [dues]
  have order : dues h.before [h.loser, h.taker] h.market =
      due h.before h.buyer h.market + due h.before h.seller h.market := by
    rcases (buyer_seller done).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, sum]
    exact Int.add_comm _ _
  have isBuyer : PortfolioOf h.before h.pid h.dex h.buyer ∧ PortfolioOf h.before h.pid h.dex h.seller := by
    rcases (buyer_seller done).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact ⟨done.records.1, done.records.2.1⟩
    · exact ⟨done.records.2.1, done.records.1⟩
  -- the fill starts from the two records, but for the loser's lock, which a booking does not read
  have start : ∀ (p : Pubkey), p = h.loser ∨ p = h.taker → ∀ pool,
      Proofs.Settle.booked (Proofs.TradeEffects.indexOf (bookOf h.m) (h.start b.fee p)) pool
          (asTrader (h.start b.fee p)) =
        Proofs.Settle.booked (Proofs.TradeEffects.indexOf (bookOf h.m) (TradeDone.read h.before p h.market)) pool
          (asTrader (TradeDone.read h.before p h.market)) := by
    intro p one pool
    have loser : TradeDone.read h.before h.loser h.market = h.pos := by simp only [Hit.pos]
    have taker : TradeDone.read h.before h.taker h.market = h.tpos := by simp only [Hit.tpos]
    unfold Hit.start
    rcases one with rfl | rfl
    · rw [ite_eq_left rfl, loser]
      exact lock_unread _ _ _ _
    · rw [ite_eq_right done.two.symm, taker]
  have parties_ : (h.buyer = h.loser ∨ h.buyer = h.taker) ∧ (h.seller = h.loser ∨ h.seller = h.taker) := by
    rcases (buyer_seller done).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact ⟨.inl rfl, .inr rfl⟩
    · exact ⟨.inr rfl, .inl rfl⟩
  obtain ⟨p1, change_⟩ := fill_room f.run
  rw [start _ parties_.1, start _ parties_.2] at change_
  have first := read_due sane isBuyer.1 fits (bookOf h.m) rfl rfl (bookOf h.m).pool
  have second := read_due sane isBuyer.2 fits (bookOf h.m) rfl rfl p1
  have after : room (marketAt h.after h.market) = ((POS_SCALE.toNat * K_SCALE.toNat : Nat) : Int) *
      ((o.m.pool.cash.toNat : Int) - o.m.pool.lent.toNat - o.m.pool.owed.toNat) -
      (((marketAt h.before h.market).remLong.toNat : Int) + (marketAt h.before h.market).remShort.toNat) := by
    rw [market]
    rfl
  have before : room (marketAt h.before h.market) = ((POS_SCALE.toNat * K_SCALE.toNat : Nat) : Int) *
      (((bookOf h.m).pool.cash.toNat : Int) - (bookOf h.m).pool.lent.toNat - (bookOf h.m).pool.owed.toNat) -
      (((marketAt h.before h.market).remLong.toNat : Int) + (marketAt h.before h.market).remShort.toNat) := rfl
  have spread : ∀ S x y z : Int, S * (x - y - z) = S * x - S * y - S * z := fun S x y z => by
    rw [Int.mul_sub, Int.mul_sub]
  rw [after, before, order, change_, spread _ _ (Proofs.Settle.booked _ _ _)]
  omega

end Percolator.Core.Proofs.TakeoverDone
