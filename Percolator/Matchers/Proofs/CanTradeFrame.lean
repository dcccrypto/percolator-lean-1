import Percolator.Core.Audit.TradeWords

/-!
# `CanTrade` reads the two portfolios, the markets of the trades and of their positions, and the slot
-/
set_option autoImplicit false

namespace Percolator.Matchers.Proofs
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText

/-- Two chains that hold the same in these accounts allow the same trades. -/
theorem canTrade_frame {c c' : Chain} {a b : Pubkey} {fills : List Fill} (slot : c'.slot = c.slot)
    (traders : ∀ p ∈ [a, b], c'.acctOrEmpty p = c.acctOrEmpty p)
    (markets : ∀ f ∈ fills, c'.acctOrEmpty f.market = c.acctOrEmpty f.market)
    (legs : ∀ p ∈ [a, b], ∀ l ∈ positions c p, c'.acctOrEmpty l.market = c.acctOrEmpty l.market)
    (parties : ∀ f ∈ fills, f.buyer ∈ [a, b] ∧ f.seller ∈ [a, b]) (can : CanTrade c a b fills) :
    CanTrade c' a b fills := by
  have pos : ∀ p ∈ [a, b], positions c' p = positions c p := fun p mem => by
    unfold positions
    rw [traders p mem]
  have held : ∀ p ∈ [a, b], portfolioAt c' p = portfolioAt c p := fun p mem => by
    unfold portfolioAt
    rw [traders p mem]
  have money : ∀ p ∈ [a, b], cash c' p = cash c p := fun p mem => by
    unfold TradeText.cash
    rw [held p mem]
  have legsAt : ∀ p ∈ [a, b], ∀ k, legsIn c' p k = legsIn c p k := fun p mem k => by
    unfold legsIn
    rw [pos p mem]
  have owed : ∀ p ∈ [a, b], ∀ k, unpaid c' p k = unpaid c p k := fun p mem k => by
    unfold unpaid
    rw [legsAt p mem]
  have market : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k → marketAt c' k = marketAt c k := fun k same => by
    unfold marketAt
    rw [same]
  -- what each trade says is the same
  have each : ∀ f ∈ fills, f.m c' = f.m c ∧ (f.Fits c' ↔ f.Fits c) ∧ f.priceDiff c' = f.priceDiff c ∧
      (f.Outside c' ↔ f.Outside c) ∧ ∀ p ∈ [a, b], f.adds c' p = f.adds c p ∧ f.fee c' p = f.fee c p ∧
        f.cost c' p = f.cost c p ∧ f.sizeAfter c' p = f.sizeAfter c p ∧ f.gain c' p = f.gain c p ∧
        f.loss c' p = f.loss c p ∧ f.debt c' p = f.debt c p := by
    intro f mem
    obtain ⟨buyer, seller⟩ := parties f mem
    have hm : f.m c' = f.m c := market _ (markets f mem)
    have at_ : ∀ p ∈ [a, b], position c' p f.market = position c p f.market := fun p listed => by
      unfold position
      rw [legsAt p listed, market _ (markets f mem)]
    have mark : f.mark c' = f.mark c := by simp only [Fill.mark, hm]
    have far : f.far c' = f.far c := by simp only [Fill.far, mark]
    have close : f.bothClose c' = f.bothClose c := by simp only [Fill.bothClose, at_ _ buyer, at_ _ seller]
    have over : f.handedOver c' = f.handedOver c := by
      simp only [Fill.handedOver, close, at_ _ buyer, at_ _ seller]
    have opened : f.bothOpen c' = f.bothOpen c := by simp only [Fill.bothOpen, close, over]
    have adds : ∀ p, f.adds c' p = f.adds c p := fun p => by
      simp only [Fill.adds, opened, over, close, at_ _ seller]
    have fee : ∀ p, f.fee c' p = f.fee c p := fun p => by simp only [Fill.fee, adds, mark, hm]
    have diff : f.priceDiff c' = f.priceDiff c := by simp only [Fill.priceDiff, far, mark]
    have cost : ∀ p, f.cost c' p = f.cost c p := fun p => by simp only [Fill.cost, diff, fee]
    have result : ∀ p ∈ [a, b], f.result c' p = f.result c p := fun p listed => by
      simp only [Fill.result, hm, legsAt _ listed, legsAt _ buyer, owed _ buyer]
    have gain : ∀ p ∈ [a, b], f.gain c' p = f.gain c p := fun p listed => by
      simp only [Fill.gain, owed _ listed, result _ listed]
    have loss : ∀ p ∈ [a, b], f.loss c' p = f.loss c p := fun p listed => by
      simp only [Fill.loss, owed _ listed, result _ listed]
    refine ⟨hm, ?_, diff, ?_, fun p listed => ⟨adds p, fee p, cost p, ?_, gain p listed, loss p listed, ?_⟩⟩
    · simp only [Fill.Fits, Young, hm, mark, far, close, opened, at_ _ buyer, at_ _ seller, slot]
    · simp only [Fill.Outside, hm, mark, far]
    · simp only [Fill.sizeAfter, at_ _ listed]
    · simp only [Fill.debt, loss _ listed, legsAt _ listed]
  have ma : a ∈ [a, b] := List.mem_cons_self
  have mb : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨fits, whole, counts, both⟩ := can
  refine ⟨fun f mem => (each f mem).2.1.mpr (fits f mem), ?_, fun f mem => ?_, fun p listed => ?_⟩
  · rw [money a ma, money b mb]
    refine Int.lt_of_le_of_lt (Int.le_of_eq ?_) whole
    refine congrArg (fun l : List Int => cash c a + cash c b + l.sum) (List.map_congr_left fun f mem => ?_)
    obtain ⟨hm, -, diff, -, rest⟩ := each f mem
    obtain ⟨buyer, seller⟩ := parties f mem
    rw [hm, diff, (rest _ buyer).2.1, (rest _ seller).2.1]
  · rw [(each f mem).1]
    exact counts f mem
  obtain ⟨⟨fresh, pays⟩, affords, places⟩ := both p listed
  have same : ∀ {α : Type} (g g' : Fill → α), (∀ f ∈ fills, g f = g' f) → fills.map g = fills.map g' :=
    fun _ _ h => List.map_congr_left h
  have costs := same (·.cost c' p) (·.cost c p) fun f mem => ((each f mem).2.2.2.2 p listed).2.2.1
  have debts := same (·.debt c' p) (·.debt c p) fun f mem => ((each f mem).2.2.2.2 p listed).2.2.2.2.2.2
  have losses := same (·.loss c' p) (·.loss c p) fun f mem => ((each f mem).2.2.2.2 p listed).2.2.2.2.2.1
  have needs : NeedsInitial c' p fills ↔ NeedsInitial c p fills := by
    refine exists_congr fun f => and_congr_right fun mem => ?_
    obtain ⟨-, -, -, outside, rest⟩ := each f mem
    rw [(rest p listed).1, (rest p listed).2.2.1, outside]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro l there outside
    rw [pos p listed] at there
    have := fresh l there outside
    dsimp only at this ⊢
    rw [market _ (legs p listed l there), held p listed]
    exact this
  · rw [debts, held p listed]
    exact pays
  · intro asked
    dsimp only at asked ⊢
    rw [costs, needs] at asked
    have told := affords asked
    dsimp only at told
    obtain ⟨priced, locked, initial, maintenance⟩ := told
    have others : ((positions c p).filter (·.market ∉ fills.map (·.market))).map
          (fun l => share (marketAt c' l.market) l.posPnl.toNat (marketAt c' l.market).totalPosPnl.toNat) =
        ((positions c p).filter (·.market ∉ fills.map (·.market))).map
          (fun l => share (marketAt c l.market) l.posPnl.toNat (marketAt c l.market).totalPosPnl.toNat) :=
      List.map_congr_left fun l mem => by rw [market _ (legs p listed l (List.mem_filter.mp mem).1)]
    have margins : ((positions c p).filter (·.market ∉ fills.map (·.market))).map
          (fun l => im l (marketAt c' l.market)) =
        ((positions c p).filter (·.market ∉ fills.map (·.market))).map (fun l => im l (marketAt c l.market)) :=
      List.map_congr_left fun l mem => by rw [market _ (legs p listed l (List.mem_filter.mp mem).1)]
    have new : ∀ bps : Rec.Market → UInt64,
        fills.map (fun f => marginOf (f.m c') (f.sizeAfter c' p) (bps (f.m c'))) =
          fills.map (fun f => marginOf (f.m c) (f.sizeAfter c p) (bps (f.m c))) := fun bps =>
      same _ _ fun f mem => by rw [(each f mem).1, ((each f mem).2.2.2.2 p listed).2.2.2.1]
    have traded : fills.map (fun f => share (f.m c') (f.gain c' p) ((f.m c').totalPosPnl.toNat -
          unpaid c' a f.market - unpaid c' b f.market + f.gain c' a + f.gain c' b).toNat) =
        fills.map (fun f => share (f.m c) (f.gain c p) ((f.m c).totalPosPnl.toNat - unpaid c a f.market -
          unpaid c b f.market + f.gain c a + f.gain c b).toNat) :=
      same _ _ fun f mem => by
        obtain ⟨hm, -, -, -, rest⟩ := each f mem
        rw [hm, (rest p listed).2.2.2.2.1, (rest a ma).2.2.2.2.1, (rest b mb).2.2.2.2.1, owed a ma, owed b mb]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l there side
      rw [pos p listed] at there
      have := priced l there side
      dsimp only at this ⊢
      unfold Young at this ⊢
      rw [market _ (legs p listed l there), slot]
      exact this
    · rw [pos p listed]
      exact locked
    · intro needed
      rw [needs] at needed
      rw [pos p listed, costs, losses, others, margins, new, traded, show cash c' p = cash c p from money p listed]
      exact initial needed
    · rw [pos p listed, costs, losses, new, held p listed]
      exact maintenance
  · rw [pos p listed]
    exact places

end Percolator.Matchers.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Matchers.Proofs."
