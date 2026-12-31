import Percolator.Core.Proofs.AfterWorks
import Percolator.Core.Proofs.TradeRoom
import Percolator.Core.Proofs.TradeAccepted
import Percolator.Core.Proofs.TradeCalls

/-!
# A trade that passes is done, for Op 11 and Op 23

`after_passes`: if the first pass has succeeded and the fills are `TradeCalls.Passes`, then everything after the call
succeeds. An operation adds only `step` and `well`: what it checks of a fill itself.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSucceeds

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Impl.TradeRecords (Filled St)
open Percolator.Core.Proofs.TradeAccepted (Means Trades fillsOf offer_is fine_ok purse_ok)
open Percolator.Core.Proofs.TradeAfter (answerAt map_zipIdx)
open Percolator.Core.Proofs.TradeBatch (Offer)
open Percolator.Core.Proofs.TradeBefore (before_ok)
open Percolator.Core.Proofs.TradeCalls (Passes)
open Percolator.Core.Proofs.TradeChain (FromChain market_ok)
open Percolator.Core.Proofs.TradeDone (offerOf purseOf otherCredit)
open Percolator.Core.Proofs.TradeFirstPass (flags_nat)
open Percolator.Core.Proofs.TradeFolds (Trade idAt)
open Percolator.Core.Proofs.TradeRows (held)
open Percolator.Core.Proofs.TradeSide (Passed Side tradedKeys)
open Percolator.Core.Proofs.TradeSums (resultOf)
open Percolator.Core.Proofs.AfterWorks (offerFor tradedOf after_works)
open Percolator.Core.Proofs.PassWorks (Named Fits)

/-- A record with the number of a passed market names that market. -/
theorem named_of {c : Chain} {pid dex p : Pubkey} {rest : List TrailEntry} {must : Nat → Bool}
    (side : Side c pid dex p rest must) {e : TrailEntry} (he : e ∈ rest) :
    Named (c.acctOrEmpty p).data (idAt e) e.key := fun j lt used is => by
  obtain ⟨e', he', id, key⟩ := side.all j lt used
  have same : e' = e := PortfolioBooked.same_of_map side.passed.ids e' he' e he (id.symm.trans is)
  rw [key, same]

variable {n : Nat} {len : UInt64} {la : Nat} {L A o : Type} {h : Trade n len la L A Unit o} {dx a b : Fin n}
  {both : Bool} {Good : UInt64 → L → A → Impl.TradeRecords.Market → Position → Position → Filled → Prop}
  {offer : UInt64 → L → A → Impl.TradeRecords.Market → Position → Position → Offer} {fill : L → A → Pubkey → Fill}

/-- What the first pass has shown of both portfolios. -/
theorem sides_of {c : Chain} {pid dex p q : Pubkey} (sane : Sane c pid dex)
    (records : PortfolioOf c pid dex p ∧ PortfolioOf c pid dex q) (t : Trades h dx a b both Good offer)
    {x : Query.Inputs (Fin n)} (chain : FromChain c x) (pidIs : x.pid = pid)
    (keys : x.key dx = dex ∧ x.key a = p ∧ x.key b = q)
    {asked : OfferCall.Asked Impl.TradeRecords.Read St} (before : h.before x c.slot = .ok asked)
    (caps : asked.read.capT = (portfolioAt c p).capital ∧ asked.read.capM = (portfolioAt c q).capital) :
    Side c pid dex p x.rest (fun i => !h.traded x i) ∧ Side c pid dex q x.rest fun i => !h.traded x i || both := by
  have ata : x.acct a = c.acctOrEmpty p := by rw [chain.acct, keys.2.1]
  have atb : x.acct b = c.acctOrEmpty q := by rw [chain.acct, keys.2.2]
  have goodA := TradeBridge.good_of sane records.1
  have goodB := TradeBridge.good_of sane records.2
  have checked := before_ok t.look t.all (ata ▸ goodA) (atb ▸ goodB) before
  have each := fun e he => market_ok t.markets chain he (checked.admitted e he)
  have passed : Passed c pid dex x.rest := by
    refine ⟨chain.rest, fun e he => ?_, (chain.apart fun e he => (each e he).1).1, checked.nodup⟩
    have := (each e he).2.2
    rwa [pidIs, keys.1] at this
  exact ⟨⟨sane, records.1, passed, ata ▸ checked.first, fun z hz => ata ▸ caps.1 ▸ checked.walked.first z hz⟩,
    ⟨sane, records.2, passed, atb ▸ checked.second, fun z hz => atb ▸ caps.2 ▸ checked.walked.second z hz⟩⟩

/-- **Everything after the call succeeds.** `x` is what the program read before the call, `y` what it reads after it. -/
theorem after_passes {c : Chain} {pid dex p q vault : Pubkey} {maker : Bool} (sane : Sane c pid dex)
    (backed : VaultCovers c pid dex vault) (t : Trades h dx a b both Good offer) (means : Means Good offer p q fill)
    (step : ∀ s g l r w x y v, Good s.slot l r w x y v → Fits s [v] → ∃ z, (h.perAnswer.step s g l r w x y).eval =
        .ok z)
    {x y : Query.Inputs (Fin n)} (chain : FromChain c x) (pidIs : x.pid = pid)
    (keys : x.key dx = dex ∧ x.key a = p ∧ x.key b = q)
    {asked : OfferCall.Asked Impl.TradeRecords.Read St} (before : h.before x c.slot = .ok asked)
    (caps : asked.read.capT = (portfolioAt c p).capital ∧ asked.read.capM = (portfolioAt c q).capital)
    (passes : Passes c pid dex p q (fillsOf h fill x y) maker)
    (eight : EightPlaces c p ((fillsOf h fill x y).map (·.market)) ∧
      EightPlaces c q ((fillsOf h fill x y).map (·.market)))
    (well : ∀ z ∈ (tradedOf h x).zipIdx, ∀ v,
      (offerFor h (offer c.slot) x y (x.acct a).data (x.acct b).data z).run.eval = .ok (resultOf v) →
      ((resultOf v).credit (offerFor h (offer c.slot) x y (x.acct a).data (x.acct b).data z) v.a).eval = .ok v.creditA →
      ((resultOf v).credit (offerFor h (offer c.slot) x y (x.acct a).data (x.acct b).data z) v.b).eval = .ok v.creditB →
      Good c.slot (h.legOf x z.1.2) (answerAt h y z.2) (Impl.TradeRecords.market.eval z.1.1.acct.data)
        (held (x.acct a).data (idAt z.1.1)) (held (x.acct b).data (idAt z.1.1)) v) :
    ∃ out, h.after x y asked () = .ok out := by
  have ata : x.acct a = c.acctOrEmpty p := by rw [chain.acct, keys.2.1]
  have atb : x.acct b = c.acctOrEmpty q := by rw [chain.acct, keys.2.2]
  have goodA := TradeBridge.good_of sane passes.records.1
  have goodB := TradeBridge.good_of sane passes.records.2
  have checked := before_ok t.look t.all (ata ▸ goodA) (atb ▸ goodB) before
  obtain ⟨sa, sb⟩ := sides_of sane passes.records t chain pidIs keys before caps
  have passed := sa.passed
  generalize hf : fillsOf h fill x y = fills at passes eight
  have names : fills.map (·.market) = tradedKeys x.rest (h.traded x) := by
    rw [← hf, fillsOf, List.map_map, tradedKeys, ← map_zipIdx (fun z : TrailEntry × Nat => z.1.key) _ 0]
    exact List.map_congr_left fun _ _ => means.market ..
  have member : ∀ z ∈ tradedOf h x, z.1 ∈ x.rest := fun z hz =>
    List.fst_mem_of_mem_zipIdx (List.mem_filter.mp hz).1
  let d : Deal := ⟨c, c, pid, dex, p, q, fills⟩
  have offers : (tradedOf h x).zipIdx.map (offerFor h (offer c.slot) x y (x.acct a).data (x.acct b).data) =
      fills.map (offerOf d) := by
    rw [← hf, fillsOf, List.map_map, ata, atb]
    exact List.map_congr_left fun z hz =>
      offer_is (d := d) means sa sb (member _ (List.fst_mem_of_mem_zipIdx hz)) _ _
  have walked := checked.walked
  have atSlot : asked.state.slot = c.slot := by rw [walked.state]
  rw [ata, atb] at walked
  have counts := (congrArg UInt64.toNat (walked.counts false false rfl)).trans (flags_nat ..)
  rw [Bool.false_or, Bool.false_or] at counts
  have credT : asked.state.credT.toNat = 0 + _ := walked.credT
  have credM : asked.state.credM.toNat = 0 + _ := walked.credM
  rw [sa.credit, ← names, Nat.zero_add] at credT
  rw [sb.credit, ← names, Nat.zero_add] at credM
  obtain ⟨otherA, otherB, r, isA, isB, run⟩ := passes.calculation
  have eqA : otherA = asked.state.credT := UInt64.toNat_inj.mp (by
    have := asked.state.credT.toNat_lt
    omega)
  have eqB : otherB = asked.state.credM := UInt64.toNat_inj.mp (by
    have := asked.state.credM.toNat_lt
    omega)
  have entries : ((tradedOf h x).map (·.1)).map (·.key) = fills.map (·.market) := by
    rw [names, List.map_map]
    rfl
  have once : (((tradedOf h x).map (·.1)).map (·.key)).Nodup := entries ▸ passes.apart
  have ids : ∀ e ∈ (tradedOf h x).map (·.1), idAt e = (marketAt c e.key).marketId := fun e he => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp he
    exact passed.id_eq (member z hz)
  have roomA := TradeRoom.room_of sane passes.records.1 once ids (entries ▸ eight.1)
  have roomB := TradeRoom.room_of sane passes.records.2 once ids (entries ▸ eight.2)
  rw [List.map_map] at roomA roomB
  have money := TradeCalls.room sane backed passes.records.1 passes.records.1 passes.records.2 passes.two
    (fun f hf => (passes.markets f hf).1) passes.apart
  refine after_works (p := purseOf c p) (q := purseOf c q) t.trade t.atEnd t.runs step (ata ▸ goodA) (atb ▸ goodB)
    checked.nodup checked.few ?_ ?_ ⟨?_, ?_⟩ ?_ ?_ ?_ counts (atSlot.symm ▸ well) ?_ ⟨r, ?_⟩
  · rw [ata, atb, atSlot]
    exact fun e he => fine_ok (d := d) sane means passes.records passes.two sa sb he
  · rw [ata, atb]
    exact fun e he => ⟨named_of sa he, named_of sb he⟩
  · rw [ata]
    exact roomA
  · rw [atb]
    exact roomB
  · rw [ata, caps.1]
    exact purse_ok sane passes.records.1
  · rw [atb, caps.2]
    exact purse_ok sane passes.records.2
  · rw [walked.state]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [atSlot, offers, List.map_map]
    change (fills.map fun f => (f.m c).realizedPool.toNat + (f.m c).crossMarginBuffer.toNat +
      (f.m c).rewardAccrued.toNat).sum + (portfolioAt c p).capital.toNat + (portfolioAt c p).totalLockedMm.toNat +
      (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat < _
    omega
  · rw [atSlot, offers, sa.young names, sb.young names, Bool.not_not, Bool.not_not, ← eqA, ← eqB]
    exact run

end Percolator.Core.Proofs.TradeSucceeds

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeSucceeds."
