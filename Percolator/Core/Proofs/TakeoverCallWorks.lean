import Percolator.Core.Proofs.TakeoverCalls
import Percolator.Core.Proofs.TakeoverSucceeds
import Percolator.Core.Proofs.TakeoverAlways

/-!
# Nobody is blocked: sentence 2 of the takeover, over the compiled program

`works`: a call that is allowed, by a taker who has the money, succeeds.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverCalls

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open Percolator.Core.Impl.TakeoverProgram
open Percolator.Core.Proofs.TakeoverRan (inp)

/-! ### What is asked for -/

theorem passed_keys (r : Call) :
    (inp r.c r.metas r.sg r.ix r.pid r.enough).rest.map (·.key) = r.markets.map (·.key) := by
  rw [rest_map (·.key) (·.key) (fun _ => rfl) r.enough]
  change _ = ((r.metas.drop 4).map _).map _
  rw [List.map_map]
  rfl

/-- What the page calls `asked` is what the program trades. -/
theorem asked_is (r : Call) (size : r.ix.size = 1 + 8 * r.markets.length) :
    r.asked = ((inp r.c r.metas r.sg r.ix r.pid r.enough).rest.zipIdx.filter fun a =>
      call.traded (inp r.c r.metas r.sg r.ix r.pid r.enough) a.2).map fun a =>
        (a.1.key, call.legOf (inp r.c r.metas r.sg r.ix r.pid r.enough) a.2) := by
  have keys := passed_keys r
  have ixIs : (inp r.c r.metas r.sg r.ix r.pid r.enough).ix = r.ix := rfl
  generalize inp r.c r.metas r.sg r.ix r.pid r.enough = x at *
  have len : r.markets.length = x.rest.length := by
    have := congrArg List.length keys
    rw [List.length_map, List.length_map] at this
    exact this.symm
  have l : ∀ {α : Type} (key : α → Pubkey) (l : List α),
      l.zipIdx.map (fun (m, k) => (key m, byteArrayReadU64 r.ix (1 + 8 * k))) =
        (l.map key).zipIdx.map fun (m, k) => (m, byteArrayReadU64 r.ix (1 + 8 * k)) := fun key l => by
    rw [List.zipIdx_map, List.map_map]
    rfl
  have listed : r.markets.zipIdx.map (fun (m, k) => (m.key, byteArrayReadU64 r.ix (1 + 8 * k))) =
      x.rest.zipIdx.map fun a => (a.1.key, call.legOf x a.2) := by
    rw [l (·.key) r.markets, ← keys, ← l (·.key) x.rest]
    refine List.map_congr_left fun a mem => ?_
    dsimp only
    rw [leg_is (x := x) (n := x.rest.length) (by rw [ixIs, size, len]) (List.mem_zipIdx' mem).1, ixIs]
  unfold Call.asked
  rw [listed, List.filter_map]
  refine congrArg (List.map _) (List.filter_congr fun a _ => ?_)
  change decide (call.legOf x a.2 ≠ 0) = (call.legOf x a.2 != 0)
  rw [Bool.eq_iff_iff, decide_eq_true_eq, bne_iff_ne]

/-- An allowed call names one of the passed markets, and two different portfolios. -/
theorem named (r : Call) (a : r.TheseAccounts) (one : r.asked.length = 1) :
    MarketOf r.c r.pid r.dex.key r.hit.market ∧ r.hit.loser ≠ r.hit.taker := by
  obtain ⟨-, -, two, -, -, -, -, -, -, all, -⟩ := a
  refine ⟨?_, two⟩
  obtain ⟨x, e⟩ := List.length_eq_one_iff.mp one
  have m : r.hit.market = x.1 := by
    unfold Call.hit
    rw [e]
    rfl
  have mem : x ∈ r.asked := by
    rw [e]
    exact List.mem_singleton_self _
  unfold Call.asked at mem
  obtain ⟨⟨k, i⟩, hk, rfl⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
  rw [m]
  exact all _ (List.mem_map.mpr ⟨k, List.fst_mem_of_mem_zipIdx hk, rfl⟩)

/-- In a call as sentence 2 describes it, the calculation accepts. -/
theorem accepts (r : Call) (vault : Pubkey) (sane : Sane r.c r.pid r.dex.key)
    (covers : VaultCovers r.c r.pid r.dex.key vault) (a : r.Allowed) (t : r.TakerIsReady)
    (legs : r.hit.m.activeLegs.toNat < 2 ^ 63) {gains other : UInt64}
    (gainsAre : gains.toNat = min (r.hit.gains r.hit.loser) (2 ^ 64 - 1)) :
    ∃ x, (Impl.Takeover.takeOver (TradeDone.termsOf r.hit.m) r.hit.m.liqFeeBps r.hit.asks gains true other
      (TradeDone.bookOf r.hit.m) (TradeDone.read r.c r.hit.loser r.hit.market)
      (TradeDone.read r.c r.hit.taker r.hit.market)
      (TradeDone.purseOf r.c r.hit.loser) (TradeDone.purseOf r.c r.hit.taker)).eval = .ok x := by
  obtain ⟨isM, two⟩ := named r a.1 a.2.2.1
  obtain ⟨⟨-, -, -, -, -, -, -, is1, is2, -⟩, -, -, -, -, up1, up2, -, young, -, can, contract, -, rule⟩ := a
  exact TakeoverDone.neverRefused (h := r.hit) sane covers two is1 is2 isM up1 young.1 up2 can.1 can.2.1 can.2.2
    contract rule ⟨t.1, t.2.2.1, t.2.2.2⟩ legs gainsAre

attribute [local irreducible] portfolioAt marketAt TakeoverText.positionAt TradeDone.read TradeDone.purseOf

theorem holds_one {c : Chain} {p k : Pubkey} (some : (TakeoverText.positionAt c p k).side ≠ SIDE_FLAT) :
    ∃ l ∈ positions c p, l.market = k := by
  unfold TakeoverText.positionAt TradeText.legsIn at some
  cases h : (positions c p).filter fun l => l.market = k with
  | nil =>
    rw [h] at some
    exact absurd rfl some
  | cons l rest =>
    have mem : l ∈ (positions c p).filter fun l => l.market = k := by
      rw [h]
      exact List.mem_cons_self
    obtain ⟨at_, key⟩ := List.mem_filter.mp mem
    exact ⟨l, at_, of_decide_eq_true key⟩

/-- **2. Nobody is blocked.** -/
theorem works : Works := by
  intro r vault sane covers distinct allowed ready legs
  have runs := @accepts r vault sane covers allowed ready legs
  have asked := asked_is r allowed.2.1
  have keys := passed_keys r
  obtain ⟨⟨-, few, two, wl, wt, wm, dex, loser, taker, markets, rising, passed⟩, size, one, signed, owner, up1, up2,
    active, young, priced, can, -⟩ := allowed
  obtain ⟨⟨e, i⟩, only⟩ : ∃ a, (inp r.c r.metas r.sg r.ix r.pid r.enough).rest.zipIdx.filter
      (fun a => call.traded (inp r.c r.metas r.sg r.ix r.pid r.enough) a.2) = [a] := by
    rw [asked, List.length_map] at one
    exact List.length_eq_one_iff.mp one
  rw [only] at asked
  have market : r.hit.market = e.key := by
    unfold Call.hit
    rw [asked]
    rfl
  have asks : r.hit.asks = call.legOf (inp r.c r.metas r.sg r.ix r.pid r.enough) i := by
    unfold Call.hit
    rw [asked]
    rfl
  have len : (inp r.c r.metas r.sg r.ix r.pid r.enough).rest.length = r.markets.length := by
    have := congrArg List.length keys
    rwa [List.length_map, List.length_map] at this
  -- a passed entry is one of the page's markets
  have entry_ : ∀ f ∈ (inp r.c r.metas r.sg r.ix r.pid r.enough).rest, MarketOf r.c r.pid r.dex.key f.key ∧
      f.writable = true := by
    intro f mem
    have both : (inp r.c r.metas r.sg r.ix r.pid r.enough).rest.map (fun f => (f.key, f.writable)) =
        (r.metas.drop 4).map fun m => (m.key, metaIsWritable r.metas m.key) := rest_map _ _ (fun _ => rfl) r.enough
    have : (f.key, f.writable) ∈ (r.metas.drop 4).map fun m => (m.key, metaIsWritable r.metas m.key) :=
      both ▸ List.mem_map_of_mem mem
    obtain ⟨t, at_, is⟩ := List.mem_map.mp this
    obtain ⟨key, writable⟩ := Prod.mk.inj is
    have mine := List.mem_map_of_mem (f := fun t => r.accountAt t Rec.Market.readBytes) at_
    rw [← key, ← writable]
    exact ⟨markets _ (List.mem_map_of_mem mine), wm _ mine⟩
  have R : TakeoverRan.Ready r.c r.metas r.ix r.pid vault (inp r.c r.metas r.sg r.ix r.pid r.enough) e i := {
    sane, covers, distinct, dex, two, loser, taker, upToDate := ⟨up1, up2⟩
    writable := ⟨wl, wt⟩
    signed := decide_eq_true signed
    owner := by
      unfold portfolioAt
      exact owner
    few := len ▸ few
    data := len ▸ size
    markets := entry_
    rising := by
      have same : (inp r.c r.metas r.sg r.ix r.pid r.enough).rest.map (fun f => (marketAt r.c f.key).marketId.toNat) =
          r.markets.map (·.before.marketId.toNat) := by
        rw [rest_map _ (fun m => (marketAt r.c m.key).marketId.toNat) (fun _ => rfl) r.enough]
        change _ = ((r.metas.drop 4).map _).map _
        rw [List.map_map]
        refine List.map_congr_left fun t _ => ?_
        unfold marketAt
        rfl
      rw [same]
      exact rising
    passed := fun p mem l at_ => by
      have := passed p mem l at_
      rw [← keys] at this
      obtain ⟨f, at_, key⟩ := List.mem_map.mp this
      exact ⟨f, at_, key⟩
    asked := only }
  obtain ⟨b, before⟩ := TakeoverRan.before_works r.enough R
  have activeE : (marketAt r.c r.hit.market).status = STATUS_ACTIVE := active
  have youngE : Young r.c (marketAt r.c r.hit.market) := young
  obtain ⟨l, held, key⟩ := holds_one can.1
  rw [market] at activeE youngE
  obtain ⟨out, after⟩ := TakeoverRan.after_works r.enough r.fits R activeE youngE priced
    ⟨l, held, key.trans market⟩ ready.2.1 (fun gains other is => by
      have ok : ∃ x, (Impl.Takeover.takeOver (TradeDone.termsOf (marketAt r.c r.hit.market))
          (marketAt r.c r.hit.market).liqFeeBps r.hit.asks gains true other
          (TradeDone.bookOf (marketAt r.c r.hit.market)) (TradeDone.read r.c r.loser.key r.hit.market)
          (TradeDone.read r.c r.taker.key r.hit.market) (TradeDone.purseOf r.c r.loser.key)
          (TradeDone.purseOf r.c r.taker.key)).eval = .ok x := runs is
      rw [market, asks] at ok
      exact ok) before
  refine CheckedCall.call_ok Impl.TakeoverProgram.works r (r.at_start Percolator.Core.routes_takeover) ?_ r.opcode.1
    before after
  exact (List.Nodup.sublist ((List.take_sublist 4 r.metas).map _) distinct)

/-- Every sentence of the page. -/
theorem promises : Promises :=
  ⟨onlyIf, works, takesWhatIsNeeded, everyPieceHelps, noTinyPieces, theFee, piecesCostNoMore, piecesTakeNoMore,
    onlyThisPositionMoves, marketStays, othersKeepTheirs, takerCanCarryIt, onlyTheseAccounts⟩

end Percolator.Core.Proofs.TakeoverCalls

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TakeoverCalls."
