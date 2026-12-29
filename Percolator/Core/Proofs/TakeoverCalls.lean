import Percolator.Core.Audit.Takeover
import Percolator.Core.Proofs.TakeoverDirect
import Percolator.Core.Proofs.TakeoverAllowed
import Percolator.Core.Proofs.TakeoverKept
import Percolator.Core.Proofs.TakeoverPieces
import Percolator.Core.Proofs.TakeoverSigned
import Percolator.Core.Proofs.TakeoverTable
import Percolator.Core.Proofs.TakeoverTaker
import Percolator.Core.Proofs.Program

/-!
# The sentences of the takeover, over the compiled program

A call that succeeded is a `TakeoverDone.Done` (`does`), and the sentences 1 and 3 to 12 of `Audit/Takeover.lean`
follow from that and from what the program checked on the accounts.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverCalls

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open Percolator.Core.Impl.TakeoverProgram
open Percolator.Core.Proofs.TakeoverRan (inp)

/-! ### What the program read -/

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- What holds for the passed entries holds for the accounts after the first four. -/
theorem rest_map {β : Type} (f : TrailEntry → β) (g : TxAccMeta → β)
    (same : ∀ j : Fin ms.length, f (trailingEntry c ms sg j) = g ms[j]) (count : 4 ≤ ms.length) :
    (inp c ms sg ix pid count).rest.map f = (ms.drop 4).map g := by
  change (((List.finRange ms.length).drop 4).map (trailingEntry c ms sg)).map f = _
  have all : ms = (List.finRange ms.length).map fun j => ms[j] := by apply List.ext_getElem <;> simp
  conv => rhs; rw [all]
  rw [List.map_map, ← List.map_drop, List.map_map]
  exact List.map_congr_left fun j _ => same j

/-- What `before` checks of the accounts, beyond `TakeoverRan.Before`. -/
structure Admitted (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (pid dex loser taker owner : Pubkey) :
    Prop where
  dexOf : DexOf c pid dex
  writableL : metaIsWritable ms loser = true
  writableT : metaIsWritable ms taker = true
  writable : ∀ m ∈ ms.drop 4, metaIsWritable ms m.key = true
  signed : owner ∈ sg
  owner : (portfolioAt c taker).owner = owner

theorem admitted (bounds : AgaveTxBounds c ms sg ix) (count : 4 ≤ ms.length) {b : OfferCall.Asked Read St}
    (did : call.before (inp c ms sg ix pid count) c.slot = .ok b) :
    Admitted c ms sg pid ((inp c ms sg ix pid count).key 0) ((inp c ms sg ix pid count).key 1)
      ((inp c ms sg ix pid count).key 2) ((inp c ms sg ix pid count).key 3) := by
  obtain ⟨a, pre, admits, -⟩ := (Join.before_iff call _ _ _).mp did
  unfold OfferCall.Rep.preEval at pre
  split at pre
  · cases pre
  split at pre
  · cases pre
  obtain ⟨specs, -, read⟩ := (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ _ _).mp pre
  have portfolios := TakeoverRan.read_eval count read
  dsimp only at portfolios
  obtain ⟨signed, -, -, ownerT, -⟩ := portfolios
  have dex_ := specs (0, Impl.TradeRecords.dexSpec) (by simp [call, reads])
  have loser := specs (1, Impl.TradeRecords.portfolioSpec) (by simp [call, reads])
  have taker := specs (2, Impl.TradeRecords.portfolioSpec) (by simp [call, reads])
  refine ⟨?_, loser.writable rfl, taker.writable rfl, fun m mem => ?_, ?_, ?_⟩
  · have owner : (c.acctOrEmpty ((inp c ms sg ix pid count).key 0)).owner = pid := dex_.owner
    have size : UInt64.ofNat (c.acctOrEmpty ((inp c ms sg ix pid count).key 0)).data.size = Rec.Dex.size :=
      dex_.exactSize _ rfl
    have tag : byteArrayReadU32 (c.acctOrEmpty ((inp c ms sg ix pid count).key 0)).data 0 = Rec.Dex.marker :=
      dex_.tag 0 _ rfl
    have small : (c.acctOrEmpty ((inp c ms sg ix pid count).key 0)).data.size < 2 ^ 64 := by
      have := bounds.2.1 ms[(prefixIndex 4 count 0).val] (List.getElem_mem ..)
      change (c.acctOrEmpty ms[(prefixIndex 4 count 0).val].key).data.size < 2 ^ 64
      omega
    refine ⟨owner, ?_, tag⟩
    rw [← size, UInt64.toNat_ofNat_of_lt' small]
  · have keys : (inp c ms sg ix pid count).rest.map (fun e => (e.key, e.writable)) =
        (ms.drop 4).map fun m => (m.key, metaIsWritable ms m.key) := rest_map _ _ (fun _ => rfl) count
    have : (m.key, metaIsWritable ms m.key) ∈
        (inp c ms sg ix pid count).rest.map fun e => (e.key, e.writable) := by
      rw [keys]
      exact List.mem_map_of_mem mem
    obtain ⟨e, at_, is⟩ := List.mem_map.mp this
    obtain ⟨key, writable⟩ := Prod.mk.inj is
    rw [← writable]
    have ok := admits e at_
    unfold OfferCall.admit at ok
    split at ok
    · cases ok
    obtain ⟨⟨⟩, checked, -⟩ := Join.bind_ok.mp ok
    exact ((VerifiedHandler.AccountSpec.check_eval_ok_iff _ _ _).mp checked).writable rfl
  · have : (inp c ms sg ix pid count).key 3 = ms[3].key := rfl
    rw [this]
    exact of_decide_eq_true signed
  · exact ownerT

/-! ### A call of the page -/

/-- The data has 8 bytes for each passed market, and the program reads them as they stand there. -/
theorem leg_is {x : Query.Inputs (Fin 4)} {n : Nat} (_size : x.ix.size = 1 + 8 * n) {i : Nat} (_lt : i < n) :
    call.legOf x i = byteArrayReadU64 x.ix (1 + 8 * i) := by
  change byteArrayReadU64 (x.ix.extract (1 + i * 8) (1 + i * 8 + 8)) 0 = _
  rw [PortfolioLegs.extract_u64 (t := x.ix) (a := 1 + i * 8) (n := 8) (by omega), Nat.add_zero, Nat.mul_comm]

/-- An account that exists and that the handler did not replace keeps everything, one that it replaced all but the
data. -/
theorem data_only {c c' : Chain} {pid : Pubkey} {out : List (Pubkey × ByteArray)}
    (replied : OfferCall.Replied c c c' pid out) {k : Pubkey} (rich : (c.acctOrEmpty k).lamports ≠ 0) :
    c'.acctOrEmpty k = { c.acctOrEmpty k with data := (c'.acctOrEmpty k).data } := by
  by_cases mine : k ∈ out.map Prod.fst
  · obtain ⟨p, mem, rfl⟩ := List.mem_map.mp mine
    have some_ : ∃ a, c.accts p.1 = some a := by
      cases h : c.accts p.1 with
      | none =>
        refine absurd ?_ rich
        unfold Chain.acctOrEmpty
        rw [h]
      | some a => exact ⟨a, rfl⟩
    obtain ⟨a, is⟩ := some_
    have now := replied.written p mem a is
    unfold Chain.acctOrEmpty
    rw [now, is]
  · rw [replied.others k mine (by omega)]

theorem remove_nothing {old new : Chain}
    (kept : ∀ k a, new.accts k = some a → a.lamports = 0 → SameAcct (new.acctOrEmpty k) (old.acctOrEmpty k)) :
    removeEmptied old new = new := by
  have same : (removeEmptied old new).accts = new.accts := by
    funext k
    unfold removeEmptied
    dsimp only
    cases h : new.accts k with
    | none => rfl
    | some a =>
      refine ite_eq_right fun gone => gone.2 (kept k a h gone.1)
  unfold removeEmptied at same ⊢
  cases new
  dsimp only at same ⊢
  simp only [same]

/-- Everything that a call that happened gives. -/
structure Does (r : Call) : Prop where
  done : TakeoverDone.Done r.hit
  signed : TakeoverDone.Signed r.hit (.ours r.metas r.sg r.ix [])
  accounts : r.TheseAccounts
  size : r.ix.size = 1 + 8 * r.markets.length
  one : r.asked.length = 1
  owner : r.owner.signed ∧ r.taker.before.owner = r.owner.key
  now : r.after = r.committed
  data : ∀ k, (r.c.acctOrEmpty k).lamports ≠ 0 →
    r.after.acctOrEmpty k = { r.c.acctOrEmpty k with data := (r.after.acctOrEmpty k).data }

theorem does (r : Call) (happened : r.Happened) : Does r := by
  obtain ⟨ok, sane⟩ := happened
  have ran_ := r.ran_routed Percolator.Core.routes_takeover ok
  obtain ⟨st, post, same, stack, now, time, calls_, caller, privileges, lens, rent, policy, unlinked, run, done_,
    made⟩ := ran_
  obtain ⟨count, b, out, did, -, after, replied⟩ :=
    Percolator.Core.Impl.TakeoverProgram.ran r.c r.committed r.metas r.sg r.ix
    r.pid
    r.calls st.cpiHandler r.fits (by decide)
    ⟨st, post, rfl, same, stack, now, time, calls_, caller, privileges, lens, rent, policy, unlinked, run, done_,
      made⟩
  have dex : (inp r.c r.metas r.sg r.ix r.pid count).key 0 = r.dex.key := rfl
  have saneHere : Sane r.c r.pid ((inp r.c r.metas r.sg r.ix r.pid count).key 0) := dex ▸ sane
  have B := TakeoverRan.before_facts count r.fits saneHere did
  have A := admitted r.fits count did
  obtain ⟨e, i, asked, done, signed⟩ := TakeoverRan.accepted count r.fits saneHere did after replied
  obtain ⟨at0, asked0, only0, len0⟩ := asked
  generalize hx : inp r.c r.metas r.sg r.ix r.pid count = x at *
  have atI := List.mem_zipIdx' at0
  have lt : i < x.rest.length := atI.1
  have short := B.short
  have keys : x.rest.map (·.key) = r.markets.map (·.key) := by
    rw [← hx, rest_map (·.key) (·.key) (fun _ => rfl) count]
    change _ = ((r.metas.drop 4).map _).map _
    rw [List.map_map]
    rfl
  have len : r.markets.length = x.rest.length := by
    have := congrArg List.length keys
    rw [List.length_map, List.length_map] at this
    exact this.symm
  have size : x.ix.size = 1 + 8 * x.rest.length := by
    have small : x.ix.size < 2 ^ 64 := by
      rw [← hx]
      change r.ix.size < 2 ^ 64
      have := r.fits.2.2
      omega
    have is := congrArg UInt64.toNat (B.len.symm.trans len0)
    have count_ : (UInt64.ofNat x.rest.length).toNat = x.rest.length := UInt64.toNat_ofNat_of_lt' (show
      x.rest.length < 2 ^ 64 by omega)
    rw [UInt64.toNat_ofNat_of_lt' (show x.ix.size < 2 ^ 64 from small), UInt64.toNat_add, UInt64.toNat_mul,
      count_] at is
    have e1 : (1 : UInt64).toNat = 1 := rfl
    have e8 : (8 : UInt64).toNat = 8 := rfl
    rw [e1, e8] at is
    omega
  have ixIs : x.ix = r.ix := by
    rw [← hx]
    rfl
  -- what was asked for
  have legs : ∀ a ∈ x.rest.zipIdx, call.legOf x a.2 = byteArrayReadU64 r.ix (1 + 8 * a.2) := fun a mem => by
    rw [← ixIs]
    exact leg_is size (List.mem_zipIdx' mem).1
  have asks : r.asked = [(e.key, call.legOf x i)] := by
    have listed : r.markets.zipIdx.map (fun (m, k) => (m.key, byteArrayReadU64 r.ix (1 + 8 * k))) =
        x.rest.zipIdx.map fun a => (a.1.key, call.legOf x a.2) := by
      have l : ∀ {α : Type} (key : α → Pubkey) (l : List α),
          l.zipIdx.map (fun (m, k) => (key m, byteArrayReadU64 r.ix (1 + 8 * k))) =
            (l.map key).zipIdx.map fun (m, k) => (m, byteArrayReadU64 r.ix (1 + 8 * k)) := fun key l => by
        rw [List.zipIdx_map, List.map_map]
        rfl
      rw [l (·.key) r.markets, ← keys, ← l (·.key) x.rest]
      exact List.map_congr_left fun a mem => by rw [legs a mem]
    unfold Call.asked
    rw [listed, List.filter_map]
    have only : x.rest.zipIdx.filter ((fun p : Pubkey × UInt64 => decide (p.2 ≠ 0)) ∘
        fun a => (a.1.key, call.legOf x a.2)) = [(e, i)] := by
      refine Eq.trans (List.filter_congr fun a _ => ?_) only0
      change decide (call.legOf x a.2 ≠ 0) = (call.legOf x a.2 != 0)
      rw [Bool.eq_iff_iff, decide_eq_true_eq, bne_iff_ne]
    rw [only]
    rfl
  have dexK : x.key 0 = r.dex.key := by
    rw [← hx]
    rfl
  -- nothing was emptied
  have rich : ∀ k, MarketOf r.c r.pid r.dex.key k ∨ PortfolioOf r.c r.pid r.dex.key k →
      (r.c.acctOrEmpty k).lamports ≠ 0 := fun k h => sane.2.2.2 k (.inr h)
  have kept : ∀ k a, r.committed.accts k = some a → a.lamports = 0 →
      SameAcct (r.committed.acctOrEmpty k) (r.c.acctOrEmpty k) := by
    intro k a get zero
    have acct : r.committed.acctOrEmpty k = a := by
      unfold Chain.acctOrEmpty
      rw [get]
    by_cases mine : k ∈ [e.key, x.key 1, x.key 2]
    · have was : (r.committed.acctOrEmpty k).lamports = (r.c.acctOrEmpty k).lamports ∧
          (r.c.acctOrEmpty k).lamports ≠ 0 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
        obtain ⟨_, _, _, _, _, _, _, -, -, -, account, -, first, second, -⟩ := done.calculation
        rcases mine with h | h | h
        · rw [h]
          exact ⟨account.2.1, rich _ (.inl (dexK ▸ done.records.2.2))⟩
        · rw [h]
          exact ⟨first.account.2.1, rich _ (.inr (dexK ▸ done.records.1))⟩
        · rw [h]
          exact ⟨second.account.2.1, rich _ (.inr (dexK ▸ done.records.2.1))⟩
      rw [acct, zero] at was
      exact absurd was.1.symm was.2
    · rw [TakeoverDone.stranger done (k := k) (fun h => mine (by rw [h]; simp))
        (fun h => mine (by rw [h]; simp)) (fun h => mine (by rw [h]; simp))]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have is : r.after = r.committed := (r.after_eq ok).trans (remove_nothing kept)
  have hit : r.hit = ⟨r.c, r.committed, r.pid, x.key 0, e.key, x.key 1, x.key 2, call.legOf x i⟩ := by
    have dex0 : x.key 0 = r.dex.key := by
      rw [← hx]
      rfl
    have loser : x.key 1 = r.loser.key := by
      rw [← hx]
      rfl
    have taker : x.key 2 = r.taker.key := by
      rw [← hx]
      rfl
    unfold Call.hit
    rw [asks, is, dex0, loser, taker]
    rfl
  have names : r.loser.key = x.key 1 ∧ r.taker.key = x.key 2 ∧ r.owner.key = x.key 3 ∧ r.dex.key = x.key 0 := by
    rw [← hx]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have marketKeys : ∀ k, k ∈ r.markets.map (·.key) ↔ ∃ f ∈ x.rest, f.key = k := fun k => by
    rw [← keys, List.mem_map]
  refine ⟨hit ▸ done, hit ▸ signed, ?_, ?_, ?_, ?_, is, fun k k_ => ?_⟩
  · have acc : r.metas.length = Accounts.count + r.markets.length := by
      change r.metas.length = 4 + ((r.metas.drop 4).map _).length
      rw [List.length_map, List.length_drop]
      omega
    have writableMarkets : ∀ m ∈ r.markets, m.writable := by
      intro m mem
      obtain ⟨t, at_, rfl⟩ := List.mem_map.mp mem
      exact A.writable t at_
    refine ⟨acc, len ▸ short, ?_, ?_, ?_, writableMarkets, ?_, ?_, ?_, fun k mem => ?_, ?_, fun p mem l at_l => ?_⟩
    · rw [names.1, names.2.1]
      exact B.two
    · change metaIsWritable r.metas r.loser.key = true
      rw [names.1]
      exact A.writableL
    · change metaIsWritable r.metas r.taker.key = true
      rw [names.2.1]
      exact A.writableT
    · rw [names.2.2.2]
      exact A.dexOf
    · rw [names.1, names.2.2.2]
      exact B.loser
    · rw [names.2.1, names.2.2.2]
      exact B.taker
    · obtain ⟨f, mf, rfl⟩ := (marketKeys k).mp mem
      rw [names.2.2.2]
      exact B.market f mf
    · have numbers : r.markets.map (·.before.marketId.toNat) = x.rest.map fun f => (call.idOf f).toNat := by
        have one : r.markets.map (·.before.marketId.toNat) =
            (r.markets.map (·.key)).map fun k => (marketAt r.c k).marketId.toNat := by
          rw [List.map_map]
          exact List.map_congr_left fun m mem => by
            obtain ⟨t, -, rfl⟩ := List.mem_map.mp mem
            rfl
        rw [one, ← keys, List.map_map]
        exact List.map_congr_left fun f mf => by
          change (marketAt r.c f.key).marketId.toNat = _
          rw [TakeoverRan.id_is (B.accts f mf)]
      rw [numbers]
      exact List.pairwise_map.mpr (List.pairwise_map.mp B.rising :)
    · refine (marketKeys _).mpr ?_
      have found : ∃ f ∈ x.rest, f.key = l.market ∧ f.acct.data = (r.c.acctOrEmpty l.market).data ∧
          call.idOf f = l.marketId := by
        rcases List.mem_cons.mp mem with h | h
        · rw [h, names.1] at at_l
          exact TakeoverRan.covered_position B.accts B.coveredL at_l
        · rw [List.mem_singleton.mp h, names.2.1] at at_l
          exact TakeoverRan.covered_position B.accts B.coveredT at_l
      obtain ⟨f, mf, key, -⟩ := found
      exact ⟨f, mf, key⟩
  · rw [← ixIs, len]
    exact size
  · rw [asks]
    rfl
  · refine ⟨?_, ?_⟩
    · change r.owner.key ∈ r.sg
      rw [names.2.2.1]
      exact A.signed
    · change (portfolioAt r.c r.taker.key).owner = r.owner.key
      rw [names.2.1, names.2.2.1]
      exact A.owner
  · rw [is]
    exact data_only replied k_

/-! ### The sentences -/

/-- 1. -/
theorem onlyIf : OnlyIf := fun r happened => by
  have d := does r happened
  have n := TakeoverDone.onlyIf d.done happened.2
  have up := d.done.upToDate
  exact ⟨d.accounts, d.size, d.one, d.owner.1, d.owner.2, up.1, up.2, n⟩

/-- A successful takeover leaves the DEX sane. -/
theorem sane_after (r : Call) (happened : r.Happened) : Sane r.after r.pid r.dex.key := by
  have d := does r happened
  exact TakeoverDone.sane_after d.done happened.2 (TakeoverDone.once_after d.done happened.2 d.signed)

/-- 12. -/
theorem onlyTheseAccounts : OnlyTheseAccounts := fun r happened => by
  have d := does r happened
  have sane := happened.2
  have once := TakeoverDone.once_after d.done sane d.signed
  have all := TakeoverDone.onlyTheseAccounts d.done sane once
  have rich : ∀ k, MarketOf r.c r.pid r.dex.key k ∨ PortfolioOf r.c r.pid r.dex.key k →
      (r.c.acctOrEmpty k).lamports ≠ 0 := fun k h => sane.2.2.2 k (.inr h)
  obtain ⟨-, -, -, -, -, -, -, isL, isT, markets, -⟩ := d.accounts
  have only : ∀ (R : Type) (m : TxAccMeta) (read : ByteArray → R),
      MarketOf r.c r.pid r.dex.key m.key ∨ PortfolioOf r.c r.pid r.dex.key m.key →
      TradeDone.SameAccount r.c r.after m.key → (r.accountAt m read).OnlyDataChanges := fun R m read is same =>
    ⟨rich _ is, d.data _ (rich _ is), same.2.2.1⟩
  refine ⟨fun k out => ?_, fun m mem => ?_, ?_, ?_, all.2.2.1, all.2.2.2.1,
    (TakeoverDone.kinds_after d.done sane _).1.mpr d.done.records.2.2, (TakeoverDone.kinds_after d.done sane _).2.1.mpr isL,
    (TakeoverDone.kinds_after d.done sane _).2.1.mpr isT⟩
  · rw [← d.now]
    exact all.1 k out
  · obtain ⟨t, at_, rfl⟩ := List.mem_map.mp mem
    have isM := markets t.key (List.mem_map.mpr ⟨_, List.mem_map_of_mem at_, rfl⟩)
    refine only _ t _ (.inl isM) ?_
    by_cases traded : t.key = r.hit.market
    · rw [traded]
      exact all.2.1 _ List.mem_cons_self
    · have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
      have no : ∀ p, PortfolioOf r.c r.pid r.dex.key p → t.key ≠ p := fun p is e =>
        sizes (is.2.1.symm.trans (e ▸ isM.2.1))
      have same : r.after.acctOrEmpty t.key = r.c.acctOrEmpty t.key :=
        TakeoverDone.stranger d.done (no _ isL) (no _ isT) traded
      unfold TradeDone.SameAccount
      rw [same]
      exact ⟨rfl, rfl, rfl, rfl⟩
  · exact only _ _ _ (.inr isL) (all.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact only _ _ _ (.inr isT) (all.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem before_is (r : Call) (a : Bool) : (if a then r.loser.before else r.taker.before) =
    portfolioAt r.c (if a then r.loser.key else r.taker.key) := by cases a <;> rfl
theorem after_is (r : Call) (a : Bool) : (if a then r.loser.after else r.taker.after) =
    portfolioAt r.after (if a then r.loser.key else r.taker.key) := by cases a <;> rfl


attribute [local irreducible] portfolioAt marketAt positionAt

theorem takesWhatIsNeeded : TakesWhatIsNeeded := fun r h => TakeoverDone.takesWhatIsNeeded (does r h).done h.2
theorem everyPieceHelps : EveryPieceHelps := fun r h => TakeoverDone.everyPieceHelps (does r h).done h.2
theorem noTinyPieces : NoTinyPieces := fun r h => TakeoverDone.noTinyPieces (does r h).done h.2
theorem theFee : TheFee := by
  intro r h
  have e := TakeoverDone.theFee (does r h).done h.2
  have a := before_is r true
  have b := after_is r true
  have c := before_is r false
  have d := after_is r false
  simp only [ite_true, ite_false, Bool.false_eq_true] at a b c d
  dsimp only
  rw [a, b, c, d]
  exact e
theorem piecesCostNoMore : PiecesCostNoMore := by
  intro r s h g next _ _ market loser
  have e := TakeoverDone.piecesCostNoMore (h := r.hit) (g := s.hit) (does r h).done (does s g).done
    h.2 g.2 next market loser
  have a := before_is r true
  have b := after_is s true
  simp only [ite_true] at a b
  dsimp only
  rw [a, b]
  exact e
theorem piecesTakeNoMore : PiecesTakeNoMore := fun r s h g next _ _ market loser =>
  TakeoverDone.piecesTakeNoMore (h := r.hit) (g := s.hit) (does r h).done (does s g).done h.2 g.2 next market loser
theorem onlyThisPositionMoves : OnlyThisPositionMoves := fun r h => by
  obtain ⟨side, units, most, least, loser, taker, others⟩ := TakeoverDone.onlyThisPositionMoves (does r h).done h.2
  have settled := TakeoverDone.settled_after (does r h).done h.2
  exact ⟨side, units, most, least, loser, taker, others, settled _ List.mem_cons_self,
    settled _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem takerCanCarryIt : TakerCanCarryIt := by
  intro r h
  have e := TakeoverDone.takerCanCarryIt (does r h).done h.2
  have d := after_is r false
  simp only [ite_false, Bool.false_eq_true] at d
  dsimp only
  rw [d]
  exact e

theorem marketStays : MarketStays := fun r h => TakeoverDone.marketStays (does r h).done h.2
theorem othersKeepTheirs : OthersKeepTheirs :=
  fun r h _ is nl nt => TakeoverDone.othersKeepTheirs (does r h).done h.2 is nl nt

end Percolator.Core.Proofs.TakeoverCalls

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TakeoverCalls."
