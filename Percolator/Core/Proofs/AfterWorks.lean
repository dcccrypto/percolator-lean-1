import Percolator.Core.Proofs.PassWorks
import Percolator.Core.Proofs.SumsWork

/-!
# Everything after the call succeeds, for Op 11 and Op 23

`after_works`, the other direction of `TradeAfter.after_ok`: if the calculation (`TradeBatch.whole`) accepts the traded
markets with what both portfolios hold in them, and each portfolio has eight places for its markets, then the program
writes its result. Nothing that the program checks after the call can still refuse such a trade.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.AfterWorks

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.TradeRecords (holdings St Filled settled)
open Percolator.Core.Impl.TradeFill (Position Purse)
open Percolator.Core.Proofs.TradeTable Percolator.Core.Proofs.TradeRows
open Percolator.Core.Proofs.TradeSums
open Percolator.Core.Proofs.TradePurse (topAll total Within)
open Percolator.Core.Proofs.TradeBatch (Offer Result takers lps whole run_keeps batch_iff fills_iff)
open Percolator.Core.Proofs.TradeFolds Percolator.Core.Proofs.TradeTops
open Percolator.Core.Proofs.TradeAfter (Runs MarketFine PurseOf answerAt side_records sums_ok run_fine within_ok
  map_zipIdx)
open Percolator.Core.Proofs.SumsWork Percolator.Core.Proofs.PassWorks

/-! ### The sums of the state are those of the fills -/

theorem whole_runs {p q : Purse} {l : List Offer} {youngT youngM : Bool} {otherT otherM : UInt64}
    {rs : List (Offer × Result)} {x y : Purse × List Position}
    (ok : (whole youngT youngM otherT otherM p q l).eval = .ok (rs, x, y)) :
    rs.map (·.1) = l ∧ ∀ r ∈ rs, r.1.run.eval = .ok r.2 := by
  simp only [whole, Scalar.eval_ok_bind] at ok
  obtain ⟨_, -, _, -, _, -, all⟩ := ok
  obtain ⟨names, runs, -⟩ := batch_iff.mp all
  exact ⟨names, runs⟩

/-- What the program has added up, and the flags for the two checks. -/
theorem state_sums {vs : List (Offer × Filled)} {s₀ s : St} {oldT oldM : Bool} (few : vs.length ≤ 8)
    (added : Added s₀ s (vs.map (·.2)))
    (zero : s₀.dT = 0 ∧ s₀.fT = 0 ∧ s₀.gT = 0 ∧ s₀.pT = 0 ∧ s₀.dM = 0 ∧ s₀.fM = 0 ∧ s₀.gM = 0 ∧ s₀.pM = 0)
    (counts : s₀.counts.toNat = 2 ^ 32 * ofBool oldT + 2 ^ 33 * ofBool oldM) :
    Sums (takers (results vs)) s.dT s.fT s.gT s.pT (s.counts &&& 0xFFFF != 0) ∧
    Sums (lps (results vs)) s.dM s.fM s.gM s.pM ((s.counts >>> 16) &&& 0xFFFF != 0) ∧
    (((s.counts >>> 32) &&& 1) == 0) = !oldT ∧ (((s.counts >>> 33) &&& 1) == 0) = !oldM := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := zero
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -, -, -⟩ := added
  have z : (0 : UInt64).toNat = 0 := rfl
  rw [z1, z, Nat.zero_add] at a1
  rw [z2, z, Nat.zero_add] at a2
  rw [z3, z, Nat.zero_add] at a3
  rw [z4, z, Nat.zero_add] at a4
  rw [z5, z, Nat.zero_add] at a6
  rw [z6, z, Nat.zero_add] at a7
  rw [z7, z, Nat.zero_add] at a8
  rw [z8, z, Nat.zero_add] at a9
  simp only [List.map_map] at a1 a2 a3 a4 a5 a6 a7 a8 a9
  have flagT := flags_le (vs := vs.map (·.2)) (·.n.needsInitial)
  have flagM := flags_le (vs := vs.map (·.2)) (·.k.needsInitial)
  have posT := flags_pos (vs := vs.map (·.2)) (·.n.needsInitial)
  have posM := flags_pos (vs := vs.map (·.2)) (·.k.needsInitial)
  simp only [List.map_map, List.length_map] at flagT flagM posT posM
  have one (b : Bool) : ofBool b ≤ 1 := by cases b <;> decide
  obtain ⟨c1, c2, c3, c4⟩ := counts_are (w := s.counts) (Nat.le_trans flagT few) (Nat.le_trans flagM few) (one oldT)
    (one oldM) (by rw [a5, counts]; rfl)
  have needs {w : UInt64} {k : Nat} (h : w.toNat = k) : (w != 0) = true ↔ k ≠ 0 := by
    rw [bne_iff_ne, ← h, ne_eq, ne_eq, ← UInt64.toNat_inj]
    rfl
  have flag {w : UInt64} {b : Bool} (h : w.toNat = ofBool b) : (w == 0) = !b := by
    cases b
    · exact beq_iff_eq.mpr (UInt64.toNat_inj.mp h)
    · refine beq_eq_false_iff_ne.mpr fun e => ?_
      rw [e] at h
      exact absurd h (by decide)
  refine ⟨?_, ?_, flag c3, flag c4⟩
  · constructor
    case need =>
      rw [needs c1]
      refine posT.trans ?_
      simp only [takers, results, List.map_map, any_map]
      rfl
    all_goals
      simp only [total, takers, results, List.map_map]
      assumption
  · constructor
    case need =>
      rw [needs c2]
      refine posM.trans ?_
      simp only [lps, results, List.map_map, any_map]
      rfl
    all_goals
      simp only [total, lps, results, List.map_map]
      assumption

theorem bind_works {α β : Type} {x : Except UInt64 α} {f : α → Except UInt64 β} {v : α} (ok : x = .ok v)
    (rest : ∃ r, f v = .ok r) : ∃ r, (x >>= f) = .ok r := by
  subst ok
  exact rest

section After
variable {n : Nat} {len : UInt64} {la : Nat} {L A o : Type} {h : Trade n len la L A Unit o} {a b : Fin n}
  {Good : UInt64 → L → A → Impl.TradeRecords.Market → Position → Position → Filled → Prop}
  {offer : UInt64 → L → A → Impl.TradeRecords.Market → Position → Position → Offer}

/-! ### One table at the end -/

theorem sum_fits {d : ByteArray} {off : Nat} {f : Rec.Leg → UInt64}
    (reads : ∀ j, byteArrayReadU64 d (136 + j * 96 + off) = f (positionIn d j)) (small : sumRec f d < 2 ^ 64) :
    ∃ v, OfferCall.sumOf (holdings a) d off = .ok v := by
  have same : ((List.range 8).map fun j => (byteArrayReadU64 d (136 + j * 96 + off)).toNat).sum = sumRec f d :=
    congrArg List.sum (List.map_congr_left fun j _ => congrArg UInt64.toNat (reads j))
  rw [← same] at small
  exact ⟨_, ite_eq_left small⟩

/-- **One side at the end**: the three sums over its records fit, and its check succeeds on them. `T₁` is the table
after the fills, `T₂` after the top-up. -/
theorem side_ends {p : Purse} {free t gets pays credit : UInt64} {T T₁ T₂ : ByteArray} {l : List TradePurse.Fill}
    {need young : Bool} {X : Purse} (purse : PurseOf p free T) (side : Side p l young credit t X)
    (steps : ∀ f g, Reads f g → sumRec f T₁ + (l.map fun x => (g x.old).toNat).sum =
      sumRec f T + (l.map fun x => (g x.new).toNat).sum)
    (tops : ∀ f g, Reads f g → sumRec f T₂ + (l.map fun x => (g x.new).toNat).sum =
      sumRec f T₁ + ((topAll (loose t) (l.map (·.new))).2.map fun y => (g y).toNat).sum)
    (hg : gets.toNat = total l (·.tally.gets)) (hp : pays.toNat = total l (·.tally.pays))
    (hn : need = true ↔ ∃ w ∈ l, w.tally.needsInitial = true) : ∃ lock mm im,
    [Rec.Leg.lockedMmOff.toNat, Rec.Leg.cachedMmOff.toNat, Rec.Leg.cachedImOff.toNat].mapM
      (OfferCall.sumOf (holdings a) T₂) = .ok [lock, mm, im] ∧
    (Purse.check ⟨(topAll (loose t) (l.map (·.new))).1.free, lock, mm, im, ⟨0, 0, gets, pays, need⟩⟩ young
      credit).eval = .ok () := by
  -- the sums over the records as unbounded numbers are those of `X`
  have kept (g : Position → UInt64) (same : ∀ q x, g (Impl.TradeFill.topUp q x).2 = g x) :
      ∀ (xs : List Position) (q : Purse), ((topAll q xs).2.map fun y => (g y).toNat) = xs.map fun y => (g y).toNat := by
    intro xs
    induction xs with
    | nil => exact fun _ => rfl
    | cons x xs ih =>
      intro q
      simp only [topAll, List.map_cons, ih, same]
  have mms := kept (·.mm) (fun _ _ => rfl) (l.map (·.new)) (loose t)
  have ims := kept (·.im) (fun _ _ => rfl) (l.map (·.new)) (loose t)
  have s1 := steps _ _ reads_lock
  have s2 := steps _ _ reads_mm
  have s3 := steps _ _ reads_im
  have t1 := tops _ _ reads_lock
  have t2 := tops _ _ reads_mm
  have t3 := tops _ _ reads_im
  rw [mms, List.map_map] at t2
  rw [ims, List.map_map] at t3
  simp only [Function.comp_def] at t2 t3
  have x1 := side.lock
  have x2 := side.mm
  have x3 := side.im
  have p1 := purse.locked
  have p2 := purse.mm.1
  have p3 := purse.im.1
  simp only [total, locks] at x1 x2 x3
  have b1 := X.locked.toNat_lt
  have b2 := X.allMm.toNat_lt
  have b3 := X.allIm.toNat_lt
  have words : ∀ j : Nat, byteArrayReadU64 T₂ (136 + j * 96 + 88) = (positionIn T₂ j).lockedMm ∧
      byteArrayReadU64 T₂ (136 + j * 96 + 72) = (positionIn T₂ j).cachedMm ∧
      byteArrayReadU64 T₂ (136 + j * 96 + 80) = (positionIn T₂ j).cachedIm := fun j => by
    rw [Words.positionIn_eq]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨u, h1⟩ := sum_fits (a := a) (f := (·.lockedMm)) (fun j => (words j).1) (by omega)
  obtain ⟨v, h2⟩ := sum_fits (a := a) (f := (·.cachedMm)) (fun j => (words j).2.1) (by omega)
  obtain ⟨w, h3⟩ := sum_fits (a := a) (f := (·.cachedIm)) (fun j => (words j).2.2) (by omega)
  have all : [Rec.Leg.lockedMmOff.toNat, Rec.Leg.cachedMmOff.toNat, Rec.Leg.cachedImOff.toNat].mapM
      (OfferCall.sumOf (holdings a) T₂) = .ok [u, v, w] := by
    change List.mapM (OfferCall.sumOf (holdings a) T₂) [88, 72, 80] = _
    simp only [List.mapM_cons, List.mapM_nil, h1, h2, h3]
    rfl
  obtain ⟨_, _, _, is, l1, l2, l3⟩ := sums_ok all
  cases is
  exact ⟨u, v, w, all, side.check _ _ _ _ _ _ hg hp hn (side_records purse steps tops l1 l2 l3)⟩

/-! ### All of it -/

/-- The fill in a traded market as the calculation takes it. `p.2` is its number among the traded ones. -/
def offerFor (h : Trade n len la L A Unit o) (offer : L → A → Impl.TradeRecords.Market → Position → Position → Offer)
    (x y : Query.Inputs (Fin n)) (T M : ByteArray) (p : (TrailEntry × Nat) × Nat) : Offer :=
  offer (h.legOf x p.1.2) (answerAt h y p.2) (Impl.TradeRecords.market.eval p.1.1.acct.data) (held T (idAt p.1.1))
    (held M (idAt p.1.1))

/-- The traded markets among the passed ones. -/
def tradedOf (h : Trade n len la L A Unit o) (x : Query.Inputs (Fin n)) : List (TrailEntry × Nat) :=
  x.rest.zipIdx.filter fun p => h.traded x p.2

/-- **Everything after the call succeeds**, if the calculation does. `well` is what the operation asks of a fill beyond
the calculation, `room` says that eight places are enough, and `money` that all of it is in one vault. -/
theorem after_works (is : IsTrade h a b Good) (atEnd : h.atEnd = Impl.TradeRecords.atEnd)
    (runs : ∀ slot, Runs (Good slot) (offer slot))
    (step : ∀ s g l q w x y v, Good s.slot l q w x y v → Fits s [v] → ∃ r, (h.perAnswer.step s g l q w x y).eval =
        .ok r)
    {x y : Query.Inputs (Fin n)} {asked : OfferCall.Asked Impl.TradeRecords.Read St} {p q : Purse} {oldT oldM : Bool}
    (goodT : TradeRows.Good (x.acct a).data) (goodM : TradeRows.Good (x.acct b).data)
    (nodup : (x.rest.map idAt).Nodup) (few : (tradedOf h x).length ≤ 8)
    (markets : ∀ e ∈ x.rest, MarketFine (offer asked.state.slot) (x.acct a).data (x.acct b).data e)
    (named : ∀ e ∈ x.rest, Named (x.acct a).data (idAt e) e.key ∧ Named (x.acct b).data (idAt e) e.key)
    (room : usedIn (x.acct a).data + ((tradedOf h x).map fun p => takes (x.acct a).data (idAt p.1)).sum ≤ 8 ∧
      usedIn (x.acct b).data + ((tradedOf h x).map fun p => takes (x.acct b).data (idAt p.1)).sum ≤ 8)
    (purseT : PurseOf p asked.read.capT (x.acct a).data) (purseM : PurseOf q asked.read.capM (x.acct b).data)
    (zero : asked.state.dT = 0 ∧ asked.state.fT = 0 ∧ asked.state.gT = 0 ∧ asked.state.pT = 0 ∧ asked.state.dM = 0 ∧
      asked.state.fM = 0 ∧ asked.state.gM = 0 ∧ asked.state.pM = 0)
    (counts : asked.state.counts.toNat = 2 ^ 32 * ofBool oldT + 2 ^ 33 * ofBool oldM)
    (well : ∀ z ∈ (tradedOf h x).zipIdx, ∀ v,
      (offerFor h (offer asked.state.slot) x y (x.acct a).data (x.acct b).data z).run.eval = .ok (resultOf v) →
      ((resultOf v).credit (offerFor h (offer asked.state.slot) x y (x.acct a).data (x.acct b).data z) v.a).eval =
          .ok v.creditA →
      ((resultOf v).credit (offerFor h (offer asked.state.slot) x y (x.acct a).data (x.acct b).data z) v.b).eval =
          .ok v.creditB →
      Good asked.state.slot (h.legOf x z.1.2) (answerAt h y z.2) (Impl.TradeRecords.market.eval z.1.1.acct.data)
        (held (x.acct a).data (idAt z.1.1)) (held (x.acct b).data (idAt z.1.1)) v)
    (money : (((tradedOf h x).zipIdx.map (offerFor h (offer asked.state.slot) x y (x.acct a).data
        (x.acct b).data)).map fun f =>
      f.book.pool.cash.toNat + f.book.pool.crossMarginBuffer.toNat + f.book.fees.toNat).sum +
      p.free.toNat + p.locked.toNat + q.free.toNat + q.locked.toNat < 2 ^ 64)
    (calculation : ∃ r, (whole (!oldT) (!oldM) asked.state.credT asked.state.credM p q
      ((tradedOf h x).zipIdx.map (offerFor h (offer asked.state.slot) x y (x.acct a).data (x.acct b).data))).eval =
          .ok r) :
    ∃ out, h.after x y asked () = .ok out := by
  obtain ⟨⟨rs, X, Y⟩, calc_⟩ := calculation
  generalize hT : (x.acct a).data = T at *
  generalize hM : (x.acct b).data = M at *
  generalize hO : offerFor h (offer asked.state.slot) x y T M = O at *
  have sides : ∀ z, (O z).x = held T (idAt z.1.1) ∧ (O z).y = held M (idAt z.1.1) := fun z => hO ▸ (runs _).sides ..
  obtain ⟨names, ran⟩ := whole_runs calc_
  have member : ∀ z ∈ tradedOf h x, z.1 ∈ x.rest := fun z hz =>
    List.fst_mem_of_mem_zipIdx (List.mem_filter.mp hz).1
  have ids : ((tradedOf h x).map (idAt ·.1)).Nodup := by
    have sub := (List.filter_sublist (l := x.rest.zipIdx) (p := fun p => h.traded x p.2)).map fun p => idAt p.1
    rw [map_zipIdx idAt] at sub
    exact nodup.sublist sub
  have long : rs.length = (tradedOf h x).length := by
    have := congrArg List.length names
    simpa only [List.length_map, List.length_zipIdx] using this
  have from_ : ∀ r ∈ rs, ∃ z ∈ (tradedOf h x).zipIdx, O z = r.1 := fun r hr => by
    have : r.1 ∈ rs.map (·.1) := List.mem_map_of_mem hr
    rw [names] at this
    exact List.mem_map.mp this
  have margins : ∀ r ∈ rs, (r.2.x.mm.toNat ≤ 2 ^ 57 ∧ r.2.x.im.toNat ≤ 2 ^ 57) ∧
      r.2.y.mm.toNat ≤ 2 ^ 57 ∧ r.2.y.im.toNat ≤ 2 ^ 57 := fun r hr => by
    obtain ⟨z, hz, e⟩ := from_ r hr
    have run := ran r hr
    rw [← e, ← hO] at run
    exact (markets _ (member _ (List.fst_mem_of_mem_zipIdx hz))).small _ _ _ run
  have oldA (f : Position → UInt64) : ((takers rs).map fun w => (f w.old).toNat) =
      ((tradedOf h x).map (idAt ·.1)).map fun id => (f (held T id)).toNat := by
    have := congrArg (List.map fun o : Offer => (f o.x).toNat) names
    simp only [List.map_map, Function.comp_def, sides] at this
    simp only [takers, List.map_map, Function.comp_def]
    rw [this]
    exact map_zipIdx (fun z : TrailEntry × Nat => (f (held T (idAt z.1))).toNat) _ 0
  have oldB (f : Position → UInt64) : ((lps rs).map fun w => (f w.old).toNat) =
      ((tradedOf h x).map (idAt ·.1)).map fun id => (f (held M id)).toNat := by
    have := congrArg (List.map fun o : Offer => (f o.y).toNat) names
    simp only [List.map_map, Function.comp_def, sides] at this
    simp only [lps, List.map_map, Function.comp_def]
    rw [this]
    exact map_zipIdx (fun z : TrailEntry × Nat => (f (held M (idAt z.1))).toNat) _ 0
  have inT : Within p (takers rs) := by
    refine within_ok purseT goodT ids (by simpa only [takers, List.length_map, long] using few) oldA
      (fun w hw => ?_) fun w hw => ?_
    all_goals obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
    · exact (run_keeps (ran r hr)).1.lock.1
    · exact (margins r hr).1
  have inM : Within q (lps rs) := by
    refine within_ok purseM goodM ids (by simpa only [lps, List.length_map, long] using few) oldB
      (fun w hw => ?_) fun w hw => ?_
    all_goals obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
    · exact (run_keeps (ran r hr)).2.1.lock.1
    · exact (margins r hr).2
  obtain ⟨vs, creditT, creditM, t, u, offers, res, each, sumT, sumM, sideT, sideM⟩ :=
    whole_works calc_ purseT.start purseM.start inT inM money
  subst res
  -- the fills of the program
  have same : vs.length = (tradedOf h x).length := by
    simpa only [results, List.length_map] using long
  let done : List One := List.zipWith (fun p v => ⟨p.1, p.2, v.2⟩) (tradedOf h x) vs
  have size : done.length = (tradedOf h x).length := by
    simp only [done, List.length_zipWith, same, Nat.min_self]
  have which : (done.map fun z => (z.e, z.i)) = tradedOf h x := by
    refine List.ext_getElem (by rw [List.length_map, size]) fun i _ _ => ?_
    simp only [done, List.getElem_map, List.getElem_zipWith]
  have only : done.map (·.v) = vs.map (·.2) := by
    refine List.ext_getElem (by rw [List.length_map, List.length_map, size, same]) fun i _ _ => ?_
    simp only [done, List.getElem_map, List.getElem_zipWith]
  have good : ∀ z ∈ done.zipIdx, Good asked.state.slot (h.legOf x z.1.i) (answerAt h y z.2)
      (Impl.TradeRecords.market.eval z.1.e.acct.data) (held T (idAt z.1.e)) (held M (idAt z.1.e)) z.1.v := by
    rintro ⟨z, i⟩ hz
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hz)
    have hi' : i < (tradedOf h x).length := size ▸ hi
    have hv : i < vs.length := by omega
    have ok := each vs[i] (List.getElem_mem hv)
    have is_ : vs[i].1 = O ((tradedOf h x)[i], i) := by
      have := List.getElem_of_eq offers (i := i) (by rw [List.length_map]; exact hv)
      simpa only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add] using this
    rw [is_] at ok
    have := well ((tradedOf h x)[i], i) (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi')) vs[i].2
      ok.1 ok.2.1 ok.2.2
    simpa only [done, List.getElem_zipWith] using this
  clear_value done
  have doneIds : (done.map (idAt ·.e)).Nodup := by
    rw [← which, List.map_map] at ids
    exact ids
  have inRest : ∀ z ∈ done, z.e ∈ x.rest := fun z hz =>
    member (z.e, z.i) (which ▸ List.mem_map_of_mem (f := fun z : One => (z.e, z.i)) hz)
  have takesA : (done.map fun z => takes T (idAt z.e)) = (tradedOf h x).map fun p => takes T (idAt p.1) := by
    rw [← which, List.map_map]
    rfl
  have takesB : (done.map fun z => takes M (idAt z.e)) = (tradedOf h x).map fun p => takes M (idAt p.1) := by
    rw [← which, List.map_map]
    rfl
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := zero
  have z : (0 : UInt64).toNat = 0 := rfl
  have totals (f : TradePurse.Fill → UInt64) : total (takers (results vs)) f =
      (vs.map fun v => (f ⟨v.1.x, v.2.a, v.2.n⟩).toNat).sum := by
    simp only [total, takers, results, List.map_map]
    rfl
  have totals' (f : TradePurse.Fill → UInt64) : total (lps (results vs)) f =
      (vs.map fun v => (f ⟨v.1.y, v.2.b, v.2.k⟩).toNat).sum := by
    simp only [total, lps, results, List.map_map]
    rfl
  have flagT := flags_le (vs := vs.map (·.2)) (·.n.needsInitial)
  have flagM := flags_le (vs := vs.map (·.2)) (·.k.needsInitial)
  simp only [List.map_map, List.length_map, Function.comp_def] at flagT flagM
  have fits : Fits asked.state (done.map (·.v)) := by
    obtain ⟨f1, f2, f3, f4⟩ := sideT.fits
    obtain ⟨g1, g2, g3, g4⟩ := sideM.fits
    rw [totals] at f1 f2 f3 f4
    rw [totals'] at g1 g2 g3 g4
    dsimp only at f1 f2 f3 f4 g1 g2 g3 g4
    have c1 := creditT.toNat_lt
    have c2 := creditM.toNat_lt
    have b1 : ofBool oldT ≤ 1 := by cases oldT <;> decide
    have b2 : ofBool oldM ≤ 1 := by cases oldM <;> decide
    rw [only]
    constructor
    all_goals simp only [List.map_map, Function.comp_def, z1, z2, z3, z4, z5, z6, z7, z8, z, Nat.zero_add]
    all_goals omega
  -- the fills
  obtain ⟨d, steps⟩ := steps_work is runs step goodT goodM (x := x) (y := y) (g := ()) (l := x.rest.zipIdx)
    (done := done) (d := ⟨T, M, [], 0, asked.state⟩) (rowsA := []) (rowsB := []) which (Rows.nil goodT)
    (Rows.nil goodM) doneIds (fun _ _ => ⟨List.not_mem_nil, List.not_mem_nil⟩) (fun z hz => named _ (inRest z hz)) good
    fits (takesA ▸ room.1) (takesB ▸ room.2)
  obtain ⟨done', which', good', af⟩ := steps_ok is goodT goodM (Rows.nil goodT) (Rows.nil goodM)
    (by rwa [map_zipIdx idAt]) (fun _ _ => ⟨List.not_mem_nil, List.not_mem_nil⟩) steps
  have again : done' = done := by
    have both : (done'.map fun z => (z.e, z.i)) = done.map fun z => (z.e, z.i) := which'.trans which.symm
    have size' : done'.length = done.length := by simpa only [List.length_map] using congrArg List.length both
    refine List.ext_getElem size' fun i h1 h2 => ?_
    have pair := List.getElem_of_eq both (i := i) (by rwa [List.length_map])
    simp only [List.getElem_map] at pair
    have w1 := good' (done'[i], i) (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem h1))
    have w2 := good (done[i], i) (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem h2))
    generalize done'[i] = u1 at pair w1
    generalize done[i] = u2 at pair w2
    obtain ⟨e, k, v⟩ := u1
    obtain ⟨e', k', v'⟩ := u2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    exact congrArg (TradeFolds.One.mk e k) (fill_same runs w1 w2)
  rw [again] at which' af
  have added := af.added
  rw [only] at added
  obtain ⟨addT, addM, flagsT, flagsM⟩ := state_sums (by omega) added ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ counts
  have credT : d.state.credT = creditT := UInt64.toNat_inj.mp (by
    rw [added.credT, sumT, List.map_map]
    rfl)
  have credM : d.state.credM = creditM := UInt64.toNat_inj.mp (by
    rw [added.credM, sumM, List.map_map]
    rfl)
  -- the settlement
  have setT := sideT.settle _ _ _ _ addT.debt addT.freed addT.gets addT.pays
  have setM := sideM.settle _ _ _ _ addM.debt addM.freed addM.gets addM.pays
  rw [purseT.free] at setT
  rw [purseM.free] at setM
  let s' : St := { d.state with fT := t, fM := u }
  have settle : (Impl.TradeRecords.atEnd.settle d.state asked.read ()).eval = .ok s' := by
    simp only [Impl.TradeRecords.atEnd, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    exact ⟨t, setT, u, setM, rfl⟩
  -- the top-up
  have fine : ∀ z ∈ done, Fine z.v.a ∧ Fine z.v.b := fun z hz => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have mem : (done[i], i) ∈ done.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
    exact run_fine ((runs _).run _ _ _ _ _ _ (good _ mem)).1 ((markets _ (inRest _ hz)).sound _ _)
  have rowIds (f : One → Row) (id_ : ∀ z, (f z).id = idAt z.e) :
      ((([] : List Row) ++ done.map f).map (·.id)).Nodup := by
    rw [List.nil_append, List.map_map]
    simpa only [Function.comp_def, id_] using doneIds
  obtain ⟨d', tops⟩ := tops_work is (x := x) (d := { d with state := s' }) (rowsA := []) (rowsB := []) which' af.taker
    af.maker (rowIds rowA fun _ => rfl) (rowIds rowB fun _ => rfl) fine
  have top := tops_ok is (d := { d with state := s' }) (rowsA := []) (rowsB := []) which' af.taker af.maker
    (rowIds rowA fun _ => rfl) (rowIds rowB fun _ => rfl) fine tops
  -- both checks
  have newA : (takers (results vs)).map (·.new) = done.map (·.v.a) := by
    have := congrArg (List.map fun v : Filled => v.a) only
    simp only [List.map_map, Function.comp_def] at this
    simp only [takers, results, List.map_map, Function.comp_def, resultOf, this]
  have newB : (lps (results vs)).map (·.new) = done.map (·.v.b) := by
    have := congrArg (List.map fun v : Filled => v.b) only
    simp only [List.map_map, Function.comp_def] at this
    simp only [lps, results, List.map_map, Function.comp_def, resultOf, this]
  have newA' (g : Position → UInt64) : ((takers (results vs)).map fun w => (g w.new).toNat) =
      done.map fun z => (g z.v.a).toNat := by
    have := congrArg (List.map fun y => (g y).toNat) newA
    simpa only [List.map_map, Function.comp_def] using this
  have newB' (g : Position → UInt64) : ((lps (results vs)).map fun w => (g w.new).toNat) =
      done.map fun z => (g z.v.b).toNat := by
    have := congrArg (List.map fun y => (g y).toNat) newB
    simpa only [List.map_map, Function.comp_def] using this
  obtain ⟨l1, m1, i1, sums1, check1⟩ := side_ends (a := a) (T₁ := d.taker) (T₂ := d'.taker) purseT sideT
    (fun f g rd => by
      have := af.sumA f g rd
      rw [oldA g, newA' g, ← which, List.map_map, List.map_map]
      exact this)
    (fun f g rd => by
      have := top.sumA f g rd
      rw [newA' g, newA]
      exact this) addT.gets addT.pays addT.need
  obtain ⟨l2, m2, i2, sums2, check2⟩ := side_ends (a := b) (T₁ := d.maker) (T₂ := d'.maker) purseM sideM
    (fun f g rd => by
      have := af.sumB f g rd
      rw [oldB g, newB' g, ← which, List.map_map, List.map_map]
      exact this)
    (fun f g rd => by
      have := top.sumB f g rd
      rw [newB' g, newB]
      exact this) addM.gets addM.pays addM.need
  have checked : ∃ v,
      (Impl.TradeRecords.atEnd.check d'.state asked.read () [l1, m1, i1] [l2, m2, i2]).eval = .ok v := by
    refine ⟨⟨d'.state.fT, l1, m1, i1, d'.state.fM, l2, m2, i2⟩, ?_⟩
    rw [top.state]
    simp only [Impl.TradeRecords.atEnd, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
    rw [newA] at check1
    rw [newB] at check2
    refine ⟨(), ?_, (), ?_, trivial⟩
    · simp only [Impl.TradeRecords.check, s', flagsT, credT]
      exact check1
    · simp only [Impl.TradeRecords.check, s', flagsM, credM]
      exact check2
  obtain ⟨v, checked⟩ := checked
  unfold OfferCall.after
  simp only [is.taker, is.maker, atEnd]
  have hT : (x.acct (holdings a).acc).data = T := hT
  have hM : (x.acct (holdings b).acc).data = M := hM
  rw [hT, hM]
  refine bind_works steps (bind_works settle (bind_works tops (bind_works sums1 (bind_works sums2
    (bind_works checked ⟨_, rfl⟩)))))
end After

end Percolator.Core.Proofs.AfterWorks

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.AfterWorks."
