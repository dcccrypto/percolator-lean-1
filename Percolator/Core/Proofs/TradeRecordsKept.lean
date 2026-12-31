import Percolator.Core.Proofs.TradeSentence11

/-!
# What the two portfolios and the traded markets record together stays the same, from `Done`
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Proofs.TradeBatch (Offer Result whole takers lps)
open Percolator.Core.Proofs.TradePurse (total total_cons topAll)

/-- The money of a market in the calculation: pool, cross-margin buffer and fees. -/
def pots (b : Book) : Nat := b.pool.cash.toNat + b.pool.crossMarginBuffer.toNat + b.fees.toNat

/-- A trader's cash: what was locked, owed and paid is what is now locked, freed and received. -/
theorem cash_after {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex)
    {p : Pubkey} (is : PortfolioOf d.before d.pid d.dex p) (fresh : Fresh d.before p (d.fills.map (·.market)))
    (l : List Proofs.TradePurse.Fill) (len : l.length = d.fills.length) {s t : Purse}
    (add : (Proofs.TradePurse.addAll (purseOf d.before p) l).eval = .ok s) (settled : s.settled.eval = .ok t)
    {ys : List Position} (trader : Trader d p (topAll t (l.map (·.new))).1 ys)
    (old : ∀ x ∈ d.fills.zip l, x.2.old = read d.before p x.1.market) (short : ∀ y ∈ l, y.new.lock ≤ y.new.mm) :
    (portfolioAt d.after p).capital.toNat + (portfolioAt d.after p).totalLockedMm.toNat +
        total l (·.old.lock) + total l (·.tally.debt) + total l (·.tally.pays) =
      (portfolioAt d.before p).capital.toNat + (portfolioAt d.before p).totalLockedMm.toNat +
        total l (·.tally.freed) + total l (·.tally.gets) + total l (·.new.lock) := by
  have sums := (sane.2.1 p is).1
  have c1 : (purseOf d.before p).locked = (portfolioAt d.before p).totalLockedMm := rfl
  have c2 : (purseOf d.before p).allMm = (portfolioAt d.before p).totalMm := rfl
  have c3 : (purseOf d.before p).allIm = (portfolioAt d.before p).totalIm := rfl
  have c4 : (purseOf d.before p).free = (portfolioAt d.before p).capital := rfl
  obtain ⟨lockSplit, mmSplit, imSplit, restLock⟩ := purse_split done sane is fresh l len old
  have h1 := sums.1
  have h2 := sums.2.1
  have h3 := sums.2.2.1
  have e1 : (Rec.Portfolio.readBytes (d.before.acctOrEmpty p).data) = portfolioAt d.before p := rfl
  rw [e1] at h1 h2 h3
  obtain ⟨free, locked, allMm, -, debt, freed, gets, pays, -⟩ := Proofs.TradePurse.addAll_exact add
    (by rw [c1]; omega) (by rw [c2]; omega) (by rw [c3]; omega)
  rw [c1] at locked
  rw [c2] at allMm
  rw [c4] at free
  obtain ⟨-, -, -, shape, money⟩ := Proofs.TradePurse.settled_iff.mp settled
  have z1 : (purseOf d.before p).sum.debt.toNat = 0 := rfl
  have z2 : (purseOf d.before p).sum.freed.toNat = 0 := rfl
  have z3 : (purseOf d.before p).sum.gets.toNat = 0 := rfl
  have z4 : (purseOf d.before p).sum.pays.toNat = 0 := rfl
  rw [z1] at debt
  rw [z2] at freed
  rw [z3] at gets
  rw [z4] at pays
  have tl : t.locked = s.locked := by rw [shape]
  have locks : ∀ y ∈ l.map (·.new), y.lock ≤ y.mm := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact short x hx
  have miss : Proofs.TradePurse.missing (l.map (·.new)) + total l (·.new.lock) = total l (·.new.mm) := by
    have each : ∀ y ∈ l, y.new.lock.toNat ≤ y.new.mm.toNat := fun y hy =>
      UInt64.le_iff_toNat_le.mp (short y hy)
    clear old len add lockSplit mmSplit imSplit locked allMm debt freed gets pays trader short locks
    induction l with
    | nil => rfl
    | cons y l ih =>
      have head := each y List.mem_cons_self
      have rest := ih fun z hz => each z (List.mem_cons_of_mem _ hz)
      have cons : Proofs.TradePurse.missing ((y :: l).map (·.new)) =
          y.new.mm.toNat - y.new.lock.toNat + Proofs.TradePurse.missing (l.map (·.new)) := rfl
      rw [cons, total_cons, total_cons]
      omega
  have top := Proofs.TradePurse.topAll_keeps (p := t) locks (by
    have := s.allMm.toNat_lt
    rw [tl]
    omega)
  dsimp only at top
  have cashAfter := congrArg (fun h => h.capital.toNat + h.totalLockedMm.toNat) trader.header
  dsimp only at cashAfter
  have free' := congrArg UInt64.toNat free
  have tl' := congrArg UInt64.toNat tl
  omega

/-- What the offer of a fill makes and loses: both traders and the market together keep their money. -/
theorem run_conserves {d : Deal} {f : Fill} (who : f.buyer = d.a ∧ f.seller = d.b ∨ f.buyer = d.b ∧ f.seller = d.a)
    (two : d.a ≠ d.b) {r : Result} (run : (offerOf d f).run.eval = .ok r) :
    pots r.book + r.x.lock.toNat + r.taker.freed.toNat + r.taker.gets.toNat + r.y.lock.toNat + r.lp.freed.toNat +
        r.lp.gets.toNat =
      pots (bookOf (f.m d.before)) + (read d.before d.a f.market).lock.toNat + r.taker.debt.toNat +
        r.taker.pays.toNat + (read d.before d.b f.market).lock.toNat + r.lp.debt.toNat + r.lp.pays.toNat ∧
    r.x.lock ≤ r.x.mm ∧ r.y.lock ≤ r.y.mm := by
  unfold Offer.run offerOf at run
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure, Proofs.TradeFill.fillTaker_eq] at run
  obtain ⟨_, ⟨⟨m', u, v⟩, run_, e1⟩, e2⟩ := run
  have kept := Proofs.TradeEffects.fill_conserves run_
  have locks := (Proofs.TradeEffects.fill_settled run_).choose_spec.choose_spec.choose_spec
  obtain ⟨-, -, -, -, -, l1, l2⟩ := locks
  unfold Proofs.TradeEffects.Conserved at kept
  subst e1
  rw [← e2]
  unfold pots
  rcases who with ⟨hb, hs⟩ | ⟨hb, hs⟩
  · have buys : (decide (f.buyer = d.a)) = true := decide_eq_true hb
    simp only [buys, ite_true] at kept l1 l2 ⊢
    exact ⟨by omega, l1, l2⟩
  · have buys : (decide (f.buyer = d.a)) = false := decide_eq_false (hb ▸ two.symm)
    simp only [buys, Bool.false_eq_true, ite_false] at kept l1 l2 ⊢
    exact ⟨by omega, l2, l1⟩

/-- A sum along `l` and a list that carries `l` in its first places. -/
private theorem sum_along {α β : Type} {l : List α} {z : List (α × β)} {F G : α → Nat} {U V : α × β → Nat}
    (first : z.map (·.1) = l) (one : ∀ x ∈ z, F x.1 + U x = G x.1 + V x) :
    (l.map F).sum + (z.map U).sum = (l.map G).sum + (z.map V).sum := by
  subst first
  induction z with
  | nil => rfl
  | cons x z ih =>
    have head := one x List.mem_cons_self
    have rest := ih fun y hy => one y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **The money that the records hold does not change**: what the two portfolios and the traded markets record together
    is what they recorded before. -/
theorem records_kept {d : Deal} {matcher : List Pubkey} (done : Done d matcher) (sane : Sane d.before d.pid d.dex) :
    owedByAll d.after d.pid d.dex (d.a :: d.b :: d.fills.map (·.market)) =
      owedByAll d.before d.pid d.dex (d.a :: d.b :: d.fills.map (·.market)) := by
  obtain ⟨_, _, rs, a, b, -, -, calc_, written⟩ := done.calculation
  simp only [whole, Scalar.eval_ok_bind] at calc_
  obtain ⟨-, -, cA, -, cB, -, run⟩ := calc_
  obtain ⟨offers, each, ⟨p1, p2, add1, settled1, top1, -⟩, q1, q2, add2, settled2, top2, -⟩ :=
    Proofs.TradeBatch.batch_iff.mp run
  have len : rs.length = d.fills.length := by simpa using congrArg List.length offers
  -- each fill with its result
  have at_ : ∀ x ∈ d.fills.zip rs, x.1 ∈ d.fills ∧ x.2 ∈ rs ∧ x.2.1 = offerOf d x.1 := by
    intro x hx
    obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_zip] at e
    rw [List.length_zip] at hn
    subst e
    refine ⟨List.getElem_mem _, List.getElem_mem _, ?_⟩
    have := congrArg (·[n]?) offers
    simpa only [List.getElem?_map, List.getElem?_eq_getElem (show n < rs.length by omega),
      List.getElem?_eq_getElem (show n < d.fills.length by omega), Option.map_some, Option.some.injEq] using this
  have run_ : ∀ x ∈ d.fills.zip rs, (offerOf d x.1).run.eval = .ok x.2.2 := fun x hx => by
    obtain ⟨-, m, e⟩ := at_ x hx
    rw [← e]
    exact each x.2 m
  have conserve : ∀ x ∈ d.fills.zip rs,
      pots x.2.2.book + x.2.2.x.lock.toNat + x.2.2.taker.freed.toNat + x.2.2.taker.gets.toNat + x.2.2.y.lock.toNat +
          x.2.2.lp.freed.toNat + x.2.2.lp.gets.toNat =
        pots (bookOf (x.1.m d.before)) + (read d.before d.a x.1.market).lock.toNat + x.2.2.taker.debt.toNat +
          x.2.2.taker.pays.toNat + (read d.before d.b x.1.market).lock.toNat + x.2.2.lp.debt.toNat +
          x.2.2.lp.pays.toNat ∧
      x.2.2.x.lock ≤ x.2.2.x.mm ∧ x.2.2.y.lock ≤ x.2.2.y.mm := by
    intro x hx
    exact run_conserves (done.markets x.1 (at_ x hx).1).2 done.two (run_ x hx)
  -- a list of one trader's fills, taken along the fills
  have along (side : Offer × Result → Proofs.TradePurse.Fill) :
      ∀ g : Proofs.TradePurse.Fill → UInt64, total (rs.map side) g =
        ((d.fills.zip rs).map fun x => (g (side x.2)).toNat).sum := fun g => by
    have second : (d.fills.zip rs).map (·.2) = rs := List.map_snd_zip (by omega)
    unfold total
    conv => lhs; rw [← second]
    rw [List.map_map, List.map_map]
    rfl
  have old (p : Pubkey) (side : Offer × Result → Proofs.TradePurse.Fill)
      (h : ∀ x ∈ d.fills.zip rs, (side x.2).old = read d.before p x.1.market) :
      ∀ x ∈ d.fills.zip (rs.map side), x.2.old = read d.before p x.1.market := by
    intro x hx
    rw [List.zip_map_right] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact h y hy
  have shortA : ∀ y ∈ takers rs, y.new.lock ≤ y.new.mm := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.mp hr
    have : (d.fills[n]'(by omega), r) ∈ d.fills.zip rs :=
      List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip]; omega, by rw [List.getElem_zip, e]⟩
    exact (conserve _ this).2.1
  have shortB : ∀ y ∈ lps rs, y.new.lock ≤ y.new.mm := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.mp hr
    have : (d.fills[n]'(by omega), r) ∈ d.fills.zip rs :=
      List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip]; omega, by rw [List.getElem_zip, e]⟩
    exact (conserve _ this).2.2
  have readA : ∀ x ∈ d.fills.zip rs, x.2.1.x = read d.before d.a x.1.market := fun x hx => by
    rw [(at_ x hx).2.2]
    unfold offerOf
    dsimp only
  have readB : ∀ x ∈ d.fills.zip rs, x.2.1.y = read d.before d.b x.1.market := fun x hx => by
    rw [(at_ x hx).2.2]
    unfold offerOf
    dsimp only
  have la : (takers rs).length = d.fills.length := by simpa [takers] using len
  have lb : (lps rs).length = d.fills.length := by simpa [lps] using len
  have first := written.first
  have second := written.second
  rw [← top1] at first
  rw [← top2] at second
  have ma : rs.map (·.2.x) = (takers rs).map (·.new) := by
    unfold takers
    rw [List.map_map]
    rfl
  have mb : rs.map (·.2.y) = (lps rs).map (·.new) := by
    unfold lps
    rw [List.map_map]
    rfl
  rw [ma] at first
  rw [mb] at second
  have cashA := cash_after done sane done.records.1 done.fresh.1 (takers rs) la add1 settled1 first
    (old d.a (fun r => ⟨r.1.x, r.2.x, r.2.taker⟩) readA) shortA
  have cashB := cash_after done sane done.records.2 done.fresh.2 (lps rs) lb add2 settled2 second
    (old d.b (fun r => ⟨r.1.y, r.2.y, r.2.lp⟩) readB) shortB
  unfold takers at cashA
  unfold lps at cashB
  rw [along, along, along, along, along, along] at cashA cashB
  dsimp only at cashA cashB
  -- the two portfolios, as the records say
  have owed (c : Chain) (p : Pubkey) (is : PortfolioOf c d.pid d.dex p) :
      owedBy c d.pid d.dex p = (portfolioAt c p).capital.toNat + (portfolioAt c p).totalLockedMm.toNat := by
    have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
    have no : ¬ MarketOf c d.pid d.dex p := fun h => sizes (is.2.1.symm.trans h.2.1)
    unfold owedBy
    dsimp only
    rw [ite_eq_right no, ite_eq_left is]
  have market (c : Chain) (k : Pubkey) (is : MarketOf c d.pid d.dex k) :
      owedBy c d.pid d.dex k = (marketAt c k).realizedPool.toNat + (marketAt c k).crossMarginBuffer.toNat +
        (marketAt c k).rewardAccrued.toNat + (marketAt c k).bankruptcyBuffer.toNat := by
    unfold owedBy
    dsimp only
    rw [ite_eq_left is]
  -- the markets, fill by fill
  have markets : (d.fills.map fun f => owedBy d.after d.pid d.dex f.market).sum +
        ((d.fills.zip rs).map fun x => x.2.2.x.lock.toNat + x.2.2.taker.freed.toNat + x.2.2.taker.gets.toNat +
          x.2.2.y.lock.toNat + x.2.2.lp.freed.toNat + x.2.2.lp.gets.toNat).sum =
      (d.fills.map fun f => owedBy d.before d.pid d.dex f.market).sum +
        ((d.fills.zip rs).map fun x => (read d.before d.a x.1.market).lock.toNat + x.2.2.taker.debt.toNat +
          x.2.2.taker.pays.toNat + (read d.before d.b x.1.market).lock.toNat + x.2.2.lp.debt.toNat +
          x.2.2.lp.pays.toNat).sum := by
    have one : ∀ x ∈ d.fills.zip rs, owedBy d.after d.pid d.dex x.1.market + (x.2.2.x.lock.toNat +
          x.2.2.taker.freed.toNat + x.2.2.taker.gets.toNat + x.2.2.y.lock.toNat + x.2.2.lp.freed.toNat +
          x.2.2.lp.gets.toNat) =
        owedBy d.before d.pid d.dex x.1.market + ((read d.before d.a x.1.market).lock.toNat +
          x.2.2.taker.debt.toNat + x.2.2.taker.pays.toNat + (read d.before d.b x.1.market).lock.toNat +
          x.2.2.lp.debt.toNat + x.2.2.lp.pays.toNat) := by
      intro x hx
      have isM := (done.markets x.1 (at_ x hx).1).1
      have isM' := (kinds_after done x.1.market).1.mpr isM
      have now := (written.markets x hx).2
      have k := (conserve x hx).1
      have fields : ∀ (m : Rec.Market) (b : Book), (marketWith m b).realizedPool = b.pool.cash ∧
          (marketWith m b).crossMarginBuffer = b.pool.crossMarginBuffer ∧ (marketWith m b).rewardAccrued = b.fees ∧
          (marketWith m b).bankruptcyBuffer = m.bankruptcyBuffer := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
      have e : pots (bookOf (x.1.m d.before)) = (x.1.m d.before).realizedPool.toNat +
          (x.1.m d.before).crossMarginBuffer.toNat + (x.1.m d.before).rewardAccrued.toNat := by
        unfold bookOf pots
        dsimp only
      rw [market _ _ isM, market _ _ isM', now, (fields _ _).1, (fields _ _).2.1, (fields _ _).2.2.1,
        (fields _ _).2.2.2]
      rw [e] at k
      unfold pots at k
      have same : marketAt d.before x.1.market = x.1.m d.before := rfl
      rw [same]
      clear cashA cashB conserve e
      omega
    have first : (d.fills.zip rs).map (·.1) = d.fills := List.map_fst_zip (by omega)
    exact sum_along (F := fun f : Fill => owedBy d.after d.pid d.dex f.market)
      (G := fun f : Fill => owedBy d.before d.pid d.dex f.market) first one
  have locks (p : Pubkey) (side : Offer × Result → Position)
      (h : ∀ x ∈ d.fills.zip rs, side x.2 = read d.before p x.1.market) :
      ((d.fills.zip rs).map fun x => (side x.2).lock.toNat) =
        (d.fills.zip rs).map fun x => (read d.before p x.1.market).lock.toNat :=
    List.map_congr_left fun x hx => by rw [h x hx]
  rw [locks d.a (fun r => r.1.x) readA] at cashA
  rw [locks d.b (fun r => r.1.y) readB] at cashB
  have split : ∀ z : List (Fill × Offer × Result),
      (z.map fun x => (read d.before d.a x.1.market).lock.toNat + x.2.2.taker.debt.toNat + x.2.2.taker.pays.toNat +
          (read d.before d.b x.1.market).lock.toNat + x.2.2.lp.debt.toNat + x.2.2.lp.pays.toNat).sum =
        (z.map fun x => (read d.before d.a x.1.market).lock.toNat).sum +
          (z.map fun x => x.2.2.taker.debt.toNat).sum + (z.map fun x => x.2.2.taker.pays.toNat).sum +
          (z.map fun x => (read d.before d.b x.1.market).lock.toNat).sum +
          (z.map fun x => x.2.2.lp.debt.toNat).sum + (z.map fun x => x.2.2.lp.pays.toNat).sum ∧
      (z.map fun x => x.2.2.x.lock.toNat + x.2.2.taker.freed.toNat + x.2.2.taker.gets.toNat + x.2.2.y.lock.toNat +
          x.2.2.lp.freed.toNat + x.2.2.lp.gets.toNat).sum =
        (z.map fun x => x.2.2.x.lock.toNat).sum + (z.map fun x => x.2.2.taker.freed.toNat).sum +
          (z.map fun x => x.2.2.taker.gets.toNat).sum + (z.map fun x => x.2.2.y.lock.toNat).sum +
          (z.map fun x => x.2.2.lp.freed.toNat).sum + (z.map fun x => x.2.2.lp.gets.toNat).sum := by
    intro z
    induction z with
    | nil => exact ⟨rfl, rfl⟩
    | cons x z ih =>
      simp only [List.map_cons, List.sum_cons]
      omega
  rw [(split _).1, (split _).2] at markets
  have isA := (kinds_after done d.a).2.1.mpr done.records.1
  have isB := (kinds_after done d.b).2.1.mpr done.records.2
  unfold owedByAll
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
  rw [owed _ _ isA, owed _ _ isB, owed _ _ done.records.1, owed _ _ done.records.2]
  omega

end Percolator.Core.Proofs.TradeDone
