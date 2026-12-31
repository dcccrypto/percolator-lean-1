import Percolator.Core.Proofs.CrossMarginRoundTwo

/-!
# Cross margin in full (4): below 2^64 - 1 no gain is cut
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CrossMarginFull
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exit (Unsigned)
open Percolator.Core.Audit.PortfolioText (Call)

def rawResult (c : Chain) (l : Rec.Leg) : Int :=
  if l.side = SIDE_FLAT then 0 else
    (l.rawBasis.toNat : Int) * ((index (marketAt c l.market) l.side).toNat - l.entryK.toNat) /
      (POS_SCALE.toNat * K_SCALE.toNat)

def openResult (c : Chain) (l : Rec.Leg) : Nat := (rawResult c l).toNat

def NoGainCap (c : Chain) (pid dex : Pubkey) (todo : List Pubkey) : Prop :=
  ∀ k, MarketOf c pid dex k →
    (marketAt c k).totalPosPnl.toNat + heldIn c todo k (openResult c) ≤ most

theorem result_toNat_le_openResult (c : Chain) (l : Rec.Leg) :
    (result c l).toNat ≤ openResult c l := by
  by_cases h_case_3 : l.side = SIDE_FLAT
  ·
    simp_all only [result, PortfolioText.resultOf, ↓reduceIte, Int.toNat_zero, openResult,
      rawResult, Std.le_refl]
  · simp_all only [result, PortfolioText.resultOf, ↓reduceIte, openResult, rawResult, Int.toNat_le,
      Int.ofNat_toNat]
    (omega)

theorem result_eq_rawResult {c : Chain} {l : Rec.Leg}
    (fit : -(most : Int) ≤ rawResult c l)
    (cap : (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most)
    (le : l.posPnl.toNat ≤ (marketAt c l.market).totalPosPnl.toNat) :
    result c l = rawResult c l := by
  by_cases h_case_7 : l.side = SIDE_FLAT
  ·
    simp_all only [rawResult, ↓reduceIte, Int.neg_le_zero_iff, Int.natCast_nonneg, openResult,
      Int.toNat_zero, Nat.add_zero, result, PortfolioText.resultOf]
  · simp_all only [rawResult, ↓reduceIte, openResult, result, PortfolioText.resultOf,
      Nat.max_eq_left]
    (omega)

theorem nat_mem_le_sum {α : Type} (f : α → Nat) {x : α} {ls : List α} (hx : x ∈ ls) :
    f x ≤ (ls.map f).sum := by
  set_option tactic.hygienic false in induction ls
  · simp_all only [List.not_mem_nil]
  · simp_all only [List.mem_cons, List.map_cons, List.sum_cons]
    (grind [Nat.le_trans])

theorem refresh_each_owed_le (r : Call IxOp.refreshLeg) (happ : r.Happened)
    {l : Rec.Leg} (member : l ∈ r.mine) :
    (marketAt r.after l.market).totalPosPnl.toNat ≤
      (r.m l).totalPosPnl.toNat + openResult r.c l := by
  have b_eq :
    ∀ {q : Impl.Portfolio.Position} {paidIn lock : Nat},
      Proofs.Portfolio.BookedTo (Proofs.PortfolioMoney.at_ r l) q paidIn lock →
        q.pool.owed.toNat + l.posPnl.toNat +
            Proofs.Portfolio.paidOf (Proofs.PortfolioMoney.at_ r l) =
          (r.m l).totalPosPnl.toNat + Proofs.Portfolio.gainOf (Proofs.PortfolioMoney.at_ r l) :=
    by
    intro q
    intro paidIn
    intro lock
    intro _
    rename_i a
    have fwd :
      q.pool.cash.toNat =
          (PortfolioMoney.at_ r l).pool.cash.toNat +
              (paidIn - min paidIn (PortfolioMoney.at_ r l).pool.lent.toNat) -
            Portfolio.paidOf (PortfolioMoney.at_ r l) ∧
        q.pool.crossMarginBuffer.toNat +
              (Portfolio.paidOf (PortfolioMoney.at_ r l) -
                ((PortfolioMoney.at_ r l).pool.cash.toNat +
                  (paidIn - min paidIn (PortfolioMoney.at_ r l).pool.lent.toNat))) =
            (PortfolioMoney.at_ r l).pool.crossMarginBuffer.toNat +
              min paidIn (PortfolioMoney.at_ r l).pool.lent.toNat ∧
          q.pool.lent.toNat + min paidIn (PortfolioMoney.at_ r l).pool.lent.toNat =
              (PortfolioMoney.at_ r l).pool.lent.toNat +
                (Portfolio.paidOf (PortfolioMoney.at_ r l) -
                  ((PortfolioMoney.at_ r l).pool.cash.toNat +
                    (paidIn - min paidIn (PortfolioMoney.at_ r l).pool.lent.toNat))) ∧
            q.pool.owed.toNat + (PortfolioMoney.at_ r l).trader.unpaid.toNat +
                Portfolio.paidOf (PortfolioMoney.at_ r l) =
              (PortfolioMoney.at_ r l).pool.owed.toNat +
                Portfolio.gainOf (PortfolioMoney.at_ r l) :=
      bookedTo_pool a
    simp_all only [at_pool, at_unpaid]
  have m_owed :
    ∀ (m : Rec.Market) (p : Impl.Settle.Pool),
      (Proofs.PortfolioMarkets.withPool m p).totalPosPnl = p.owed :=
    by
    intro m
    intro p
    rfl
  have same_gain : Proofs.Portfolio.gainOf (Proofs.PortfolioMoney.at_ r l) = r.gain l := by
    simp_all only [PortfolioMoney.gain_eq, Call.gain]
  have res_le : (r.result l).toNat ≤ openResult r.c l :=
    by
    simp_all only [Call.gain, call_result_eq, Int.toNat_le]
    apply
      (by simpa [Call.gain] using @result_toNat_le_openResult :
        ∀ (c : Chain) (l : Rec.Leg), result c l ≤ (↑(openResult c l) : Int))
  set_option tactic.hygienic false in
    cases h_case_14 : (Proofs.PortfolioMoney.refresh_each happ).2 l member
  simp_all only [Call.gain, Int.toNat_le, and_self, ge_iff_le]
  obtain ⟨w, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  have fwd :
    w.pool.owed.toNat + l.posPnl.toNat + Portfolio.paidOf (PortfolioMoney.at_ r l) =
      (r.m l).totalPosPnl.toNat + ((↑l.posPnl.toNat : Int) + r.result l).toNat :=
    b_eq right
  simp_all only
  (omega)

theorem marketAt_eq_of_acct {c c' : Chain} {k : Pubkey}
    (h : c'.acctOrEmpty k = c.acctOrEmpty k) : marketAt c' k = marketAt c k := by
  simp_all only [marketAt]

theorem refreshCall_owed_le {c : Chain} {pid dex vault p : Pubkey}
    (h : Exit.Holder c pid dex vault p) (happ : (refreshCall h).Happened)
    {l : Rec.Leg} (hl : l ∈ positions c p) :
    (marketAt (refreshCall h).after l.market).totalPosPnl.toNat ≤
      (marketAt c l.market).totalPosPnl.toNat + openResult c l := by
  have fwd : (refreshCall h).c = c := refreshCall_c h
  have fwd_1 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
  simp_all only [refreshCall_c, refreshCall_portfolio]
  (grind [Call.m, refresh_each_owed_le, call_mine, refreshCall_c, refreshCall_portfolio])

theorem list_filter_map_sum_congr {f g : Rec.Leg → Nat} {p : Rec.Leg → Bool} {ls : List Rec.Leg}
    (h : ∀ l ∈ ls, f l = g l) :
    ((ls.filter p).map f).sum = ((ls.filter p).map g).sum := by
  set_option tactic.hygienic false in induction ls
  ·
    simp_all only [List.not_mem_nil, false_implies, implies_true, List.filter_nil, List.map_nil,
      List.sum_nil]
  · simp_all only [List.mem_cons, or_true, implies_true, forall_const, forall_eq_or_imp]
    obtain ⟨left, right⟩ := h
    (grind [])

theorem list_pub_map_sum_congr {f g : Pubkey → Nat} {ps : List Pubkey}
    (h : ∀ q ∈ ps, f q = g q) :
    (ps.map f).sum = (ps.map g).sum := by
  set_option tactic.hygienic false in induction ps
  · simp_all only [List.not_mem_nil, false_implies, implies_true, List.map_nil, List.sum_nil]
  ·
    simp_all only [List.mem_cons, or_true, implies_true, forall_const, forall_eq_or_imp,
      List.map_cons, List.sum_cons]

theorem leg_le_market_filter_sum {c : Chain} {p k : Pubkey} (f : Rec.Leg → Nat)
    {l : Rec.Leg} (hl : l ∈ positions c p) (hlm : l.market = k) :
    f l ≤ (((positions c p).filter (·.market = k)).map f).sum := by
  have mem : l ∈ (positions c p).filter (·.market = k) :=
    by
    have h_use := hl
    have h_use_1 := hlm
    subst hlm
    simp_all only [List.mem_filter, decide_true, and_self]
  have h_use := nat_mem_le_sum f mem
  subst hlm
  simp_all only [List.mem_filter, decide_true, and_self]

theorem sum_le_heldIn {c : Chain} {p k : Pubkey} {todo : List Pubkey} (f : Rec.Leg → Nat)
    (hp : p ∈ todo) :
    (((positions c p).filter (·.market = k)).map f).sum ≤ heldIn c todo k f := by
  have h_use := nat_mem_le_sum (fun q => (((positions c q).filter (·.market = k)).map f).sum) hp
  simp_all only [heldIn]

theorem refreshCall_totalPosPnl_le_in {c : Chain} {pid dex vault p : Pubkey}
    (h : Exit.Holder c pid dex vault p) (happ : (refreshCall h).Happened)
    {k : Pubkey} {l : Rec.Leg} (hl : l ∈ positions c p) (hlm : l.market = k) :
    (marketAt (refreshCall h).after k).totalPosPnl.toNat ≤
      (marketAt c k).totalPosPnl.toNat + (((positions c p).filter (·.market = k)).map (openResult c)).sum := by
  have le1 :
    (marketAt (refreshCall h).after k).totalPosPnl.toNat ≤
      (marketAt c k).totalPosPnl.toNat + openResult c l :=
    by
    have h_use := refreshCall_owed_le h happ hl
    have h_use_1 := hlm
    subst hlm
    simp_all only
  have le2 : openResult c l ≤ (((positions c p).filter (·.market = k)).map (openResult c)).sum :=
    by
    have h_use := leg_le_market_filter_sum (openResult c) hl hlm
    subst hlm
    simp_all only
  have h_use := Nat.le_trans le1 (Nat.add_le_add_left le2 _)
  subst hlm
  simp_all only

theorem refreshCall_totalPosPnl_le_out {c : Chain} {pid dex vault p : Pubkey}
    (h : Exit.Holder c pid dex vault p) (ok : (refreshCall h).ok)
    {k : Pubkey} (mk : MarketOf c pid dex k) (notMem : k ∉ Exit.keysOf c p) :
    (marketAt (refreshCall h).after k).totalPosPnl.toNat ≤
      (marketAt c k).totalPosPnl.toNat + (((positions c p).filter (·.market = k)).map (openResult c)).sum := by
  have eq1 : (refreshCall h).after.acctOrEmpty k = c.acctOrEmpty k :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        MarketOf (refreshCall h).c (refreshCall h).pid (refreshCall h).dex.key x_0 →
          ¬x_0 ∈ Exit.keysOf (refreshCall h).c (refreshCall h).portfolio.key →
            (Attempt.after (refreshCall h)).acctOrEmpty x_0 = (refreshCall h).c.acctOrEmpty x_0 :=
      call_acct_not_in_keys (refreshCall h) (refreshCall_holder h) (refreshCall_keys h) ok
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    have fwd_3 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid, refreshCall_portfolio,
      not_false_eq_true]
  have h_use := marketAt_eq_of_acct eq1
  simp_all only [Nat.le_add_right]

theorem refreshCall_totalPosPnl_le {c : Chain} {pid dex vault p : Pubkey}
    (h : Exit.Holder c pid dex vault p) (ok : (refreshCall h).ok)
    (k : Pubkey) (mk : MarketOf c pid dex k) :
    (marketAt (refreshCall h).after k).totalPosPnl.toNat ≤
      (marketAt c k).totalPosPnl.toNat + (((positions c p).filter (·.market = k)).map (openResult c)).sum := by
  have happ : (refreshCall h).Happened :=
    by
    have h_use := h.ready.sane
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid, Call.Happened, and_self]
  have ex : (∃ l ∈ positions c p, l.market = k) ∨ k ∉ Exit.keysOf c p :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ Exit.keysOf c p → ∃ (l : Rec.Leg), l ∈ positions c p ∧ l.market = x_0 :=
      h.mem_keys
    (grind [])
  have h_use :
    ∀ {x_0 : Rec.Leg} {x_1 : Pubkey},
      x_0 ∈ positions c p →
        x_0.market = x_1 →
          (marketAt (Attempt.after (refreshCall h)) x_1).totalPosPnl.toNat ≤
            (marketAt c x_1).totalPosPnl.toNat +
              (List.map (openResult c)
                  (List.filter (fun (x : Rec.Leg) => decide (x.market = x_1))
                    (positions c p))).sum :=
    refreshCall_totalPosPnl_le_in h happ
  have h_use_1 := refreshCall_totalPosPnl_le_out h ok mk
  set_option tactic.hygienic false in cases h_case_31 : ex
  · subst h_case_31
    simp_all only [forall_apply_eq_imp_iff, ge_iff_le]
    obtain ⟨w, h_1⟩ := h_1
    obtain ⟨left, right⟩ := h_1
    subst right
    simp_all only [implies_true]
  · subst h_case_31
    have fwd :
      (marketAt (Attempt.after (refreshCall h)) k).totalPosPnl.toNat ≤
        (marketAt c k).totalPosPnl.toNat +
          (List.map (openResult c)
              (List.filter (fun (x : Rec.Leg) => decide (x.market = k)) (positions c p))).sum :=
      h_use_1 h_1
    simp_all only [forall_apply_eq_imp_iff, not_false_eq_true, imp_self]

theorem heldIn_cons (c : Chain) (p : Pubkey) (rest : List Pubkey) (mkt : Pubkey) (f : Rec.Leg → Nat) :
    heldIn c (p :: rest) mkt f =
      (((positions c p).filter (·.market = mkt)).map f).sum + heldIn c rest mkt f := by
  simp_all only [heldIn, List.map_cons, List.sum_cons]

theorem openResult_eq_of_index {c c' : Chain} {l : Rec.Leg}
    (idx : index (marketAt c' l.market) l.side = index (marketAt c l.market) l.side) :
    openResult c' l = openResult c l := by
  simp_all only [openResult, rawResult]

theorem positions_filter_openResult_eq {c c1 : Chain} {r k : Pubkey}
    (hp : positions c1 r = positions c r)
    (hi : ∀ l ∈ positions c r, openResult c1 l = openResult c l) :
    (((positions c1 r).filter (·.market = k)).map (openResult c1)).sum =
      (((positions c r).filter (·.market = k)).map (openResult c)).sum := by
  have h_use :
    ∀ {x_0 : Rec.Leg → Bool},
      (List.map (openResult c1) (List.filter x_0 (positions c r))).sum =
        (List.map (openResult c) (List.filter x_0 (positions c r))).sum :=
    list_filter_map_sum_congr hi
  simp_all only

theorem heldIn_openResult_move_one {c c1 : Chain} {pid dex p r k : Pubkey}
    (sane : Sane c pid dex) (ne : r ≠ p) (isR : PortfolioOf c pid dex r)
    (mv : Exit.Move c c1 pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s) :
    (((positions c1 r).filter (·.market = k)).map (openResult c1)).sum =
      (((positions c r).filter (·.market = k)).map (openResult c)).sum := by
  have pos_eq : positions c1 r = positions c r :=
    by
    have h_use := mv.others
    have h_use_1 := isR
    have h_use_2 := ne
    have fwd : c1.acctOrEmpty r = c.acctOrEmpty r := h_use r ne isR
    have fwd_1 : positions c1 r = positions c r := positions_eq_of_acct fwd
    simp_all only [ne_eq, not_false_eq_true]
  have idx_all : ∀ l ∈ positions c r, openResult c1 l = openResult c l :=
    by
    intro l
    intro _
    have h_use := idx
    have h_use_1 := sane
    have h_use_2 := isR
    rename_i a
    have fwd : MarketOf c pid dex l.market := sane_leg_market sane isR a
    simp_all only [ne_eq, implies_true]
    (grind [openResult_eq_of_index, sane_leg_market])
  have h_use :
    ∀ {x_0 : Pubkey},
      (List.map (openResult c1)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0)) (positions c1 r))).sum =
        (List.map (openResult c)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0)) (positions c r))).sum :=
    positions_filter_openResult_eq pos_eq idx_all
  simp_all only [ne_eq]

theorem heldIn_openResult_move_cons {c c1 : Chain} {pid dex p : Pubkey} (head : Pubkey) (tail : List Pubkey)
    (sane : Sane c pid dex) (neH : head ≠ p) (isH : PortfolioOf c pid dex head)
    (mv : Exit.Move c c1 pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (ih : ∀ (k : Pubkey), heldIn c1 tail k (openResult c1) = heldIn c tail k (openResult c)) (k : Pubkey) :
    heldIn c1 (head :: tail) k (openResult c1) = heldIn c (head :: tail) k (openResult c) := by
  have h1 :
    (((positions c1 head).filter (·.market = k)).map (openResult c1)).sum =
      (((positions c head).filter (·.market = k)).map (openResult c)).sum :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        (List.map (openResult c1)
              (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0))
                (positions c1 head))).sum =
          (List.map (openResult c)
              (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0))
                (positions c head))).sum :=
      heldIn_openResult_move_one sane neH isH mv idx
    simp_all only [ne_eq, heldIn]
  have h_use := ih k
  simp_all only [ne_eq, heldIn, List.map_cons, List.sum_cons]

theorem heldIn_openResult_move_cons_k {c c1 : Chain} {pid dex p k : Pubkey} (head : Pubkey) (tail : List Pubkey)
    (sane : Sane c pid dex) (neH : head ≠ p) (isH : PortfolioOf c pid dex head)
    (notMemT : p ∉ tail) (isT : ∀ r ∈ tail, PortfolioOf c pid dex r)
    (mv : Exit.Move c c1 pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (ih : p ∉ tail → (∀ r ∈ tail, PortfolioOf c pid dex r) →
      heldIn c1 tail k (openResult c1) = heldIn c tail k (openResult c)) :
    heldIn c1 (head :: tail) k (openResult c1) = heldIn c (head :: tail) k (openResult c) := by
  have h_ih : heldIn c1 tail k (openResult c1) = heldIn c tail k (openResult c) :=
    by
    have h_use := ih notMemT isT
    simp_all only [ne_eq, not_false_eq_true, implies_true, heldIn, forall_const]
  have h1 :
    (((positions c1 head).filter (·.market = k)).map (openResult c1)).sum =
      (((positions c head).filter (·.market = k)).map (openResult c)).sum :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        (List.map (openResult c1)
              (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0))
                (positions c1 head))).sum =
          (List.map (openResult c)
              (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0))
                (positions c head))).sum :=
      heldIn_openResult_move_one sane neH isH mv idx
    simp_all only [ne_eq, not_false_eq_true, implies_true, heldIn, forall_const]
  have h_use := h_ih
  simp_all only [ne_eq, not_false_eq_true, implies_true, heldIn, forall_const, List.map_cons,
    List.sum_cons]

theorem heldIn_openResult_move_one_sym {c c1 : Chain} {pid dex p r k : Pubkey}
    (sane : Sane c pid dex) (ne : p ≠ r) (isR : PortfolioOf c pid dex r)
    (mv : Exit.Move c c1 pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s) :
    (((positions c1 r).filter (·.market = k)).map (openResult c1)).sum =
      (((positions c r).filter (·.market = k)).map (openResult c)).sum := by
  have h_use :
    ∀ {x_0 : Pubkey},
      (List.map (openResult c1)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0)) (positions c1 r))).sum =
        (List.map (openResult c)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0)) (positions c r))).sum :=
    heldIn_openResult_move_one sane ne.symm isR mv idx
  simp_all only [ne_eq]

theorem heldIn_openResult_move_aux {c c1 : Chain} {pid dex p k : Pubkey}
    (sane : Sane c pid dex) (mv : Exit.Move c c1 pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s) :
    ∀ (rest : List Pubkey), p ∉ rest → (∀ r ∈ rest, PortfolioOf c pid dex r) →
    heldIn c1 rest k (openResult c1) = heldIn c rest k (openResult c) := by
  intro rest
  intro _
  intro _
  set_option tactic.hygienic false in induction rest
  ·
    simp_all only [List.not_mem_nil, not_false_eq_true, false_implies, implies_true,
      heldIn, List.map_nil, List.sum_nil]
  · rename_i a a_1
    simp_all only [or_true, implies_true, heldIn, forall_const, not_or, forall_eq_or_imp,
      List.mem_cons, List.map_cons, List.sum_cons, not_false_eq_true, Nat.add_right_cancel_iff]
    obtain ⟨left, right⟩ := a
    obtain ⟨left_1, right_1⟩ := a_1
    have fwd :
      (List.map (openResult c1)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = head)) (positions c1 head))).sum =
        (List.map (openResult c)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = head)) (positions c head))).sum :=
      heldIn_openResult_move_one_sym sane left left_1 mv idx
    have fwd_1 :
      (List.map (openResult c1)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = p)) (positions c1 head))).sum =
        (List.map (openResult c)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = p)) (positions c head))).sum :=
      heldIn_openResult_move_one_sym sane left left_1 mv idx
    have fwd_2 :
      (List.map (openResult c1)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = dex)) (positions c1 head))).sum =
        (List.map (openResult c)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = dex)) (positions c head))).sum :=
      heldIn_openResult_move_one_sym sane left left_1 mv idx
    have fwd_3 :
      (List.map (openResult c1)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = pid)) (positions c1 head))).sum =
        (List.map (openResult c)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = pid)) (positions c head))).sum :=
      heldIn_openResult_move_one_sym sane left left_1 mv idx
    have fwd_4 :
      (List.map (openResult c1)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = k)) (positions c1 head))).sum =
        (List.map (openResult c)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = k)) (positions c head))).sum :=
      heldIn_openResult_move_one_sym sane left left_1 mv idx
    simp_all only

theorem heldIn_openResult_move {c c1 : Chain} {pid dex p : Pubkey} {rest : List Pubkey} {k : Pubkey}
    (sane : Sane c pid dex) (notMem : p ∉ rest) (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (mv : Exit.Move c c1 pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s) :
    heldIn c1 rest k (openResult c1) = heldIn c rest k (openResult c) := by
  have h_use :
    ∀ {x_0 : Pubkey}, heldIn c1 rest x_0 (openResult c1) = heldIn c rest x_0 (openResult c) :=
    heldIn_openResult_move_aux sane mv idx rest notMem restAre
  simp_all only

theorem noGainCap_step {c : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey}
    (h : Exit.Holder c pid dex vault p) (ok : (refreshCall h).ok)
    (notMem : p ∉ rest) (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (mv : Exit.Move c (refreshCall h).after pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt (refreshCall h).after k) s = index (marketAt c k) s)
    (cap : NoGainCap c pid dex (p :: rest)) :
    NoGainCap (refreshCall h).after pid dex rest := by
  intro k
  intro _
  have old_mk : ∀ k, MarketOf (refreshCall h).after pid dex k → MarketOf c pid dex k :=
    by
    intro k
    intro _
    have h_use := mv.back
    rename_i k_1 a a_1
    have fwd : MarketOf c pid dex k := h_use k a_1
    have fwd_1 : MarketOf c pid dex k_1 := h_use k_1 a
    simp_all only [NoGainCap, heldIn_cons]
  have h_use := h.ready.sane
  rename_i a
  have fwd : MarketOf c pid dex k := old_mk k a
  have fwd_1 :
    heldIn (Attempt.after (refreshCall h)) rest vault (openResult (Attempt.after (refreshCall h))) =
      heldIn c rest vault (openResult c) :=
    heldIn_openResult_move h_use notMem restAre mv idx
  have fwd_2 :
    heldIn (Attempt.after (refreshCall h)) rest p (openResult (Attempt.after (refreshCall h))) =
      heldIn c rest p (openResult c) :=
    heldIn_openResult_move h_use notMem restAre mv idx
  have fwd_3 :
    heldIn (Attempt.after (refreshCall h)) rest pid (openResult (Attempt.after (refreshCall h))) =
      heldIn c rest pid (openResult c) :=
    heldIn_openResult_move h_use notMem restAre mv idx
  have fwd_4 :
    heldIn (Attempt.after (refreshCall h)) rest dex (openResult (Attempt.after (refreshCall h))) =
      heldIn c rest dex (openResult c) :=
    heldIn_openResult_move h_use notMem restAre mv idx
  have fwd_5 :
    heldIn (Attempt.after (refreshCall h)) rest k (openResult (Attempt.after (refreshCall h))) =
      heldIn c rest k (openResult c) :=
    heldIn_openResult_move h_use notMem restAre mv idx
  simp_all only [NoGainCap, heldIn_cons, ge_iff_le]
  have fwd_6 : MarketOf c pid dex k := old_mk k a
  simp_all only
  (grind [NoGainCap, refreshCall_totalPosPnl_le, heldIn_cons, heldIn_openResult_move])

theorem worthNow_eq_of_noGainCap {c c1 : Chain} {pid dex p : Pubkey}
    (sane : Sane c pid dex) (sane1 : Sane c1 pid dex)
    (isP : PortfolioOf c pid dex p) (isP1 : PortfolioOf c1 pid dex p)
    (same : c1.acctOrEmpty p = c.acctOrEmpty p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (fit : ∀ l ∈ positions c p, -(most : Int) ≤ rawResult c l)
    (cap : ∀ l ∈ positions c p, (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most)
    (cap1 : ∀ l ∈ positions c1 p, (marketAt c1 l.market).totalPosPnl.toNat + openResult c1 l ≤ most) :
    worthNow c1 p = worthNow c p := by
  have pos_eq : positions c1 p = positions c p :=
    by
    have fwd : positions c1 p = positions c p := positions_eq_of_acct same
    simp_all only
  have money_eq : money c1 p = money c p :=
    by
    have fwd : money c1 p = money c p := money_eq_of_acct same
    simp_all only
  have raw_eq : ∀ l ∈ positions c p, rawResult c1 l = rawResult c l :=
    by
    intro l
    intro _
    have h_use := idx
    rename_i a
    have fwd : (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most := cap l a
    have fwd_1 : -(↑most : Int) ≤ rawResult c l := fit l a
    have fwd_2 : MarketOf c pid dex l.market := sane_leg_market sane isP a
    simp_all only [implies_true, rawResult]
  have res0 : ∀ l ∈ positions c p, result c l = rawResult c l :=
    by
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Rec.Leg},
        x_0 ∈ positions c p →
          x_0.posPnl.toNat ≤ (marketAt c x_0.market).totalPosPnl.toNat ∧
            (x_0.rawBasis.toNat = 0 ∨ (sideUnits x_0 (marketAt c x_0.market)).toNat ≠ 0) :=
      Proofs.PortfolioMoney.held sane isP
    rename_i a
    have fwd : (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most := cap l a
    have fwd_1 : -(↑most : Int) ≤ rawResult c l := fit l a
    have fwd_2 : rawResult c1 l = rawResult c l := raw_eq l a
    have fwd_3 : List.map (rawResult c1) (positions c p) = List.map (rawResult c) (positions c p) :=
      List.map_congr_left raw_eq
    have fwd_4 :
      l.posPnl.toNat ≤ (marketAt c l.market).totalPosPnl.toNat ∧
        (l.rawBasis.toNat = 0 ∨ (sideUnits l (marketAt c l.market)).toNat ≠ 0) :=
      h_use a
    simp_all only [ne_eq, List.map_congr_left, and_self, result_eq_rawResult]
  have res1 : ∀ l ∈ positions c p, result c1 l = rawResult c1 l :=
    by
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Rec.Leg},
        x_0 ∈ positions c1 p →
          x_0.posPnl.toNat ≤ (marketAt c1 x_0.market).totalPosPnl.toNat ∧
            (x_0.rawBasis.toNat = 0 ∨ (sideUnits x_0 (marketAt c1 x_0.market)).toNat ≠ 0) :=
      Proofs.PortfolioMoney.held sane1 isP1
    rename_i a
    have fwd : (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most := cap l a
    have fwd_1 : -(↑most : Int) ≤ rawResult c l := fit l a
    have fwd_2 : rawResult c1 l = rawResult c l := raw_eq l a
    have fwd_3 : result c l = rawResult c l := res0 l a
    have fwd_4 : List.map (rawResult c1) (positions c p) = List.map (rawResult c) (positions c p) :=
      List.map_congr_left raw_eq
    have fwd_5 : List.map (result c) (positions c p) = List.map (rawResult c) (positions c p) :=
      List.map_congr_left res0
    simp_all only [ne_eq, List.map_congr_left, List.map_inj_left, implies_true, result_eq_rawResult]
  have bk_eq : ∀ l ∈ positions c p, booked c1 l = booked c l :=
    by
    intro l
    intro _
    have h_use := res0
    have h_use_1 := res1
    have h_use_2 := raw_eq
    rename_i a
    have fwd : (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most := cap l a
    have fwd_1 : -(↑most : Int) ≤ rawResult c l := fit l a
    have fwd_2 : rawResult c1 l = rawResult c l := raw_eq l a
    have fwd_3 : result c l = rawResult c l := res0 l a
    have fwd_4 : result c1 l = rawResult c1 l := res1 l a
    have fwd_5 : List.map (result c1) (positions c p) = List.map (rawResult c1) (positions c p) :=
      List.map_congr_left res1
    have fwd_6 : List.map (rawResult c1) (positions c p) = List.map (rawResult c) (positions c p) :=
      List.map_congr_left raw_eq
    have fwd_7 : List.map (result c) (positions c p) = List.map (rawResult c) (positions c p) :=
      List.map_congr_left res0
    simp_all only [implies_true, List.map_inj_left, List.map_congr_left, booked]
  have fwd : List.map (booked c1) (positions c p) = List.map (booked c) (positions c p) :=
    List.map_congr_left bk_eq
  have fwd_1 : List.map (result c1) (positions c p) = List.map (rawResult c1) (positions c p) :=
    List.map_congr_left res1
  have fwd_2 : List.map (rawResult c1) (positions c p) = List.map (rawResult c) (positions c p) :=
    List.map_congr_left raw_eq
  have fwd_3 : List.map (result c) (positions c p) = List.map (rawResult c) (positions c p) :=
    List.map_congr_left res0
  simp_all only [List.map_congr_left, List.map_inj_left, implies_true, worthNow]

theorem booked_sum_eq (c : Chain) (ls : List Rec.Leg) :
    (ls.map (booked c)).sum = ((ls.map (·.posPnl.toNat)).sum : Int) + (ls.map (result c)).sum := by
  set_option tactic.hygienic false in induction ls
  · simp_all only [List.map_nil, List.sum_nil, Int.add_zero]
  · simp_all only [List.map_cons, booked, List.sum_cons]
    (omega)

theorem worthNow_refresh_settled {c c1 : Chain} {p : Pubkey}
    (settled1 : ∀ l ∈ sided c1 p, l.entryK = index (marketAt c1 l.market) l.side)
    (worthEq : (money c1 p : Int) + ((positions c1 p).map (·.posPnl.toNat)).sum =
      money c p + ((positions c p).map (·.posPnl.toNat)).sum + ((positions c p).map (result c)).sum) :
    worthNow c1 p = worthNow c p := by
  have w1 : worthNow c1 p = money c1 p + ((positions c1 p).map (·.posPnl.toNat)).sum :=
    by
    have fwd :
      worthNow c1 p =
        HAdd.hAdd (α := Int) (↑(money c1 p) : Int)
          (↑(List.sum (List.map (fun (x : Rec.Leg) => x.posPnl.toNat) (positions c1 p))) : Int) :=
      settled_worthNow_eq settled1
    simp_all only [Int.add_assoc, worthNow, booked_sum_eq, list_map_natCast_sum]
  simp_all only [Int.add_assoc, worthNow, booked_sum_eq, list_map_natCast_sum]

theorem refresh_one_cap {c : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey}
    (h : Exit.Holder c pid dex vault p) (pays : PaysOwnLosses c p)
    (notMem : p ∉ rest) (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (cap : NoGainCap c pid dex (p :: rest)) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c' pid dex vault ∧ Exit.Move c c' pid dex p ∧ Exit.Legs c' p ∧ UpToDate c' p ∧
      (∀ k, LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes c' pid dex k) ∧
      (∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s) ∧
      (∀ k, MarketOf c pid dex k → (marketAt c' k).status = (marketAt c k).status) ∧
      (∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
      (∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
        l.side = l'.side ∧ l.rawBasis = l'.rawBasis) ∧
      NoGainCap c' pid dex rest ∧ worthNow c' p = worthNow c p := by
  have ok : (refreshCall h).ok :=
    by
    have fwd : Attempt.ok (refreshCall h) := refreshCall_ok h pays
    simp_all only
  have none : ∀ l ∈ (refreshCall h).mine, ¬(refreshCall h).Broke l :=
    by
    intro l
    intro _
    rename_i a
    apply Not.intro
    intro a_1
    have fwd : ¬(refreshCall h).Broke l := refreshCall_not_broke h pays l a
    simp_all only
  have happ : (refreshCall h).Happened :=
    by
    have h_use := h.ready.sane
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid, Call.Happened, and_self]
  have mv :
    Exit.Ready (refreshCall h).after pid dex vault ∧
      Exit.Move c (refreshCall h).after pid dex p ∧ Exit.Legs (refreshCall h).after p :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 :
      List.map (fun (x : AttemptAccount Rec.Market) => x.key) (refreshCall h).markets =
        Exit.keysOf c p :=
      refreshCall_keys h
    have fwd_3 : (refreshCall h).pid = pid := refreshCall_pid h
    have fwd_4 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    have fwd_5 : Exit.KeepsCounts := @Exit.keepsCounts
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_keys, refreshCall_pid,
      refreshCall_portfolio]
    (grind [Call.isRefresh, Exit.moved, Exit.keepsCounts, refreshCall_c, refreshCall_pid,
        refreshCall_dex, refreshCall_portfolio, refreshCall_keys, refreshCall_step])
  have up : UpToDate (refreshCall h).after p :=
    by
    have fwd : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    have fwd_1 : PortfolioText.UpToDateAfterwards := @PortfolioThen.upToDateAfterwards
    simp_all only [refreshCall_portfolio, PortfolioText.UpToDateAfterwards, Call.isRefresh]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [PortfolioText.UpToDateAfterwards, Call.isRefresh,
        Proofs.PortfolioThen.upToDateAfterwards, refreshCall_portfolio, refreshCall_step])
  have owes :
    ∀ k,
      LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes (refreshCall h).after pid dex k :=
    by
    intro k
    intro _
    intro _
    have h_use := h.ready.sane
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_pid]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [Call.isRefresh, Lent.portfolio_owes, refreshCall_c, refreshCall_pid, refreshCall_step])
  have idx :
    ∀ k,
      MarketOf c pid dex k →
        ∀ s, index (marketAt (refreshCall h).after k) s = index (marketAt c k) s :=
    by
    intro k
    intro _
    intro s
    simp_all only [not_false_eq_true, implies_true, refreshCall_index]
  have st :
    ∀ k, MarketOf c pid dex k → (marketAt (refreshCall h).after k).status = (marketAt c k).status :=
    by
    intro k
    intro _
    simp_all only [not_false_eq_true, implies_true, refreshCall_status]
  have stay1 :
    ∀ l ∈ sided c p,
      ∃ l' ∈ positions (refreshCall h).after p,
        l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro l
    intro _
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [refreshCall_c, refreshCall_portfolio]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [call_positions_stay_fwd, refreshCall_c, refreshCall_portfolio, refreshCall_step])
  have stay2 :
    ∀ l' ∈ positions (refreshCall h).after p,
      ∃ l ∈ positions c p,
        l.marketId = l'.marketId ∧
          l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    by
    intro l'
    intro _
    rename_i a
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    have fwd :
      ∃ (l : Rec.Leg),
        l ∈ positions c p ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      refreshCall_stay_bwd h happ l' a
    simp_all only
  have worth :
    (money (refreshCall h).after p : Int) +
        ((positions (refreshCall h).after p).map (·.posPnl.toNat)).sum =
      money c p + ((positions c p).map (·.posPnl.toNat)).sum +
        ((positions c p).map (result c)).sum :=
    by simp_all only [not_false_eq_true, implies_true, refreshCall_worth]
  have cap1 : NoGainCap (refreshCall h).after pid dex rest :=
    by
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [noGainCap_step, refreshCall_step])
  have w_eq : worthNow (refreshCall h).after p = worthNow c p :=
    by
    have set1 :
      ∀ l ∈ sided (refreshCall h).after p,
        l.entryK = index (marketAt (refreshCall h).after l.market) l.side :=
      by
      intro l
      intro _
      simp_all only [Exit.Legs, ne_eq, sided, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not,
        Bool.not_true, decide_eq_false_iff_not, and_imp, not_false_eq_true]
    have fwd : worthNow (Attempt.after (refreshCall h)) p = worthNow c p :=
      worthNow_refresh_settled set1 worth
    simp_all only []
  obtain ⟨left, right⟩ := mv
  obtain ⟨left_1, right⟩ := right
  (grind [refreshCall_step])

theorem noGainCap_leg_le {c : Chain} {pid dex p : Pubkey} {todo : List Pubkey}
    (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) (hp : p ∈ todo)
    (cap : NoGainCap c pid dex todo) {l : Rec.Leg} (hl : l ∈ positions c p) :
    (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most := by
  have mk : MarketOf c pid dex l.market :=
    by
    have fwd : MarketOf c pid dex l.market := sane_leg_market sane isP hl
    simp_all only [NoGainCap]
  have le_sum :
    openResult c l ≤ (((positions c p).filter (·.market = l.market)).map (openResult c)).sum :=
    by
    have h_use := leg_le_market_filter_sum (openResult c) hl rfl
    simp_all only [NoGainCap]
  have sum_le :
    (((positions c p).filter (·.market = l.market)).map (openResult c)).sum ≤
      heldIn c todo l.market (openResult c) :=
    by
    have h_use :
      ∀ {x_0 : Pubkey} {x_1 : Chain},
        (List.map (openResult c)
              (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0)) (positions x_1 p))).sum ≤
          heldIn x_1 todo x_0 (openResult c) :=
      sum_le_heldIn (openResult c) hp
    simp_all only [NoGainCap]
  simp_all only [NoGainCap, ge_iff_le]
  (grind [NoGainCap])

theorem lossesFit_rawResult {c : Chain} {pid dex q : Pubkey}
    (_sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q)
    (fit : ∀ l ∈ positions c q, LossesFit c pid dex l.market)
    {l : Rec.Leg} (hl : l ∈ positions c q) : -(most : Int) ≤ rawResult c l := by
  have ne_h : l.side ≠ SIDE_FLAT → -(most : Int) ≤ rawResult c l :=
    by
    intro _
    have h_use := fit
    have fwd : LossesFit c pid dex l.market := fit l hl
    simp_all only [LossesFit, sided, ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, and_imp, rawResult, ↓reduceIte, ge_iff_le]
    apply fit
    · simp_all only
    · exact isQ
    · simp_all only
    · simp_all only [not_false_eq_true]
    · simp_all only
  by_cases h_case_45 : l.side = SIDE_FLAT
  · have fwd : LossesFit c pid dex l.market := fit l hl
    simp_all only [ne_eq, not_true_eq_false, rawResult, ↓reduceIte, Int.neg_le_zero_iff,
      Int.natCast_nonneg, implies_true]
  · have fwd : LossesFit c pid dex l.market := fit l hl
    have fwd_1 : -(↑most : Int) ≤ rawResult c l := ne_h h_case_45
    simp_all only [ne_eq, not_false_eq_true, rawResult, ↓reduceIte, forall_const]

theorem round_one_worth_cons_eq {c c1 c' : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey}
    (notMem : p ∉ rest) (isP : PortfolioOf c pid dex p)
    (mv1 : Exit.Move c c1 pid dex p) (legs1 : Exit.Legs c1 p)
    (w1 : worthNow c1 p = worthNow c p)
    (out : RoundOneOut c1 c' pid dex vault rest) :
    worthNow c' p = worthNow c p := by
  have isP1 : PortfolioOf c1 pid dex p :=
    by
    have h_use := mv1.portfolio
    simp_all only
  have same_acct : c'.acctOrEmpty p = c1.acctOrEmpty p :=
    by
    have h_use := out.untouched
    have fwd : c'.acctOrEmpty p = c1.acctOrEmpty p := h_use p notMem isP1
    have fwd_1 : money c' p = money c1 p := money_eq_of_acct fwd
    have fwd_2 : positions c' p = positions c1 p := positions_eq_of_acct fwd
    simp_all only [not_false_eq_true]
  have set1 : ∀ l ∈ sided c1 p, l.entryK = index (marketAt c1 l.market) l.side :=
    by
    intro l
    intro _
    have fwd : money c' p = money c1 p := money_eq_of_acct same_acct
    have fwd_1 : positions c' p = positions c1 p := positions_eq_of_acct same_acct
    simp_all only [Exit.Legs, ne_eq, sided, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, not_false_eq_true]
  have set' : ∀ l ∈ sided c' p, l.entryK = index (marketAt c' l.market) l.side :=
    by
    intro l
    intro _
    have h_use := out.settled p ((out.portfolios p).mpr isP1)
    rename_i a
    have fwd : money c' p = money c1 p := money_eq_of_acct same_acct
    have fwd_1 : positions c' p = positions c1 p := positions_eq_of_acct same_acct
    have fwd_2 : l.entryK = index (marketAt c' l.market) l.side := h_use l a
    simp_all only
  have w_eq1 : worthNow c1 p = money c1 p + ((positions c1 p).map (·.posPnl.toNat)).sum :=
    by
    have h_use := settled_worthNow_eq set1
    have fwd : money c' p = money c1 p := money_eq_of_acct same_acct
    have fwd_1 : positions c' p = positions c1 p := positions_eq_of_acct same_acct
    simp_all only
  have w_eq' : worthNow c' p = money c' p + ((positions c' p).map (·.posPnl.toNat)).sum :=
    by
    have h_use := settled_worthNow_eq set'
    have fwd : money c' p = money c1 p := money_eq_of_acct same_acct
    have fwd_1 : positions c' p = positions c1 p := positions_eq_of_acct same_acct
    simp_all only
  have fwd : money c' p = money c1 p := money_eq_of_acct same_acct
  have fwd_1 : positions c' p = positions c1 p := positions_eq_of_acct same_acct
  simp_all only

theorem round_one_worth_cons_ne {c c1 c' : Chain} {pid dex p q : Pubkey} {rest : List Pubkey}
    (ne : q ≠ p) (hq : q ∈ rest)
    (sane : Sane c pid dex) (sane1 : Sane c1 pid dex)
    (isQ : PortfolioOf c pid dex q) (mv1 : Exit.Move c c1 pid dex p)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (all : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ positions c r,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (cap : NoGainCap c pid dex (p :: rest)) (cap1 : NoGainCap c1 pid dex rest)
    (wRest : ∀ r ∈ rest, worthNow c' r = worthNow c1 r) :
    worthNow c' q = worthNow c q := by
  have isQ1 : PortfolioOf c1 pid dex q :=
    by
    have h_use := mv1.portfolio
    have fwd : worthNow c' q = worthNow c1 q := wRest q hq
    simp_all only [ne_eq]
  have same_acct : c1.acctOrEmpty q = c.acctOrEmpty q :=
    by
    have h_use := mv1.others
    have fwd : worthNow c' q = worthNow c1 q := wRest q hq
    have fwd_1 : c1.acctOrEmpty q = c.acctOrEmpty q := h_use q ne isQ
    simp_all only [ne_eq, not_false_eq_true]
  have fit_q : ∀ l ∈ positions c q, -(most : Int) ≤ rawResult c l :=
    by
    intro l
    intro _
    have h_use := all
    rename_i a
    have fwd :
      (marketAt c l.market).status = STATUS_ACTIVE ∧
        LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market :=
      all q isQ l a
    have fwd_1 : worthNow c' q = worthNow c1 q := wRest q hq
    simp_all only [ne_eq, ge_iff_le]
    have fwd_1 : worthNow c' q = worthNow c1 q := wRest q hq
    simp_all only
    obtain ⟨left, right⟩ := fwd
    obtain ⟨left_1, right⟩ := right
    apply Percolator.Core.Proofs.CrossMarginFull.lossesFit_rawResult
    · exact sane
    · exact isQ
    · intro l_1 a_1
      have fwd :
        (marketAt c l_1.market).status = STATUS_ACTIVE ∧
          LossesFit c pid dex l_1.market ∧ Lent.Owes c pid dex l_1.market :=
        all q isQ l_1 a_1
      simp_all only
    · simp_all only
  have cap_q :
    ∀ l ∈ positions c q, (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most :=
    by
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Rec.Leg},
        x_0 ∈ positions c q → (marketAt c x_0.market).totalPosPnl.toNat + openResult c x_0 ≤ most :=
      noGainCap_leg_le sane isQ (List.mem_cons_of_mem p hq) cap
    rename_i a
    have fwd :
      (marketAt c l.market).status = STATUS_ACTIVE ∧
        LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market :=
      all q isQ l a
    have fwd_1 : -(↑most : Int) ≤ rawResult c l := fit_q l a
    have fwd_2 : worthNow c' q = worthNow c1 q := wRest q hq
    have fwd_3 : (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most := h_use a
    simp_all only [ne_eq]
  have cap_q1 :
    ∀ l ∈ positions c1 q, (marketAt c1 l.market).totalPosPnl.toNat + openResult c1 l ≤ most :=
    by
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Rec.Leg},
        x_0 ∈ positions c1 q →
          (marketAt c1 x_0.market).totalPosPnl.toNat + openResult c1 x_0 ≤ most :=
      noGainCap_leg_le sane1 isQ1 hq cap1
    rename_i a
    have fwd : worthNow c' q = worthNow c1 q := wRest q hq
    have fwd_1 : worthNow c1 q = worthNow c q :=
      worthNow_eq_of_noGainCap sane sane1 isQ isQ1 same_acct idx1 fit_q cap_q @h_use
    have fwd_2 : (marketAt c1 l.market).totalPosPnl.toNat + openResult c1 l ≤ most := h_use a
    simp_all only [ne_eq]
  have h_use := wRest
  have fwd : worthNow c' q = worthNow c1 q := wRest q hq
  have fwd_1 : worthNow c1 q = worthNow c q :=
    worthNow_eq_of_noGainCap sane sane1 isQ isQ1 same_acct idx1 fit_q cap_q cap_q1
  simp_all only [ne_eq, implies_true]

theorem round_one_worth_cons_worth {c c1 c' : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey}
    (notMem : p ∉ rest) (sane : Sane c pid dex) (sane1 : Sane c1 pid dex)
    (isP : PortfolioOf c pid dex p) (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (mv1 : Exit.Move c c1 pid dex p) (legs1 : Exit.Legs c1 p)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (all : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ positions c r,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (cap : NoGainCap c pid dex (p :: rest)) (cap1 : NoGainCap c1 pid dex rest)
    (w1 : worthNow c1 p = worthNow c p)
    (out : RoundOneOut c1 c' pid dex vault rest)
    (wRest : ∀ r ∈ rest, worthNow c' r = worthNow c1 r) :
    ∀ q ∈ p :: rest, worthNow c' q = worthNow c q := by
  intro q
  intro _
  have w_p : worthNow c' p = worthNow c p :=
    by
    have h_use := round_one_worth_cons_eq notMem isP mv1 legs1 w1 out
    simp_all only [List.mem_cons]
  have w_rest : ∀ q ∈ rest, worthNow c' q = worthNow c q :=
    by
    intro q
    intro _
    have ne_p : ∀ q ∈ rest, q ≠ p := by
      intro q
      intro _
      have h_use := notMem
      rename_i q_2 a_1 a_2
      have fwd : PortfolioOf c pid dex q := restAre q a_2
      have fwd_1 : PortfolioOf c pid dex q_2 := restAre q_2 a_1
      have fwd_2 : worthNow c' q_2 = worthNow c1 q_2 := wRest q_2 a_1
      have fwd_3 : worthNow c' q = worthNow c1 q := wRest q a_2
      simp_all only [not_false_eq_true, List.mem_cons, ne_eq]
      have fwd : PortfolioOf c pid dex q := restAre q a_2
      have fwd_1 : PortfolioOf c pid dex q_2 := restAre q_2 a_1
      have fwd_2 : worthNow c' q_2 = worthNow c1 q_2 := wRest q_2 a_1
      have fwd_3 : worthNow c' q = worthNow c1 q := wRest q a_2
      simp_all only
      apply Not.intro
      intro a_3
      subst a_3
      simp_all only
    have h_use := restAre
    rename_i a_1
    have fwd : q ≠ p := ne_p q a_1
    have fwd_1 : PortfolioOf c pid dex q := restAre q a_1
    have fwd_2 : worthNow c' q = worthNow c1 q := wRest q a_1
    have fwd_3 : worthNow c' q = worthNow c q :=
      round_one_worth_cons_ne fwd a_1 sane sane1 fwd_1 mv1 idx1 all cap cap1 wRest
    simp_all only [implies_true, List.mem_cons, ne_eq, not_false_eq_true]
  have h_use := w_p
  have h_use_1 := w_rest
  by_cases h_case_23 : q = p
  · subst h_case_23
    simp_all only [implies_true, List.mem_cons, or_false]
  · simp_all only [List.mem_cons, false_or, implies_true]

theorem round_one_worth_combine {pid dex vault p : Pubkey} {rest : List Pubkey} {c c1 c' : Chain} {n' : Nat}
    (notMem : p ∉ rest) (sane : Sane c pid dex) (sane1 : Sane c1 pid dex)
    (isP : PortfolioOf c pid dex p) (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (step1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (mv1 : Exit.Move c c1 pid dex p) (legs1 : Exit.Legs c1 p)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (st1 : ∀ k, MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status)
    (fwd1 : ∀ l ∈ sided c p, ∃ l' ∈ positions c1 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd1 : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (all : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ positions c r,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (cap : NoGainCap c pid dex (p :: rest)) (cap1 : NoGainCap c1 pid dex rest)
    (w1 : worthNow c1 p = worthNow c p)
    (hn : n' ≤ rest.length)
    (step' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'')
    (out : RoundOneOut c1 c' pid dex vault rest)
    (wRest : ∀ r ∈ rest, worthNow c' r = worthNow c1 r) :
    ∃ n c'', n ≤ (p :: rest).length ∧ (∀ m c3, Unsigned pid c'' m c3 → Unsigned pid c (n + m) c3) ∧
      RoundOneOut c c'' pid dex vault (p :: rest) ∧ ∀ q ∈ p :: rest, worthNow c'' q = worthNow c q := by
  have hn1 : 1 + n' ≤ (p :: rest).length := by
    simp_all only [Nat.add_comm, List.length_cons, Nat.add_le_add_iff_right]
  have stepAll : ∀ m c3, Unsigned pid c' m c3 → Unsigned pid c (1 + n' + m) c3 :=
    by
    intro m
    intro c3
    intro _
    have h_use := step'
    have h_use_1 := step1
    rename_i a
    have fwd : Unsigned pid c1 (n' + m) c3 := step' m c3 a
    have fwd_1 : Unsigned pid c (n' + m + 1) c3 := step1 (n' + m) c3 fwd
    simp_all only [implies_true, Nat.add_comm, List.length_cons, Nat.add_le_add_iff_right,
      Nat.add_assoc]
    (grind [Nat.add_assoc, Nat.add_comm])
  have out1 : RoundOneOut c c' pid dex vault (p :: rest) :=
    by
    simp_all only [Nat.add_comm, List.length_cons, Nat.add_le_add_iff_right]
    (grind [roundOneOut_cons, Nat.add_assoc, Nat.add_comm])
  have worthAll : ∀ q ∈ p :: rest, worthNow c' q = worthNow c q :=
    by
    intro q
    intro _
    have h_use :=
      round_one_worth_cons_worth notMem sane sane1 isP restAre mv1 legs1 idx1 all cap cap1 w1 out
        wRest
    rename_i a
    have fwd : worthNow c' q = worthNow c q := h_use q a
    simp_all only [List.mem_cons, or_true, Nat.add_comm, List.length_cons, Nat.add_le_add_iff_right,
      forall_eq_or_imp]
  simp_all only [List.mem_cons, or_true, Nat.add_comm, List.length_cons, Nat.add_le_add_iff_right,
    forall_eq_or_imp, exists_and_left]
  obtain ⟨left, right⟩ := worthAll
  apply Exists.intro
  · simp_all only [Nat.add_comm]
    apply And.intro
    (rotate_left 1; (focus apply Exists.intro); rotate_right 1)
    (rotate_left 1; (focus apply And.intro); rotate_right 1)
    (rotate_left 2;
      (focus {
          apply And.intro
          · (omega)
          · simp_all only [implies_true, and_self]
        });
      rotate_right 2)
    (rotate_left 1; (focus intro m c3 a); rotate_right 1)
    (rotate_left 1; (focus have fwd : Unsigned pid c1 (n' + m) c3 := step' m c3 a); rotate_right 1)
    (rotate_left 1; (focus have fwd_1 : Unsigned pid c (n' + m + 1) c3 := step1 (n' + m) c3 fwd);
      rotate_right 1)
    (rotate_left 1; (focus have fwd_2 : Unsigned pid c (m + (n' + 1)) c3 := stepAll m c3 a);
      rotate_right 1)
    (rotate_left 1; (focus simp_all only [Nat.add_assoc]); rotate_right 1)
    (rotate_left 1; (focus apply stepAll); rotate_right 1)
    · simp_all only [Nat.add_le_add_iff_right]
    simp_all only

theorem round_one_worth_combine_ex {pid dex vault p : Pubkey} {rest : List Pubkey} {c c1 : Chain}
    (notMem : p ∉ rest) (sane : Sane c pid dex) (sane1 : Sane c1 pid dex)
    (isP : PortfolioOf c pid dex p) (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (step1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (mv1 : Exit.Move c c1 pid dex p) (legs1 : Exit.Legs c1 p)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (st1 : ∀ k, MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status)
    (fwd1 : ∀ l ∈ sided c p, ∃ l' ∈ positions c1 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd1 : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (all : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ positions c r,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (cap : NoGainCap c pid dex (p :: rest)) (cap1 : NoGainCap c1 pid dex rest)
    (w1 : worthNow c1 p = worthNow c p)
    (ih_ex : ∃ n' c', n' ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'') ∧
      RoundOneOut c1 c' pid dex vault rest ∧ ∀ r ∈ rest, worthNow c' r = worthNow c1 r) :
    ∃ n c'', n ≤ (p :: rest).length ∧ (∀ m c3, Unsigned pid c'' m c3 → Unsigned pid c (n + m) c3) ∧
      RoundOneOut c c'' pid dex vault (p :: rest) ∧ ∀ q ∈ p :: rest, worthNow c'' q = worthNow c q := by
  have h_use :
    ∀ {x_0 : Nat} {x_1 : Chain} {x_2 : Pubkey},
      x_0 ≤ rest.length →
        (∀ (m : Nat) (c'' : Chain), Unsigned pid x_1 m c'' → Unsigned pid c1 (x_0 + m) c'') →
          RoundOneOut c1 x_1 pid dex x_2 rest →
            (∀ (r : Pubkey), r ∈ rest → worthNow x_1 r = worthNow c1 r) →
              ∃ (n : Nat),
                ∃ (c'' : Chain),
                  n ≤ (p :: rest).length ∧
                    (∀ (m : Nat) (c3 : Chain), Unsigned pid c'' m c3 → Unsigned pid c (n + m) c3) ∧
                      RoundOneOut c c'' pid dex x_2 (p :: rest) ∧
                        ∀ (q : Pubkey), q ∈ p :: rest → worthNow c'' q = worthNow c q :=
    round_one_worth_combine notMem sane sane1 isP restAre step1 mv1 legs1 idx1 st1 fwd1 bwd1 all cap
      cap1 w1
  set_option tactic.hygienic false in cases h_case_65 : ih_ex
  subst h_case_65
  simp_all only [List.length_cons, List.mem_cons, forall_eq_or_imp, exists_and_left]
  obtain ⟨left, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  obtain ⟨left_2, right⟩ := right
  have fwd :
    ∃ (n : Nat),
      n ≤ rest.length + 1 ∧
        ∃ (x : Chain),
          (∀ (m : Nat) (c3 : Chain), Unsigned pid x m c3 → Unsigned pid c (n + m) c3) ∧
            RoundOneOut c x pid dex vault (p :: rest) ∧
              worthNow x p = worthNow c p ∧
                ∀ (a : Pubkey), a ∈ rest → worthNow x a = worthNow c a :=
    h_use left left_1 left_2 right
  simp_all only

theorem round_one_worth_step_next {pid dex vault p : Pubkey} {rest : List Pubkey} {c c1 : Chain}
    (once : (p :: rest).Nodup) (ready : Exit.Ready c pid dex vault)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ PaysOwnLosses c q)
    (settledOut : ∀ q, PortfolioOf c pid dex q → q ∉ p :: rest →
      ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (h : Exit.Holder c pid dex vault p)
    (mv1 : Exit.Move c c1 pid dex p) (legs1 : Exit.Legs c1 p)
    (owes1 : ∀ k, LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes c1 pid dex k)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (st1 : ∀ k, MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status)
    (bwd1 : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
      l.side = l'.side ∧ l.rawBasis = l'.rawBasis) :
    (∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q) ∧
    (∀ q, PortfolioOf c1 pid dex q → q ∉ rest →
      ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side) ∧
    (∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q,
      (marketAt c1 l.market).status = STATUS_ACTIVE ∧ LossesFit c1 pid dex l.market ∧
        Lent.Owes c1 pid dex l.market) := by
  have apart : p ∉ rest ∧ rest.Nodup := by
    simp_all only [List.nodup_cons, List.mem_cons, forall_eq_or_imp, not_or, and_imp,
      not_false_eq_true, and_self]
  have restAre : ∀ r ∈ rest, PortfolioOf c pid dex r :=
    by
    intro r
    intro _
    have h_use := each
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, implies_true,
      not_or, and_imp, forall_eq_or_imp]
  have each1 : ∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q :=
    by
    intro q
    intro _
    have ne_p : ∀ q ∈ rest, q ≠ p := by
      intro q
      intro _
      have h_use := apart
      rename_i q_1 a a_1
      have fwd : PortfolioOf c pid dex q := restAre q a_1
      have fwd_1 : PortfolioOf c pid dex q_1 := restAre q_1 a
      simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
        true_and, not_or, and_imp, ne_eq]
      have fwd : PortfolioOf c pid dex q := restAre q a_1
      have fwd_1 : PortfolioOf c pid dex q_1 := restAre q_1 a
      simp_all only
      obtain ⟨left, right⟩ := each
      obtain ⟨left_1, right_1⟩ := h_use
      obtain ⟨left, right_2⟩ := left
      apply Not.intro
      intro a_2
      subst a_2
      simp_all only
    have h_use := mv1.portfolio
    have h_use_1 :
      ∀ {x_0 x_1 : Pubkey} {x_2 : Chain},
        PortfolioOf c pid dex x_0 →
          x_0 ≠ x_1 →
            Exit.Move c x_2 pid dex x_1 →
              (∀ (k : Pubkey),
                  MarketOf c pid dex k →
                    ∀ (s : UInt8), index (marketAt x_2 k) s = index (marketAt c k) s) →
                PaysOwnLosses c x_0 → PaysOwnLosses x_2 x_0 :=
      move_keeps_paysOwnLosses ready.sane
    have h_use_2 := idx1
    have h_use_3 := each
    rename_i a
    have fwd : q ≠ p := ne_p q a
    have fwd_1 : PortfolioOf c pid dex q := restAre q a
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, implies_true,
      not_or, and_imp, or_true, ne_eq, forall_eq_or_imp, true_and]
    have fwd : ¬q = p := ne_p q a
    simp_all only [not_false_eq_true]
    obtain ⟨left, right⟩ := apart
    obtain ⟨left_1, right_1⟩ := h_use_3
    obtain ⟨left_1, right_2⟩ := left_1
    (grind [])
  have set1 :
    ∀ q,
      PortfolioOf c1 pid dex q →
        q ∉ rest → ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side :=
    by
    intro q
    intro _
    intro _
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        PortfolioOf c1 pid dex x_0 →
          ¬x_0 ∈ rest →
            ∀ (l : Rec.Leg), l ∈ sided c1 x_0 → l.entryK = index (marketAt c1 l.market) l.side :=
      round_one_step_settled ready.sane mv1 legs1 idx1 settledOut
    rename_i a a_1 a_2
    have fwd : l.entryK = index (marketAt c1 l.market) l.side := h_use a a_1 l a_2
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp]
  have bwd_mkt : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p, l.market = l'.market :=
    by
    intro l'
    intro _
    have h_use := bwd_mkt_of bwd1
    rename_i a
    have fwd :
      ∃ (l : Rec.Leg),
        l ∈ positions c p ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      bwd1 l' a
    have fwd_1 : ∃ (l : Rec.Leg), l ∈ positions c p ∧ l.market = l'.market := h_use l' a
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp]
  have all1 :
    ∀ q,
      PortfolioOf c1 pid dex q →
        ∀ l ∈ positions c1 q,
          (marketAt c1 l.market).status = STATUS_ACTIVE ∧
            LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use := move_keeps_active_fit_owes ready.sane h.is mv1 legs1 owes1 idx1 st1 bwd_mkt all
    rename_i a a_1
    have fwd :
      (marketAt c1 l.market).status = STATUS_ACTIVE ∧
        LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
      h_use q a l a_1
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp]
  simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
    true_and, not_or, and_imp, implies_true]
  obtain ⟨left, right⟩ := each
  obtain ⟨left_1, right_1⟩ := apart
  obtain ⟨left, right_2⟩ := left
  (grind [])

theorem round_one_worth_step_apply {pid dex vault p : Pubkey} {rest : List Pubkey} {c c1 : Chain}
    (once : (p :: rest).Nodup) (ready : Exit.Ready c pid dex vault)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ PaysOwnLosses c q)
    (settledOut : ∀ q, PortfolioOf c pid dex q → q ∉ p :: rest →
      ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (cap : NoGainCap c pid dex (p :: rest))
    (h : Exit.Holder c pid dex vault p)
    (ref1 : (∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c1 pid dex vault ∧ Exit.Move c c1 pid dex p ∧ Exit.Legs c1 p ∧ UpToDate c1 p ∧
      (∀ k, LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes c1 pid dex k) ∧
      (∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s) ∧
      (∀ k, MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status) ∧
      (∀ l ∈ sided c p, ∃ l' ∈ positions c1 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
      (∀ l' ∈ positions c1 p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
        l.side = l'.side ∧ l.rawBasis = l'.rawBasis) ∧
      NoGainCap c1 pid dex rest ∧ worthNow c1 p = worthNow c p)
    (ih : ∀ {c1 : Chain}, rest.Nodup → Exit.Ready c1 pid dex vault → DexOf c1 pid dex →
      (c1.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c1 pid dex →
      (∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q) →
      (∀ q, PortfolioOf c1 pid dex q → q ∉ rest →
        ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side) →
      (∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q,
        (marketAt c1 l.market).status = STATUS_ACTIVE ∧ LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market) →
      NoGainCap c1 pid dex rest →
      ∃ n c', n ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n + m) c'') ∧
        RoundOneOut c1 c' pid dex vault rest ∧ ∀ r ∈ rest, worthNow c' r = worthNow c1 r) :
    ∃ n c', n ≤ (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundOneOut c c' pid dex vault (p :: rest) ∧ ∀ q ∈ p :: rest, worthNow c' q = worthNow c q := by
  have apart : p ∉ rest ∧ rest.Nodup := by
    simp_all only [List.nodup_cons, List.mem_cons, forall_eq_or_imp, not_or, and_imp, ne_eq,
      exists_and_left, forall_const, not_false_eq_true, and_self]
  have restAre : ∀ r ∈ rest, PortfolioOf c pid dex r :=
    by
    intro r
    intro _
    have h_use := each
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, implies_true,
      not_or, and_imp, ne_eq, exists_and_left, forall_const, forall_eq_or_imp]
  have h1 : Exit.Holder c1 pid dex vault p :=
    by
    have h_use := h.move ref1.2.1 ref1.2.2.1 h.is
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const]
  have nxt :
    (∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q) ∧
      (∀ q,
          PortfolioOf c1 pid dex q →
            q ∉ rest → ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side) ∧
        (∀ q,
          PortfolioOf c1 pid dex q →
            ∀ l ∈ positions c1 q,
              (marketAt c1 l.market).status = STATUS_ACTIVE ∧
                LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market) :=
    by
    have h_use :=
      round_one_worth_step_next once ready each settledOut all h ref1.2.2.1 ref1.2.2.2.1
        ref1.2.2.2.2.2.1 ref1.2.2.2.2.2.2.1 ref1.2.2.2.2.2.2.2.1 ref1.2.2.2.2.2.2.2.2.2.1
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const, implies_true]
    obtain ⟨left, right⟩ := each
    obtain ⟨left_1, right_1⟩ := ref1
    obtain ⟨left_2, right_2⟩ := apart
    obtain ⟨left_3, right_3⟩ := h_use
    obtain ⟨left, right_4⟩ := left
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_3⟩ := right_3
    obtain ⟨left_6, right_1⟩ := right_1
    obtain ⟨left_7, right_1⟩ := right_1
    obtain ⟨left_8, right_1⟩ := right_1
    obtain ⟨left_9, right_1⟩ := right_1
    obtain ⟨left_10, right_1⟩ := right_1
    obtain ⟨left_11, right_1⟩ := right_1
    obtain ⟨left_12, right_1⟩ := right_1
    obtain ⟨left_13, right_1⟩ := right_1
    obtain ⟨left_14, right_1⟩ := right_1
    (grind [])
  have ih_ex :
    ∃ n' c',
      n' ≤ rest.length ∧
        (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'') ∧
          RoundOneOut c1 c' pid dex vault rest ∧ ∀ r ∈ rest, worthNow c' r = worthNow c1 r :=
    by
    have h_use :
      ∀ {x_0 : Chain},
        rest.Nodup →
          Exit.Ready x_0 pid dex vault →
            DexOf x_0 pid dex →
              (x_0.acctOrEmpty dex).lamports ≠ 0 →
                Exit.Numbers x_0 pid dex →
                  (∀ (q : Pubkey), q ∈ rest → PortfolioOf x_0 pid dex q ∧ PaysOwnLosses x_0 q) →
                    (∀ (q : Pubkey),
                        PortfolioOf x_0 pid dex q →
                          ¬q ∈ rest →
                            ∀ (l : Rec.Leg),
                              l ∈ sided x_0 q → l.entryK = index (marketAt x_0 l.market) l.side) →
                      (∀ (q : Pubkey),
                          PortfolioOf x_0 pid dex q →
                            ∀ (l : Rec.Leg),
                              l ∈ positions x_0 q →
                                (marketAt x_0 l.market).status = STATUS_ACTIVE ∧
                                  LossesFit x_0 pid dex l.market ∧ Lent.Owes x_0 pid dex l.market) →
                        NoGainCap x_0 pid dex rest →
                          ∃ (n : Nat),
                            ∃ (c' : Chain),
                              n ≤ rest.length ∧
                                (∀ (m : Nat) (c'' : Chain),
                                    Unsigned pid c' m c'' → Unsigned pid x_0 (n + m) c'') ∧
                                  RoundOneOut x_0 c' pid dex vault rest ∧
                                    ∀ (r : Pubkey), r ∈ rest → worthNow c' r = worthNow x_0 r :=
      ih
    have h_use_1 := h1.there
    have h_use_2 := h1.lives
    have h_use_3 := h1.numbered
    have h_use_4 := nxt.1
    have h_use_5 := nxt.2.1
    have h_use_6 := nxt.2.2
    have h_use_7 := ref1.2.2.2.2.2.2.2.2.2.2.1
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const, implies_true]
    obtain ⟨left, right⟩ := each
    obtain ⟨left_1, right_1⟩ := ref1
    obtain ⟨left_2, right_2⟩ := apart
    obtain ⟨left_3, right_3⟩ := nxt
    obtain ⟨left, right_4⟩ := left
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_1⟩ := right_1
    obtain ⟨left_6, right_1⟩ := right_1
    obtain ⟨left_7, right_1⟩ := right_1
    obtain ⟨left_8, right_1⟩ := right_1
    obtain ⟨left_9, right_1⟩ := right_1
    obtain ⟨left_10, right_1⟩ := right_1
    obtain ⟨left_11, right_1⟩ := right_1
    obtain ⟨left_12, right_1⟩ := right_1
    apply h_use
    · simp_all only [not_false_eq_true, and_self, implies_true]
    · simp_all only [not_false_eq_true, and_self, implies_true]
    · simp_all only [not_false_eq_true, and_self, implies_true]
    · exact h_use_3
    · intro q a
      have fwd : PortfolioOf c pid dex q := restAre q a
      have fwd_1 : PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q := h_use_4 q a
      simp_all only [not_false_eq_true, and_self, implies_true]
    · intro q a a_1 l a_2
      have fwd : l.entryK = index (marketAt c1 l.market) l.side := h_use_5 q a a_1 l a_2
      simp_all only [not_false_eq_true, and_self, implies_true]
    · intro q a l a_1
      have fwd :
        (marketAt c1 l.market).status = STATUS_ACTIVE ∧
          LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
        h_use_6 q a l a_1
      simp_all only [not_false_eq_true, and_self, implies_true]
    · simp_all only [not_false_eq_true, and_self, implies_true]
  have h_use :=
    round_one_worth_combine_ex apart.1 ready.sane ref1.2.1.sane h.is restAre ref1.1 ref1.2.2.1
      ref1.2.2.2.1 ref1.2.2.2.2.2.2.1 ref1.2.2.2.2.2.2.2.1 ref1.2.2.2.2.2.2.2.2.1
      ref1.2.2.2.2.2.2.2.2.2.1 all cap ref1.2.2.2.2.2.2.2.2.2.2.1 ref1.2.2.2.2.2.2.2.2.2.2.2 ih_ex
  simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
    true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const, List.length_cons]

theorem round_one_worth_nil {pid dex vault : Pubkey} {c : Chain}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (settledOut : ∀ p, PortfolioOf c pid dex p → p ∉ ([] : List Pubkey) →
      ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market) :
    ∃ n c', n ≤ ([] : List Pubkey).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundOneOut c c' pid dex vault [] ∧ ∀ q ∈ ([] : List Pubkey), worthNow c' q = worthNow c q := by
  simp_all only [ne_eq, List.not_mem_nil, not_false_eq_true, forall_const, List.length_nil,
    Nat.le_zero_eq, false_implies, and_true, exists_and_left, exists_eq_left,
    Nat.zero_add]
  have fwd : RoundOneOut c c pid dex vault [] :=
    roundOneOut_refl ready there lives numbers settledOut all
  (grind [roundOneOut_refl])

theorem round_one_worth_cons {pid dex vault p : Pubkey} {rest : List Pubkey} {c : Chain}
    (once : (p :: rest).Nodup) (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ PaysOwnLosses c q)
    (settledOut : ∀ q, PortfolioOf c pid dex q → q ∉ p :: rest →
      ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (cap : NoGainCap c pid dex (p :: rest))
    (ih : ∀ {c1 : Chain}, rest.Nodup → Exit.Ready c1 pid dex vault → DexOf c1 pid dex →
      (c1.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c1 pid dex →
      (∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q) →
      (∀ q, PortfolioOf c1 pid dex q → q ∉ rest →
        ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side) →
      (∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q,
        (marketAt c1 l.market).status = STATUS_ACTIVE ∧ LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market) →
      NoGainCap c1 pid dex rest →
      ∃ n c', n ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n + m) c'') ∧
        RoundOneOut c1 c' pid dex vault rest ∧ ∀ r ∈ rest, worthNow c' r = worthNow c1 r) :
    ∃ n c', n ≤ (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundOneOut c c' pid dex vault (p :: rest) ∧ ∀ q ∈ p :: rest, worthNow c' q = worthNow c q := by
  have h : Exit.Holder c pid dex vault p :=
    by
    have h_use := each
    have h_use_1 := numbers
    simp_all only [List.nodup_cons, ne_eq, List.mem_cons, and_self, implies_true, not_or, and_imp,
      exists_and_left, forall_const, forall_eq_or_imp]
    obtain ⟨left, right⟩ := once
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_1, right_2⟩ := left_1
    have h_fwd : Exit.Holder c pid dex vault p :=
      (id (by simpa [settledOut] using @Exit.Holder.mk) :
          ∀ {c : Chain} {pid dex vault p : Pubkey},
            Exit.Ready c pid dex vault →
              PortfolioOf c pid dex p →
                DexOf c pid dex →
                  ¬(c.acctOrEmpty dex).lamports = 0 →
                    (∀ (k : Pubkey), MarketOf c pid dex k → ¬(marketAt c k).marketId = 0) →
                      Exit.Holder c pid dex vault p)
        ready left_1 there lives h_use_1
    simp_all only
  have h_use :
    ∀ (x_0 : Chain),
      (∀ (m : Nat) (c'' : Chain), Unsigned pid x_0 m c'' → Unsigned pid c (m + 1) c'') ∧
          Exit.Ready x_0 pid dex vault ∧
            Exit.Move c x_0 pid dex p ∧
              Exit.Legs x_0 p ∧
                UpToDate x_0 p ∧
                  (∀ (k : Pubkey),
                      LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes x_0 pid dex k) ∧
                    (∀ (k : Pubkey),
                        MarketOf c pid dex k →
                          ∀ (s : UInt8), index (marketAt x_0 k) s = index (marketAt c k) s) ∧
                      (∀ (k : Pubkey),
                          MarketOf c pid dex k → (marketAt x_0 k).status = (marketAt c k).status) ∧
                        (∀ (l : Rec.Leg),
                            l ∈ sided c p →
                              ∃ (l' : Rec.Leg),
                                l' ∈ positions x_0 p ∧
                                  l'.market = l.market ∧
                                    l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
                          (∀ (l' : Rec.Leg),
                              l' ∈ positions x_0 p →
                                ∃ (l : Rec.Leg),
                                  l ∈ positions c p ∧
                                    l.marketId = l'.marketId ∧
                                      l.market = l'.market ∧
                                        l.side = l'.side ∧ l.rawBasis = l'.rawBasis) ∧
                            NoGainCap x_0 pid dex rest ∧ worthNow x_0 p = worthNow c p →
        ∃ (n : Nat),
          ∃ (c' : Chain),
            n ≤ (p :: rest).length ∧
              (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
                RoundOneOut c c' pid dex vault (p :: rest) ∧
                  ∀ (q : Pubkey), q ∈ p :: rest → worthNow c' q = worthNow c q :=
    fun (x_0 : Chain)
      (x_1 :
        (∀ (m : Nat) (c'' : Chain), Unsigned pid x_0 m c'' → Unsigned pid c (m + 1) c'') ∧
          Exit.Ready x_0 pid dex vault ∧
            Exit.Move c x_0 pid dex p ∧
              Exit.Legs x_0 p ∧
                UpToDate x_0 p ∧
                  (∀ (k : Pubkey),
                      LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes x_0 pid dex k) ∧
                    (∀ (k : Pubkey),
                        MarketOf c pid dex k →
                          ∀ (s : UInt8), index (marketAt x_0 k) s = index (marketAt c k) s) ∧
                      (∀ (k : Pubkey),
                          MarketOf c pid dex k → (marketAt x_0 k).status = (marketAt c k).status) ∧
                        (∀ (l : Rec.Leg),
                            l ∈ sided c p →
                              ∃ (l' : Rec.Leg),
                                l' ∈ positions x_0 p ∧
                                  l'.market = l.market ∧
                                    l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
                          (∀ (l' : Rec.Leg),
                              l' ∈ positions x_0 p →
                                ∃ (l : Rec.Leg),
                                  l ∈ positions c p ∧
                                    l.marketId = l'.marketId ∧
                                      l.market = l'.market ∧
                                        l.side = l'.side ∧ l.rawBasis = l'.rawBasis) ∧
                            NoGainCap x_0 pid dex rest ∧ worthNow x_0 p = worthNow c p) =>
    round_one_worth_step_apply once ready each settledOut all cap h x_1 ih
  set_option tactic.hygienic false in
    cases h_case_52 :
      refresh_one_cap h (each p (.head _)).2 (List.nodup_cons.mp once).1
        (fun r hr => (each r (List.mem_cons_of_mem p hr)).1) cap
  have fwd :
    ∃ (n : Nat),
      ∃ (c' : Chain),
        n ≤ (p :: rest).length ∧
          (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
            RoundOneOut c c' pid dex vault (p :: rest) ∧
              ∀ (q : Pubkey), q ∈ p :: rest → worthNow c' q = worthNow c q :=
    h_use w h_1
  simp_all only [ne_eq, List.mem_cons, not_or, and_imp, exists_and_left, List.length_cons,
    forall_eq_or_imp]

theorem round_one_worth {pid dex vault : Pubkey} : ∀ (todo : List Pubkey) {c : Chain},
    todo.Nodup → Exit.Ready c pid dex vault → DexOf c pid dex →
    (c.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c pid dex →
    (∀ p ∈ todo, PortfolioOf c pid dex p ∧ PaysOwnLosses c p) →
    (∀ p, PortfolioOf c pid dex p → p ∉ todo →
      ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) →
    (∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market) →
    NoGainCap c pid dex todo →
    ∃ n c', n ≤ todo.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundOneOut c c' pid dex vault todo ∧ ∀ p ∈ todo, worthNow c' p = worthNow c p := by
  intro todo
  intro c
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  set_option tactic.hygienic false in induction todo generalizing c
  · rename_i a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8
    have fwd :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ List.length (α := Pubkey) [] ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              RoundOneOut c c' pid dex vault [] ∧
                ∀ (q : Pubkey),
                  Membership.mem (γ := List Pubkey) [] q → worthNow c' q = worthNow c q :=
      round_one_worth_nil a_1 a_2 a_3 a_4 a_6 a_7
    simp_all only [List.nodup_nil, ne_eq, List.not_mem_nil, false_implies, implies_true,
      not_false_eq_true, forall_const, List.length_nil, Nat.le_zero_eq, and_true, exists_and_left,
      exists_eq_left, Nat.zero_add]
  · rename_i a a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8
    have fwd :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ (head :: tail).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              RoundOneOut c c' pid dex vault (head :: tail) ∧
                ∀ (q : Pubkey), q ∈ head :: tail → worthNow c' q = worthNow c q :=
      round_one_worth_cons a a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 @tail_ih
    simp_all only [ne_eq, exists_and_left, List.nodup_cons, List.mem_cons, forall_eq_or_imp, not_or,
      and_imp, List.length_cons]

end Percolator.Core.Proofs.CrossMarginFull
