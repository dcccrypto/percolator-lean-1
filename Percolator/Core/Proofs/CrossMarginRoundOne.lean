import Percolator.Core.Proofs.CrossMarginRefresh

/-!
# Cross margin in full (2): the first round, which settles every position
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CrossMarginFull
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exit (Unsigned)
open Percolator.Core.Audit.PortfolioText (Call)

theorem shortBy_eq_of_index {c c' : Chain} {l : Rec.Leg}
    (idx : index (marketAt c' l.market) l.side = index (marketAt c l.market) l.side) :
    shortBy c' l = shortBy c l := by
  by_cases h_case_55 :
    (l.rawBasis.toNat : Int) * ((index (marketAt c l.market) l.side).toNat - l.entryK.toNat) /
        (POS_SCALE.toNat * K_SCALE.toNat) ≤
      0
  · simp_all only [shortBy, booked, result, PortfolioText.resultOf]
    (grind [shortBy, booked, result, PortfolioText.resultOf])
  · simp_all only [Int.not_le, shortBy, booked, result, PortfolioText.resultOf]
    (omega)

theorem positions_eq_of_acct {c c' : Chain} {q : Pubkey}
    (h : c'.acctOrEmpty q = c.acctOrEmpty q) : positions c' q = positions c q := by
  simp_all only [positions, ne_eq, decide_not]

theorem portfolioAt_eq_of_acct {c c' : Chain} {q : Pubkey}
    (h : c'.acctOrEmpty q = c.acctOrEmpty q) : portfolioAt c' q = portfolioAt c q := by
  simp_all only [portfolioAt]

theorem sided_eq_of_acct {c c' : Chain} {q : Pubkey}
    (h : c'.acctOrEmpty q = c.acctOrEmpty q) : sided c' q = sided c q := by
  have fwd : positions c' q = positions c q := positions_eq_of_acct h
  simp_all only [sided, ne_eq, decide_not]

theorem sane_leg_market {c : Chain} {pid dex q : Pubkey} (sane : Sane c pid dex)
    (isQ : PortfolioOf c pid dex q) {l : Rec.Leg} (hl : l ∈ positions c q) :
    MarketOf c pid dex l.market := by
  have h_use := sane.2.1
  have fwd :
    SumsExact (c.acctOrEmpty q).data ∧
      (∀ (j : Nat),
          j < 8 →
            (positionIn (c.acctOrEmpty q).data j).active = 0 →
              positionIn (c.acctOrEmpty q).data j = noPosition) ∧
        List.Nodup (α := UInt64) (List.map (fun (x : Rec.Leg) => x.marketId) (positions c q)) ∧
          ∀ (l : Rec.Leg),
            l ∈ positions c q →
              MarketOf c pid dex l.market ∧
                l.marketId = (marketAt c l.market).marketId ∧
                  (l.side ≠ SIDE_FLAT ∨ 0 < l.posPnl) ∧
                    (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧
                      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
                        (l.side ≠ SIDE_FLAT → (marketAt c l.market).status ≠ STATUS_RESOLVED) ∧
                          l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57 :=
    h_use q isQ
  simp_all only [ne_eq, Nat.reducePow, true_and]

theorem move_keeps_paysOwnLosses {c c' : Chain} {pid dex p q : Pubkey}
    (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q) (ne : q ≠ p)
    (mv : Exit.Move c c' pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s)
    (pays : PaysOwnLosses c q) : PaysOwnLosses c' q := by
  have same_acct : c'.acctOrEmpty q = c.acctOrEmpty q :=
    by
    have h_use := mv.others
    have fwd : c'.acctOrEmpty q = c.acctOrEmpty q := h_use q ne isQ
    simp_all only [ne_eq, PaysOwnLosses, not_false_eq_true]
  have pos_eq : positions c' q = positions c q :=
    by
    have fwd : positions c' q = positions c q := positions_eq_of_acct same_acct
    simp_all only [ne_eq, PaysOwnLosses]
  have port_eq : portfolioAt c' q = portfolioAt c q :=
    by
    have fwd : portfolioAt c' q = portfolioAt c q := portfolioAt_eq_of_acct same_acct
    simp_all only [ne_eq, PaysOwnLosses]
  have idx_all :
    ∀ l ∈ positions c q, index (marketAt c' l.market) l.side = index (marketAt c l.market) l.side :=
    by
    intro l
    intro _
    have h_use := idx
    rename_i a
    have fwd : MarketOf c pid dex l.market := sane_leg_market sane isQ a
    simp_all only [ne_eq, implies_true, PaysOwnLosses]
  have sb_eq : ∀ l ∈ positions c q, shortBy c' l = shortBy c l :=
    by
    intro l
    intro _
    rename_i a
    have fwd : index (marketAt c' l.market) l.side = index (marketAt c l.market) l.side :=
      idx_all l a
    have fwd_1 :
      Eq (α := List UInt64)
        (List.map (fun (a : Rec.Leg) => index (marketAt c' a.market) a.side) (positions c q))
        (List.map (fun (a : Rec.Leg) => index (marketAt c a.market) a.side) (positions c q)) :=
      List.map_congr_left idx_all
    have fwd_2 : shortBy c' l = shortBy c l := shortBy_eq_of_index fwd
    simp_all only [ne_eq, PaysOwnLosses, List.map_congr_left]
  have fwd :
    Eq (α := List UInt64)
      (List.map (fun (a : Rec.Leg) => index (marketAt c' a.market) a.side) (positions c q))
      (List.map (fun (a : Rec.Leg) => index (marketAt c a.market) a.side) (positions c q)) :=
    List.map_congr_left idx_all
  have fwd_1 : List.map (shortBy c') (positions c q) = List.map (shortBy c) (positions c q) :=
    List.map_congr_left sb_eq
  simp_all only [ne_eq, PaysOwnLosses, List.map_congr_left]

theorem move_keeps_settled {c c' : Chain} {pid dex p q : Pubkey}
    (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q) (ne : q ≠ p)
    (mv : Exit.Move c c' pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s)
    (set : ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side) :
    ∀ l ∈ sided c' q, l.entryK = index (marketAt c' l.market) l.side := by
  intro l
  intro _
  have same_acct : c'.acctOrEmpty q = c.acctOrEmpty q :=
    by
    have h_use := mv.others
    have fwd : c'.acctOrEmpty q = c.acctOrEmpty q := h_use q ne isQ
    simp_all only [ne_eq, not_false_eq_true]
  have sided_eq : sided c' q = sided c q :=
    by
    have fwd : sided c' q = sided c q := sided_eq_of_acct same_acct
    simp_all only [ne_eq]
  have pos_l : ∀ l ∈ sided c q, l ∈ positions c q :=
    by
    intro l
    intro _
    rename_i a_1
    have fwd : l.entryK = index (marketAt c l.market) l.side := set l a_1
    simp_all only [ne_eq, sided, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, and_imp, not_false_eq_true]
  have idx_all :
    ∀ l ∈ positions c q, index (marketAt c' l.market) l.side = index (marketAt c l.market) l.side :=
    by
    intro l
    intro _
    have h_use := idx
    rename_i a_1
    have fwd : MarketOf c pid dex l.market := sane_leg_market sane isQ a_1
    simp_all only [ne_eq, implies_true]
  simp_all only [ne_eq]

theorem move_lossesFit_eq {c' : Chain} {p k : Pubkey}
    (legs : Exit.Legs c' p) {l : Rec.Leg} (hl : l ∈ sided c' p) (hlm : l.market = k) :
    -(Impl.Settle.most.toNat : Int) ≤ (l.rawBasis.toNat : Int) *
      ((index (marketAt c' k) l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat) := by
  have mem : l ∈ positions c' p ∧ l.side ≠ SIDE_FLAT :=
    by
    subst hlm
    simp_all only [Exit.Legs, ne_eq, sided, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, not_false_eq_true, and_self]
  subst hlm
  simp_all only [Exit.Legs, ne_eq, not_false_eq_true, Int.sub_self, Int.mul_zero, Int.zero_ediv,
    Int.neg_le_zero_iff, Int.natCast_nonneg]

theorem move_lossesFit_ne {c c' : Chain} {pid dex p k q : Pubkey}
    (mv : Exit.Move c c' pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s)
    (mk : MarketOf c pid dex k) (fit : LossesFit c pid dex k)
    (ne : q ≠ p) (isQ' : PortfolioOf c' pid dex q) {l : Rec.Leg} (hl : l ∈ sided c' q) (hlm : l.market = k) :
    -(Impl.Settle.most.toNat : Int) ≤ (l.rawBasis.toNat : Int) *
      ((index (marketAt c' k) l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat) := by
  have isQ : PortfolioOf c pid dex q :=
    by
    have h_use := mv.portfolio
    subst hlm
    simp_all only [ne_eq, LossesFit]
  have same_acct : c'.acctOrEmpty q = c.acctOrEmpty q :=
    by
    have h_use := mv.others
    subst hlm
    have fwd : c'.acctOrEmpty q = c.acctOrEmpty q := h_use q ne isQ
    simp_all only [ne_eq, LossesFit, not_false_eq_true]
  have sided_eq : sided c' q = sided c q := by
    subst hlm
    have fwd : sided c' q = sided c q := sided_eq_of_acct same_acct
    simp_all only [ne_eq, LossesFit]
  subst hlm
  simp_all only [ne_eq, LossesFit, ge_iff_le]
  (grind [LossesFit])

theorem move_keeps_lossesFit_at {c c' : Chain} {pid dex p k q : Pubkey}
    (_sane : Sane c pid dex)
    (mv : Exit.Move c c' pid dex p) (legs : Exit.Legs c' p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s)
    (mk : MarketOf c pid dex k)
    (fit : LossesFit c pid dex k) (isQ' : PortfolioOf c' pid dex q)
    (l : Rec.Leg) (hl : l ∈ sided c' q) (hlm : l.market = k) :
    -(Impl.Settle.most.toNat : Int) ≤ (l.rawBasis.toNat : Int) *
      ((index (marketAt c' k) l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat) := by
  have h_use :
    ∀ {x_0 : Rec.Leg} {x_1 : Pubkey},
      x_0 ∈ sided c' p →
        x_0.market = x_1 →
          -(↑Impl.Settle.most.toNat : Int) ≤
            (↑x_0.rawBasis.toNat : Int) *
                ((↑(index (marketAt c' x_1) x_0.side).toNat : Int) - (↑x_0.entryK.toNat : Int)) /
              ((↑POS_SCALE.toNat : Int) * (↑K_SCALE.toNat : Int)) :=
    move_lossesFit_eq legs
  have h_use_1 :
    ∀ {x_0 : Pubkey},
      x_0 ≠ p →
        PortfolioOf c' pid dex x_0 →
          ∀ {l : Rec.Leg},
            l ∈ sided c' x_0 →
              l.market = k →
                -(↑Impl.Settle.most.toNat : Int) ≤
                  (↑l.rawBasis.toNat : Int) *
                      ((↑(index (marketAt c' k) l.side).toNat : Int) - (↑l.entryK.toNat : Int)) /
                    ((↑POS_SCALE.toNat : Int) * (↑K_SCALE.toNat : Int)) :=
    move_lossesFit_ne mv idx mk fit
  by_cases h_case_2 : q = p
  · subst hlm h_case_2
    simp_all only [forall_apply_eq_imp_iff, ne_eq, ge_iff_le]
    (grind [])
  · subst hlm
    simp_all only [forall_apply_eq_imp_iff, ne_eq, ge_iff_le]
    (grind [])

theorem move_keeps_lossesFit {c c' : Chain} {pid dex p k : Pubkey}
    (sane : Sane c pid dex)
    (mv : Exit.Move c c' pid dex p) (legs : Exit.Legs c' p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s)
    (mk : MarketOf c pid dex k)
    (fit : LossesFit c pid dex k) : LossesFit c' pid dex k := by
  intro p
  intro _
  intro l
  intro _
  intro _
  have res :
    ∀ q,
      PortfolioOf c' pid dex q →
        ∀ l ∈ sided c' q,
          l.market = k →
            -(Impl.Settle.most.toNat : Int) ≤
              (l.rawBasis.toNat : Int) * ((index (marketAt c' k) l.side).toNat - l.entryK.toNat) /
                (POS_SCALE.toNat * K_SCALE.toNat) :=
    by
    intro q
    intro _
    intro l
    intro _
    intro _
    rename_i l_1 a_1 a_2 a_3 a_4 a_5
    subst a_2
    have fwd :
      -↑Impl.Settle.most.toNat ≤
        ↑l.rawBasis.toNat *
            HSub.hSub (α := Int) ↑(index (marketAt c' l_1.market) l.side).toNat ↑l.entryK.toNat /
          HMul.hMul (α := Int) ↑POS_SCALE.toNat ↑K_SCALE.toNat :=
      move_keeps_lossesFit_at sane mv legs idx mk fit a_3 l a_4 a_5
    simp_all only [LossesFit]
  rename_i a_2
  subst a_2
  simp_all only [LossesFit, ge_iff_le]
  (grind [LossesFit])

theorem move_leg_market_ne {c c' : Chain} {pid dex p q : Pubkey}
    (mv : Exit.Move c c' pid dex p) (ne : q ≠ p)
    (isQ' : PortfolioOf c' pid dex q) {l' : Rec.Leg} (hl' : l' ∈ positions c' q) :
    ∃ l ∈ positions c q, l.market = l'.market := by
  have isQ : PortfolioOf c pid dex q :=
    by
    have h_use := mv.portfolio
    simp_all only [ne_eq]
  have same_acct : c'.acctOrEmpty q = c.acctOrEmpty q :=
    by
    have h_use := mv.others
    have fwd : c'.acctOrEmpty q = c.acctOrEmpty q := h_use q ne isQ
    simp_all only [ne_eq, not_false_eq_true]
  have pos_eq : positions c' q = positions c q :=
    by
    have fwd : positions c' q = positions c q := positions_eq_of_acct same_acct
    simp_all only [ne_eq]
  simp_all only [ne_eq]
  (grind [])

theorem move_leg_market_of {c c' : Chain} {pid dex p q : Pubkey}
    (mv : Exit.Move c c' pid dex p)
    (stay2 : ∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.market = l'.market)
    (isQ' : PortfolioOf c' pid dex q) {l' : Rec.Leg} (hl' : l' ∈ positions c' q) :
    ∃ l ∈ positions c q, l.market = l'.market := by
  have eq_h : q = p → ∃ l ∈ positions c q, l.market = l'.market :=
    by
    intro _
    have h_use := stay2
    rename_i a
    subst a
    simp_all only [implies_true]
  have ne_h : q ≠ p → ∃ l ∈ positions c q, l.market = l'.market :=
    by
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ≠ p →
          PortfolioOf c' pid dex x_0 →
            ∀ {l' : Rec.Leg},
              l' ∈ positions c' x_0 → ∃ (l : Rec.Leg), l ∈ positions c x_0 ∧ l.market = l'.market :=
      move_leg_market_ne mv
    rename_i a
    have fwd : ∃ (l : Rec.Leg), l ∈ positions c q ∧ l.market = l'.market :=
      (fun {x_0 : Pubkey} =>
          (h_use :
            x_0 ≠ p →
              PortfolioOf c' pid dex x_0 →
                ∀ {l' : Rec.Leg},
                  l' ∈ positions c' x_0 →
                    ∃ (l : Rec.Leg), l ∈ positions c x_0 ∧ l.market = l'.market))
        a isQ' hl'
    simp_all only [ne_eq, not_true_eq_false, implies_true, not_false_eq_true]
  by_cases h_case_10 : q = p
  · subst h_case_10
    simp_all only [imp_self, ne_eq, not_true_eq_false, implies_true]
  · have fwd : ∃ (l : Rec.Leg), l ∈ positions c q ∧ l.market = l'.market := ne_h h_case_10
    simp_all only [ne_eq, not_true_eq_false, implies_true, not_false_eq_true]

theorem move_keeps_active_fit_owes {c c' : Chain} {pid dex p : Pubkey}
    (sane : Sane c pid dex) (_isP : PortfolioOf c pid dex p)
    (mv : Exit.Move c c' pid dex p) (legs : Exit.Legs c' p)
    (owes : ∀ k, LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes c' pid dex k)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s)
    (st : ∀ k, MarketOf c pid dex k → (marketAt c' k).status = (marketAt c k).status)
    (stay2 : ∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.market = l'.market)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market) :
    ∀ q, PortfolioOf c' pid dex q → ∀ l' ∈ positions c' q,
      (marketAt c' l'.market).status = STATUS_ACTIVE ∧ LossesFit c' pid dex l'.market ∧
        Lent.Owes c' pid dex l'.market := by
  intro q
  intro _
  intro l'
  intro _
  have old_is : ∀ q, PortfolioOf c' pid dex q → PortfolioOf c pid dex q :=
    by
    intro q
    intro _
    have h_use := mv.portfolio
    simp_all only
  have ex_old :
    ∀ q,
      PortfolioOf c' pid dex q → ∀ l' ∈ positions c' q, ∃ l ∈ positions c q, l.market = l'.market :=
    by
    intro q
    intro _
    intro l'
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        PortfolioOf c' pid dex x_0 →
          ∀ {l' : Rec.Leg},
            l' ∈ positions c' x_0 → ∃ (l : Rec.Leg), l ∈ positions c x_0 ∧ l.market = l'.market :=
      move_leg_market_of mv stay2
    rename_i q_1 a l'_1 a_1 a_2 a_3
    have fwd : PortfolioOf c pid dex q_1 := old_is q_1 a
    have fwd_1 : PortfolioOf c pid dex q := old_is q a_2
    have fwd_2 : ∃ (l : Rec.Leg), l ∈ positions c q_1 ∧ l.market = l'_1.market := h_use a a_1
    have fwd_3 : ∃ (l : Rec.Leg), l ∈ positions c q ∧ l.market = l'.market := h_use a_2 a_3
    simp_all only
  rename_i a a_1
  have fwd : ∃ (l : Rec.Leg), l ∈ positions c q ∧ l.market = l'.market := ex_old q a l' a_1
  have fwd_1 : PortfolioOf c pid dex q := old_is q a
  simp_all only
  (grind [sane_leg_market, move_keeps_lossesFit])

structure RoundOneOut (c c' : Chain) (pid dex vault : Pubkey) (todo : List Pubkey) : Prop where
  ready : Exit.Ready c' pid dex vault
  there : DexOf c' pid dex
  lives : (c'.acctOrEmpty dex).lamports ≠ 0
  numbers : Exit.Numbers c' pid dex
  portfolios : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k
  markets : ∀ k, MarketOf c' pid dex k ↔ MarketOf c pid dex k
  idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s
  status : ∀ k, MarketOf c pid dex k → (marketAt c' k).status = (marketAt c k).status
  all : ∀ q, PortfolioOf c' pid dex q → ∀ l ∈ positions c' q,
    (marketAt c' l.market).status = STATUS_ACTIVE ∧ LossesFit c' pid dex l.market ∧ Lent.Owes c' pid dex l.market
  settled : ∀ q, PortfolioOf c' pid dex q → ∀ l ∈ sided c' q, l.entryK = index (marketAt c' l.market) l.side
  stayFwd : ∀ p ∈ todo, ∀ l ∈ sided c p, ∃ l' ∈ positions c' p,
    l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis
  stayBwd : ∀ p ∈ todo, ∀ l' ∈ positions c' p, ∃ l ∈ positions c p,
    l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis
  untouched : ∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q

theorem roundOneOut_refl {c : Chain} {pid dex vault : Pubkey}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (settled : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market) :
    RoundOneOut c c pid dex vault [] := by
  simp_all only [ne_eq]
  (grind [RoundOneOut.mk])

theorem roundOneOut_cons_fwd {c c1 c' : Chain} {pid dex vault p q : Pubkey} {rest : List Pubkey}
    (notMem : p ∉ rest) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (mv1 : Exit.Move c c1 pid dex p)
    (fwd1 : ∀ l ∈ sided c p, ∃ l' ∈ positions c1 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (out : RoundOneOut c1 c' pid dex vault rest)
    (hq : q ∈ p :: rest) :
    ∀ l ∈ sided c q, ∃ l' ∈ positions c' q, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  intro l
  intro _
  have eq_h :
    q = p →
      ∀ l ∈ sided c q,
        ∃ l' ∈ positions c' q, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro _
    intro l
    intro _
    have isP1 : PortfolioOf c1 pid dex p :=
      by
      have h_use := mv1.portfolio
      rename_i a_1 a_2
      subst a_1
      simp_all only [List.mem_cons, or_false]
    have same_acct : c'.acctOrEmpty p = c1.acctOrEmpty p :=
      by
      have h_use := out.untouched
      rename_i a_1 a_2
      subst a_1
      have fwd : c'.acctOrEmpty q = c1.acctOrEmpty q := h_use q notMem isP1
      simp_all only [List.mem_cons, or_false, not_false_eq_true]
    have pos_eq : positions c' p = positions c1 p :=
      by
      rename_i a_1 a_2
      subst a_1
      have fwd : positions c' q = positions c1 q := positions_eq_of_acct same_acct
      simp_all only [List.mem_cons, or_false]
    have h_use := fwd1
    rename_i a_1 a_2
    subst a_1
    simp_all only [implies_true, List.mem_cons, or_false]
  have ne_h :
    q ≠ p →
      ∀ l ∈ sided c q,
        ∃ l' ∈ positions c' q, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro _
    intro l
    intro _
    have inRest : q ∈ rest := by simp_all only [List.mem_cons, false_or, false_implies, ne_eq]
    have same_acct : c1.acctOrEmpty q = c.acctOrEmpty q :=
      by
      have h_use := mv1.others
      have h_use_1 := restAre
      rename_i a_1 a_2
      have fwd : PortfolioOf c pid dex q := restAre q inRest
      have fwd_1 : c1.acctOrEmpty q = c.acctOrEmpty q := h_use q a_1 fwd
      simp_all only [implies_true, List.mem_cons, or_true, false_implies, ne_eq, not_false_eq_true]
    have sided_eq : sided c1 q = sided c q :=
      by
      have fwd : PortfolioOf c pid dex q := restAre q inRest
      have fwd_1 : sided c1 q = sided c q := sided_eq_of_acct same_acct
      simp_all only [List.mem_cons, or_true, false_implies, ne_eq]
    have h_use := out.stayFwd
    have fwd : PortfolioOf c pid dex q := restAre q inRest
    simp_all only [List.mem_cons, or_true, implies_true, ne_eq]
  by_cases h_case_51 : q = p
  · subst h_case_51
    simp_all only [List.mem_cons, or_false, forall_const, ne_eq, not_true_eq_false, implies_true]
  · rename_i a
    have fwd :
      ∃ (l' : Rec.Leg),
        l' ∈ positions c' q ∧ l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
      ne_h h_case_51 l a
    simp_all only [List.mem_cons, false_or, ne_eq, not_true_eq_false, implies_true,
      not_false_eq_true, forall_const]

theorem roundOneOut_cons_bwd {c c1 c' : Chain} {pid dex vault p q : Pubkey} {rest : List Pubkey}
    (notMem : p ∉ rest) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (mv1 : Exit.Move c c1 pid dex p)
    (bwd1 : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (out : RoundOneOut c1 c' pid dex vault rest)
    (hq : q ∈ p :: rest) :
    ∀ l' ∈ positions c' q, ∃ l ∈ positions c q,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis := by
  intro l'
  intro _
  have eq_h :
    q = p →
      ∀ l' ∈ positions c' q,
        ∃ l ∈ positions c q,
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    by
    intro _
    intro l'
    intro _
    have isP1 : PortfolioOf c1 pid dex p :=
      by
      have h_use := mv1.portfolio
      rename_i a_1 a_2
      subst a_1
      simp_all only [List.mem_cons, or_false]
    have same_acct : c'.acctOrEmpty p = c1.acctOrEmpty p :=
      by
      have h_use := out.untouched
      rename_i a_1 a_2
      subst a_1
      have fwd : c'.acctOrEmpty q = c1.acctOrEmpty q := h_use q notMem isP1
      simp_all only [List.mem_cons, or_false, not_false_eq_true]
    have pos_eq : positions c' p = positions c1 p :=
      by
      rename_i a_1 a_2
      subst a_1
      have fwd : positions c' q = positions c1 q := positions_eq_of_acct same_acct
      simp_all only [List.mem_cons, or_false]
    have h_use := bwd1
    rename_i a_1 a_2
    subst a_1
    simp_all only [implies_true, List.mem_cons, or_false]
  have ne_h :
    q ≠ p →
      ∀ l' ∈ positions c' q,
        ∃ l ∈ positions c q,
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    by
    intro _
    intro l'
    intro _
    have inRest : q ∈ rest := by simp_all only [List.mem_cons, false_or, false_implies, ne_eq]
    have same_acct : c1.acctOrEmpty q = c.acctOrEmpty q :=
      by
      have h_use := mv1.others
      have h_use_1 := restAre
      rename_i a_1 a_2
      have fwd : PortfolioOf c pid dex q := restAre q inRest
      have fwd_1 : c1.acctOrEmpty q = c.acctOrEmpty q := h_use q a_1 fwd
      simp_all only [implies_true, List.mem_cons, or_true, false_implies, ne_eq, not_false_eq_true]
    have pos_eq : positions c1 q = positions c q :=
      by
      have fwd : PortfolioOf c pid dex q := restAre q inRest
      have fwd_1 : positions c1 q = positions c q := positions_eq_of_acct same_acct
      simp_all only [List.mem_cons, or_true, false_implies, ne_eq]
    have h_use := out.stayBwd
    rename_i l'_1 a a_1 a_2
    have fwd : PortfolioOf c pid dex q := restAre q inRest
    have fwd_1 :
      ∃ (l : Rec.Leg),
        l ∈ positions c1 q ∧
          l.marketId = l'_1.marketId ∧
            l.market = l'_1.market ∧ l.side = l'_1.side ∧ l.rawBasis = l'_1.rawBasis :=
      h_use q inRest l'_1 a
    have fwd_2 :
      ∃ (l : Rec.Leg),
        l ∈ positions c1 q ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      h_use q inRest l' a_2
    simp_all only [List.mem_cons, or_true, false_implies, ne_eq]
  by_cases h_case_70 : q = p
  · subst h_case_70
    simp_all only [List.mem_cons, or_false, forall_const, ne_eq, not_true_eq_false, implies_true]
  · rename_i a
    have fwd :
      ∃ (l : Rec.Leg),
        l ∈ positions c q ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      ne_h h_case_70 l' a
    simp_all only [List.mem_cons, false_or, ne_eq, not_true_eq_false, implies_true,
      not_false_eq_true, forall_const]

theorem roundOneOut_cons {c c1 c' : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey}
    (notMem : p ∉ rest) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (mv1 : Exit.Move c c1 pid dex p)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (st1 : ∀ k, MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status)
    (fwd1 : ∀ l ∈ sided c p, ∃ l' ∈ positions c1 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd1 : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (out : RoundOneOut c1 c' pid dex vault rest) :
    RoundOneOut c c' pid dex vault (p :: rest) := by
  have pf : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k :=
    by
    intro k
    have h_use := out.portfolios
    have h_use_1 := mv1.portfolio
    simp_all only
  have mk : ∀ k, MarketOf c' pid dex k ↔ MarketOf c pid dex k :=
    by
    intro k
    have h_use := out.markets
    have h_use_1 := mv1.market
    have h_use_2 := mv1.back
    simp_all only
    (grind [])
  have idxs : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s :=
    by
    intro k
    intro _
    intro s
    have h_use := out.idx
    have h_use_1 := mv1.market
    rename_i a
    have fwd : index (marketAt c1 k) s = index (marketAt c k) s := idx1 k a s
    have fwd_1 : (marketAt c1 k).status = (marketAt c k).status := st1 k a
    have fwd_2 : MarketOf c1 pid dex k ∧ Exit.Calm (marketAt c k) (marketAt c1 k) := h_use_1 k a
    simp_all only [and_self]
  have sts : ∀ k, MarketOf c pid dex k → (marketAt c' k).status = (marketAt c k).status :=
    by
    intro k
    intro _
    have h_use := out.status
    have h_use_1 := mv1.market
    rename_i a
    have fwd : (marketAt c1 k).status = (marketAt c k).status := st1 k a
    have fwd_1 : MarketOf c1 pid dex k ∧ Exit.Calm (marketAt c k) (marketAt c1 k) := h_use_1 k a
    simp_all only [and_self]
  have fwdAll :
    ∀ q ∈ p :: rest,
      ∀ l ∈ sided c q,
        ∃ l' ∈ positions c' q, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ p :: rest →
          ∀ (l : Rec.Leg),
            l ∈ sided c x_0 →
              ∃ (l' : Rec.Leg),
                l' ∈ positions c' x_0 ∧
                  l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
      roundOneOut_cons_fwd notMem isP restAre mv1 fwd1 out
    rename_i a a_1
    have fwd :
      ∃ (l' : Rec.Leg),
        l' ∈ positions c' q ∧ l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
      h_use a l a_1
    simp_all only [List.mem_cons, forall_eq_or_imp]
  have bwdAll :
    ∀ q ∈ p :: rest,
      ∀ l' ∈ positions c' q,
        ∃ l ∈ positions c q,
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    by
    intro q
    intro _
    intro l'
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ p :: rest →
          ∀ (l' : Rec.Leg),
            l' ∈ positions c' x_0 →
              ∃ (l : Rec.Leg),
                l ∈ positions c x_0 ∧
                  l.marketId = l'.marketId ∧
                    l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      roundOneOut_cons_bwd notMem isP restAre mv1 bwd1 out
    rename_i a a_1
    have fwd :
      ∃ (l : Rec.Leg),
        l ∈ positions c q ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      h_use a l' a_1
    simp_all only [List.mem_cons, or_false, forall_eq_or_imp]
  have unt : ∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q :=
    by
    intro q
    intro _
    intro _
    have h_use := out.untouched
    have h_use_1 := mv1.portfolio
    have h_use_2 := mv1.others
    simp_all only [List.mem_cons, or_false, forall_eq_or_imp, not_or, ne_eq, not_false_eq_true]
  have h_use :=
    RoundOneOut.mk out.ready out.there out.lives out.numbers pf mk idxs sts out.all out.settled
      fwdAll bwdAll unt
  simp_all only [List.mem_cons, or_false, forall_eq_or_imp, not_or, and_imp]

theorem round_one_step_settled {c c1 : Chain} {pid dex p q : Pubkey} {rest : List Pubkey}
    (sane : Sane c pid dex) (mv1 : Exit.Move c c1 pid dex p) (legs1 : Exit.Legs c1 p)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (settledOut : ∀ r, PortfolioOf c pid dex r → r ∉ p :: rest →
      ∀ l ∈ sided c r, l.entryK = index (marketAt c l.market) l.side)
    (isQ1 : PortfolioOf c1 pid dex q) (notRest : q ∉ rest) :
    ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side := by
  intro l
  intro _
  have eq_h : q = p → ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side :=
    by
    intro _
    intro l
    intro _
    rename_i a_1 a_2
    subst a_1
    simp_all only [sided, ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, Exit.Legs, List.mem_cons, not_or, and_imp, not_false_eq_true]
  have ne_h : q ≠ p → ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side :=
    by
    intro _
    intro l
    intro _
    have isQ : PortfolioOf c pid dex q :=
      by
      have h_use := mv1.portfolio
      simp_all only [List.mem_cons, not_or, and_imp, false_implies, ne_eq]
    simp_all only [List.mem_cons, not_or, and_imp, false_implies, ne_eq]
    (grind [move_keeps_settled])
  by_cases h_case_93 : q = p
  · subst h_case_93
    simp_all only [List.mem_cons, not_or, and_imp, forall_const, ne_eq, not_true_eq_false,
      implies_true]
  · rename_i a
    have fwd : l.entryK = index (marketAt c1 l.market) l.side := ne_h h_case_93 l a
    simp_all only [List.mem_cons, not_or, ne_eq, not_false_eq_true, and_imp, not_true_eq_false,
      implies_true, forall_const]

theorem round_one_combine {pid dex vault p : Pubkey} {rest : List Pubkey} {c c1 c' : Chain} {n' : Nat}
    (notMem : p ∉ rest) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (step1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (mv1 : Exit.Move c c1 pid dex p)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (st1 : ∀ k, MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status)
    (fwd1 : ∀ l ∈ sided c p, ∃ l' ∈ positions c1 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd1 : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (hn : n' ≤ rest.length)
    (step' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'')
    (out : RoundOneOut c1 c' pid dex vault rest) :
    ∃ n c'', n ≤ (p :: rest).length ∧ (∀ m c3, Unsigned pid c'' m c3 → Unsigned pid c (n + m) c3) ∧
      RoundOneOut c c'' pid dex vault (p :: rest) := by
  have hn1 : 1 + n' ≤ (p :: rest).length :=
    by
    simp_all only [List.length_cons]
    (omega)
  have stepAll : ∀ m c3, Unsigned pid c' m c3 → Unsigned pid c (1 + n' + m) c3 :=
    by
    intro m
    intro c3
    intro _
    rename_i a
    have fwd : Unsigned pid c1 (n' + m) c3 := step' m c3 a
    have fwd_1 : Unsigned pid c (n' + m + 1) c3 := step1 (n' + m) c3 fwd
    simp_all only [Nat.add_comm, List.length_cons, Nat.add_le_add_iff_right, Nat.add_assoc]
    (grind [Nat.add_assoc, Nat.add_comm])
  have out1 : RoundOneOut c c' pid dex vault (p :: rest) :=
    by
    simp_all only [List.length_cons]
    (grind [roundOneOut_cons])
  simp_all only [List.length_cons, exists_and_left]
  apply Exists.intro
  · apply And.intro
    · exact hn1
    · (grind [])

theorem round_one_combine_ex {pid dex vault p : Pubkey} {rest : List Pubkey} {c c1 : Chain}
    (notMem : p ∉ rest) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (step1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (mv1 : Exit.Move c c1 pid dex p)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (st1 : ∀ k, MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status)
    (fwd1 : ∀ l ∈ sided c p, ∃ l' ∈ positions c1 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd1 : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (ih_ex : ∃ n' c', n' ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'') ∧
      RoundOneOut c1 c' pid dex vault rest) :
    ∃ n c'', n ≤ (p :: rest).length ∧ (∀ m c3, Unsigned pid c'' m c3 → Unsigned pid c (n + m) c3) ∧
      RoundOneOut c c'' pid dex vault (p :: rest) := by
  set_option tactic.hygienic false in cases h_case_36 : ih_ex
  subst h_case_36
  simp_all only [exists_and_left, List.length_cons]
  obtain ⟨left, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  apply
    (by simpa [] using @round_one_combine :
      ∀ {pid dex vault p : Pubkey} {rest : List Pubkey} {c c1 c' : Chain} {n' : Nat},
        ¬p ∈ rest →
          PortfolioOf c pid dex p →
            (∀ (r : Pubkey), r ∈ rest → PortfolioOf c pid dex r) →
              (∀ (m : Nat) (c'' : Chain), Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'') →
                Exit.Move c c1 pid dex p →
                  (∀ (k : Pubkey),
                      MarketOf c pid dex k →
                        ∀ (s : UInt8), index (marketAt c1 k) s = index (marketAt c k) s) →
                    (∀ (k : Pubkey),
                        MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status) →
                      (∀ (l : Rec.Leg),
                          l ∈ sided c p →
                            ∃ (l' : Rec.Leg),
                              l' ∈ positions c1 p ∧
                                l'.market = l.market ∧
                                  l'.side = l.side ∧ l'.rawBasis = l.rawBasis) →
                        (∀ (l' : Rec.Leg),
                            l' ∈ positions c1 p →
                              ∃ (l : Rec.Leg),
                                l ∈ positions c p ∧
                                  l.marketId = l'.marketId ∧
                                    l.market = l'.market ∧
                                      l.side = l'.side ∧ l.rawBasis = l'.rawBasis) →
                          n' ≤ rest.length →
                            (∀ (m : Nat) (c'' : Chain),
                                Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'') →
                              RoundOneOut c1 c' pid dex vault rest →
                                ∃ (n : Nat),
                                  n ≤ rest.length + 1 ∧
                                    ∃ (x : Chain),
                                      (∀ (m : Nat) (c3 : Chain),
                                          Unsigned pid x m c3 → Unsigned pid c (n + m) c3) ∧
                                        RoundOneOut c x pid dex vault (p :: rest))
  · simp_all only [not_false_eq_true]
  · simp_all only
  · intro r a
    have fwd : PortfolioOf c pid dex r := restAre r a
    simp_all only
  · intro m c'' a
    have fwd : Unsigned pid c (m + 1) c'' := step1 m c'' a
    simp_all only
  · simp_all only
  · intro k a s
    have fwd : index (marketAt c1 k) s = index (marketAt c k) s := idx1 k a s
    have fwd_1 : (marketAt c1 k).status = (marketAt c k).status := st1 k a
    simp_all only
  · intro k a
    have fwd : (marketAt c1 k).status = (marketAt c k).status := st1 k a
    simp_all only
  · intro l a
    have fwd :
      ∃ (l' : Rec.Leg),
        l' ∈ positions c1 p ∧ l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
      fwd1 l a
    simp_all only
  · intro l' a
    have fwd :
      ∃ (l : Rec.Leg),
        l ∈ positions c p ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      bwd1 l' a
    simp_all only
  (rotate_left 2;
    (focus { exact right
      });
    rotate_right 2)
  (rotate_left 1; (focus intro m c'' a); rotate_right 1)
  (rotate_left 1; (focus apply left_1); rotate_right 1)
  · simp_all only
  simp_all only

theorem bwd_mkt_of {c c1 : Chain} {p : Pubkey}
    (bwd1 : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (l' : Rec.Leg) (hl' : l' ∈ positions c1 p) :
    ∃ l ∈ positions c p, l.market = l'.market := by
  set_option tactic.hygienic false in cases h_case_2 : bwd1 l' hl'
  have fwd :
    ∃ (l : Rec.Leg),
      l ∈ positions c p ∧
        l.marketId = l'.marketId ∧
          l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    bwd1 l' hl'
  simp_all only
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  (grind [])

theorem round_one_step_apply {pid dex vault p : Pubkey} {rest : List Pubkey} {c c1 : Chain}
    (once : (p :: rest).Nodup) (ready : Exit.Ready c pid dex vault)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ PaysOwnLosses c q)
    (settledOut : ∀ q, PortfolioOf c pid dex q → q ∉ p :: rest →
      ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (h : Exit.Holder c pid dex vault p)
    (ref1 : (∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c1 pid dex vault ∧ Exit.Move c c1 pid dex p ∧ Exit.Legs c1 p ∧ UpToDate c1 p ∧
      (∀ k, LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes c1 pid dex k) ∧
      (∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s) ∧
      (∀ k, MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status) ∧
      (∀ l ∈ sided c p, ∃ l' ∈ positions c1 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
      (∀ l' ∈ positions c1 p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
        l.side = l'.side ∧ l.rawBasis = l'.rawBasis) ∧
      (money c1 p : Int) + ((positions c1 p).map (·.posPnl.toNat)).sum =
        money c p + ((positions c p).map (·.posPnl.toNat)).sum + ((positions c p).map (result c)).sum)
    (ih : ∀ {c1 : Chain}, rest.Nodup → Exit.Ready c1 pid dex vault → DexOf c1 pid dex →
      (c1.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c1 pid dex →
      (∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q) →
      (∀ q, PortfolioOf c1 pid dex q → q ∉ rest →
        ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side) →
      (∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q,
        (marketAt c1 l.market).status = STATUS_ACTIVE ∧ LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market) →
      ∃ n c', n ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n + m) c'') ∧
        RoundOneOut c1 c' pid dex vault rest) :
    ∃ n c', n ≤ (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundOneOut c c' pid dex vault (p :: rest) := by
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
        true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const]
      have fwd : PortfolioOf c pid dex q := restAre q a_1
      have fwd_1 : PortfolioOf c pid dex q_1 := restAre q_1 a
      simp_all only
      obtain ⟨left, right⟩ := each
      obtain ⟨left_1, right_1⟩ := ref1
      obtain ⟨left_2, right_2⟩ := h_use
      obtain ⟨left, right_3⟩ := left
      obtain ⟨left_3, right_1⟩ := right_1
      obtain ⟨left_4, right_1⟩ := right_1
      obtain ⟨left_5, right_1⟩ := right_1
      obtain ⟨left_6, right_1⟩ := right_1
      obtain ⟨left_7, right_1⟩ := right_1
      obtain ⟨left_8, right_1⟩ := right_1
      obtain ⟨left_9, right_1⟩ := right_1
      obtain ⟨left_10, right_1⟩ := right_1
      obtain ⟨left_11, right_1⟩ := right_1
      apply Not.intro
      intro a_2
      subst a_2
      simp_all only
    have h_use := ref1.2.2.1.portfolio
    have h_use_1 := ready.sane
    have h_use_2 := ref1.2.2.2.2.2.2.1
    have h_use_3 := each
    rename_i a
    have fwd : q ≠ p := ne_p q a
    have fwd_1 : PortfolioOf c pid dex q := restAre q a
    obtain ⟨left, right⟩ := ref1
    obtain ⟨left_1, right_1⟩ := apart
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right⟩ := right
    obtain ⟨left_7, right⟩ := right
    obtain ⟨left_8, right⟩ := right
    obtain ⟨left_9, right⟩ := right
    obtain ⟨left_10, right⟩ := right
    (grind [move_keeps_paysOwnLosses])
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
      round_one_step_settled ready.sane ref1.2.2.1 ref1.2.2.2.1 ref1.2.2.2.2.2.2.1 settledOut
    rename_i a a_1 a_2
    have fwd : l.entryK = index (marketAt c1 l.market) l.side := h_use a a_1 l a_2
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const]
  have bwd_mkt : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p, l.market = l'.market :=
    by
    intro l'
    intro _
    have h_use := bwd_mkt_of ref1.2.2.2.2.2.2.2.2.2.1
    rename_i a
    have fwd : ∃ (l : Rec.Leg), l ∈ positions c p ∧ l.market = l'.market := h_use l' a
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const]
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
    have h_use :=
      move_keeps_active_fit_owes ready.sane h.is ref1.2.2.1 ref1.2.2.2.1 ref1.2.2.2.2.2.1
        ref1.2.2.2.2.2.2.1 ref1.2.2.2.2.2.2.2.1 bwd_mkt all
    rename_i a a_1
    have fwd :
      (marketAt c1 l.market).status = STATUS_ACTIVE ∧
        LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
      h_use q a l a_1
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const]
  have ih_ex :
    ∃ n' c',
      n' ≤ rest.length ∧
        (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'') ∧
          RoundOneOut c1 c' pid dex vault rest :=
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
                        ∃ (n : Nat),
                          ∃ (c' : Chain),
                            n ≤ rest.length ∧
                              (∀ (m : Nat) (c'' : Chain),
                                  Unsigned pid c' m c'' → Unsigned pid x_0 (n + m) c'') ∧
                                RoundOneOut x_0 c' pid dex vault rest :=
      ih
    have h_use_1 := h1.there
    have h_use_2 := h1.lives
    have h_use_3 := h1.numbered
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const, implies_true]
    obtain ⟨left, right⟩ := each
    obtain ⟨left_1, right_1⟩ := ref1
    obtain ⟨left_2, right_2⟩ := apart
    obtain ⟨left, right_3⟩ := left
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_1⟩ := right_1
    obtain ⟨left_6, right_1⟩ := right_1
    obtain ⟨left_7, right_1⟩ := right_1
    obtain ⟨left_8, right_1⟩ := right_1
    obtain ⟨left_9, right_1⟩ := right_1
    obtain ⟨left_10, right_1⟩ := right_1
    obtain ⟨left_11, right_1⟩ := right_1
    apply h_use
    · simp_all only [not_false_eq_true, and_self, implies_true]
    · simp_all only [not_false_eq_true, and_self, implies_true]
    · simp_all only [not_false_eq_true, and_self, implies_true]
    · exact h_use_3
    · intro q a
      have fwd : PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q := each1 q a
      have fwd_1 : PortfolioOf c pid dex q := restAre q a
      simp_all only [not_false_eq_true, and_self, implies_true]
    · intro q a a_1 l a_2
      have fwd : l.entryK = index (marketAt c1 l.market) l.side := set1 q a a_1 l a_2
      simp_all only [not_false_eq_true, and_self, implies_true]
    · intro q a l a_1
      have fwd :
        (marketAt c1 l.market).status = STATUS_ACTIVE ∧
          LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
        all1 q a l a_1
      simp_all only [not_false_eq_true, and_self, implies_true]
  have h_use :=
    round_one_combine_ex apart.1 h.is restAre ref1.1 ref1.2.2.1 ref1.2.2.2.2.2.2.1
      ref1.2.2.2.2.2.2.2.1 ref1.2.2.2.2.2.2.2.2.1 ref1.2.2.2.2.2.2.2.2.2.1 ih_ex
  simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
    true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const, List.length_cons]

theorem round_one_cons {pid dex vault p : Pubkey} {rest : List Pubkey} {c : Chain}
    (once : (p :: rest).Nodup) (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ PaysOwnLosses c q)
    (settledOut : ∀ q, PortfolioOf c pid dex q → q ∉ p :: rest →
      ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (ih : ∀ {c1 : Chain}, rest.Nodup → Exit.Ready c1 pid dex vault → DexOf c1 pid dex →
      (c1.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c1 pid dex →
      (∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q) →
      (∀ q, PortfolioOf c1 pid dex q → q ∉ rest →
        ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side) →
      (∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q,
        (marketAt c1 l.market).status = STATUS_ACTIVE ∧ LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market) →
      ∃ n c', n ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n + m) c'') ∧
        RoundOneOut c1 c' pid dex vault rest) :
    ∃ n c', n ≤ (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundOneOut c c' pid dex vault (p :: rest) := by
  have h : Exit.Holder c pid dex vault p :=
    by
    have h_use := each
    simp_all only [List.nodup_cons, ne_eq, List.mem_cons, and_self, implies_true, not_or, and_imp,
      exists_and_left, forall_const, forall_eq_or_imp]
    obtain ⟨left, right⟩ := once
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_1, right_2⟩ := left_1
    apply Percolator.Core.Proofs.Exit.Holder.mk
    · simp_all only
    · simp_all only
    · simp_all only
    · simp_all only [ne_eq, not_false_eq_true]
    · intro k a; simp_all only [ne_eq]; apply Not.intro; intro a_1; apply numbers;
      (rotate_left 1;
        (focus { exact a_1
          });
        rotate_right 1);
      · simp_all only
  set_option tactic.hygienic false in cases h_case_27 : refresh_one h (each p (.head _)).2
  have fwd :
    ∃ (n : Nat),
      ∃ (c' : Chain),
        n ≤ (p :: rest).length ∧
          (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
            RoundOneOut c c' pid dex vault (p :: rest) :=
    round_one_step_apply once ready each settledOut all h h_1 @ih
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, not_or, and_imp, exists_and_left,
    forall_const, List.length_cons]

theorem round_one_nil {pid dex vault : Pubkey} {c : Chain}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (settledOut : ∀ p, PortfolioOf c pid dex p → p ∉ ([] : List Pubkey) →
      ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market) :
    ∃ n c', n ≤ ([] : List Pubkey).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundOneOut c c' pid dex vault [] := by
  simp_all only [ne_eq, List.not_mem_nil, not_false_eq_true, forall_const, List.length_nil,
    Nat.le_zero_eq, exists_and_left, exists_eq_left, Nat.zero_add]
  have fwd : RoundOneOut c c pid dex vault [] :=
    roundOneOut_refl ready there lives numbers settledOut all
  (grind [roundOneOut_refl])

theorem round_one {pid dex vault : Pubkey} : ∀ (todo : List Pubkey) {c : Chain},
    todo.Nodup → Exit.Ready c pid dex vault → DexOf c pid dex →
    (c.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c pid dex →
    (∀ p ∈ todo, PortfolioOf c pid dex p ∧ PaysOwnLosses c p) →
    (∀ p, PortfolioOf c pid dex p → p ∉ todo →
      ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) →
    (∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market) →
    ∃ n c', n ≤ todo.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundOneOut c c' pid dex vault todo := by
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
  set_option tactic.hygienic false in induction todo generalizing c
  · rename_i a_1 a_2 a_3 a_4 a_5 a_6 a_7
    have fwd :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ List.length (α := Pubkey) [] ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              RoundOneOut c c' pid dex vault [] :=
      round_one_nil a_1 a_2 a_3 a_4 a_6 a_7
    simp_all only [List.nodup_nil, ne_eq, List.not_mem_nil, false_implies, implies_true,
      not_false_eq_true, forall_const, List.length_nil, Nat.le_zero_eq, exists_and_left,
      exists_eq_left, Nat.zero_add]
  · rename_i a a_1 a_2 a_3 a_4 a_5 a_6 a_7
    have fwd :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ (head :: tail).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              RoundOneOut c c' pid dex vault (head :: tail) :=
      round_one_cons a a_1 a_2 a_3 a_4 a_5 a_6 a_7 @tail_ih
    simp_all only [ne_eq, exists_and_left, List.nodup_cons, List.mem_cons, forall_eq_or_imp, not_or,
      and_imp, List.length_cons]

theorem round_one_canPay {c1 : Chain} {pid dex : Pubkey} (sane : Sane c1 pid dex)
    (settled : ∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side)
    (all : ∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q,
      (marketAt c1 l.market).status = STATUS_ACTIVE ∧ LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market) :
    ∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q, CanPay (marketAt c1 l.market) := by
  intro q
  intro _
  intro l
  intro _
  have mk : ∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q, MarketOf c1 pid dex l.market :=
    by
    intro q
    intro _
    intro l
    intro _
    rename_i q_1 a l_1 a_1 a_2 a_3
    have fwd :
      (marketAt c1 l.market).status = STATUS_ACTIVE ∧
        LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
      all q a_2 l a_3
    have fwd_1 :
      (marketAt c1 l_1.market).status = STATUS_ACTIVE ∧
        LossesFit c1 pid dex l_1.market ∧ Lent.Owes c1 pid dex l_1.market :=
      all q_1 a l_1 a_1
    have fwd_2 : MarketOf c1 pid dex l_1.market := sane_leg_market sane a a_1
    have fwd_3 : MarketOf c1 pid dex l.market := sane_leg_market sane a_2 a_3
    simp_all only
  have bal :
    ∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q, Lent.Balanced 0 c1 pid dex l.market :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use := all
    rename_i q_1 a l_1 a_1 a_2 a_3
    have fwd :
      (marketAt c1 l.market).status = STATUS_ACTIVE ∧
        LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
      all q a_2 l a_3
    have fwd_1 :
      (marketAt c1 l_1.market).status = STATUS_ACTIVE ∧
        LossesFit c1 pid dex l_1.market ∧ Lent.Owes c1 pid dex l_1.market :=
      all q_1 a l_1 a_1
    have fwd_2 : MarketOf c1 pid dex l.market := mk q a_2 l a_3
    have fwd_3 : MarketOf c1 pid dex l_1.market := mk q_1 a l_1 a_1
    simp_all only [Lent.Owes, forall_const]
  have set_k :
    ∀ q,
      PortfolioOf c1 pid dex q →
        ∀ l ∈ positions c1 q,
          ∀ p,
            PortfolioOf c1 pid dex p →
              ∀ l' ∈ sided c1 p,
                l'.market = l.market → l'.entryK = index (marketAt c1 l.market) l'.side :=
    by
    intro q
    intro _
    intro l
    intro _
    intro p
    intro _
    intro l'
    intro _
    intro _
    have h_use := settled
    rename_i q_1 a l_1 a_1 a_2 a_3 a_4 a_5 a_6
    have fwd :
      (marketAt c1 l.market).status = STATUS_ACTIVE ∧
        LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
      all q a_2 l a_3
    have fwd_1 :
      (marketAt c1 l_1.market).status = STATUS_ACTIVE ∧
        LossesFit c1 pid dex l_1.market ∧ Lent.Owes c1 pid dex l_1.market :=
      all q_1 a l_1 a_1
    have fwd_2 : Lent.Balanced 0 c1 pid dex l.market := bal q a_2 l a_3
    have fwd_3 : Lent.Balanced 0 c1 pid dex l_1.market := bal q_1 a l_1 a_1
    have fwd_4 : MarketOf c1 pid dex l.market := mk q a_2 l a_3
    have fwd_5 : MarketOf c1 pid dex l_1.market := mk q_1 a l_1 a_1
    have fwd_6 : l'.entryK = index (marketAt c1 l'.market) l'.side := settled p a_4 l' a_5
    simp_all only
  have h_use := all
  rename_i a a_1
  have fwd :
    (marketAt c1 l.market).status = STATUS_ACTIVE ∧
      LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
    all q a l a_1
  have fwd_1 : Lent.Balanced 0 c1 pid dex l.market := bal q a l a_1
  have fwd_2 : MarketOf c1 pid dex l.market := mk q a l a_1
  obtain ⟨left, right⟩ := fwd
  obtain ⟨left_1, right⟩ := right
  (grind [balanced_settled_can_pay])

end Percolator.Core.Proofs.CrossMarginFull
