import Percolator.Core.Proofs.CrossMarginRoundOne

/-!
# Cross margin in full (3): the second round, which pays every gain (`everyGainPaid`)
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CrossMarginFull
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exit (Unsigned)
open Percolator.Core.Audit.PortfolioText (Call)

theorem call_onlyMoneyMoved_preserved (r : Call IxOp.refreshLeg) {vault : Pubkey}
    (h : Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (atKeys : r.markets.map (·.key) = Exit.keysOf r.c r.portfolio.key)
    (ok : r.ok) (none : ∀ l ∈ r.mine, ¬ r.Broke l) :
    ∀ k, MarketOf r.c r.pid r.dex.key k → OnlyMoneyMoved (marketAt r.c k) (marketAt r.after k) := by
  intro k
  intro _
  have happ : r.Happened := by
    have h_use := h.ready.sane
    simp_all only [Call.Happened, and_self]
  have ex :
    (∃ l ∈ positions r.c r.portfolio.key, l.market = k) ∨ k ∉ Exit.keysOf r.c r.portfolio.key :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ Exit.keysOf r.c r.portfolio.key →
          ∃ (l : Rec.Leg), l ∈ positions r.c r.portfolio.key ∧ l.market = x_0 :=
      h.mem_keys
    (grind [call_onlyMoneyMoved_of_mem, call_acct_not_in_keys, marketAt])
  set_option tactic.hygienic false in cases h_case_41 : ex
  · subst h_case_41
    simp_all only [marketAt]
    obtain ⟨w, h_1⟩ := h_1
    obtain ⟨left, right⟩ := h_1
    subst right
    have fwd : OnlyMoneyMoved (marketAt r.c w.market) (marketAt (Attempt.after r) w.market) :=
      call_onlyMoneyMoved_of_mem r happ none left
    simp_all only [marketAt]
  · rename_i a
    subst h_case_41
    have fwd : (Attempt.after r).acctOrEmpty k = r.c.acctOrEmpty k :=
      call_acct_not_in_keys r h atKeys ok a h_1
    simp_all only [marketAt]
    rfl

theorem refreshCall_onlyMoneyMoved {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (ok : (refreshCall h).ok) (none : ∀ l ∈ (refreshCall h).mine, ¬ (refreshCall h).Broke l) :
    ∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt (refreshCall h).after k) := by
  intro k
  intro _
  have mk : MarketOf (refreshCall h).c (refreshCall h).pid (refreshCall h).dex.key k :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid]
  have c_eq : (refreshCall h).c = c :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    simp_all only [refreshCall_c]
  have h_use :=
    call_onlyMoneyMoved_preserved (refreshCall h) (refreshCall_holder h) (refreshCall_keys h) ok
      none
  have fwd :
    OnlyMoneyMoved (marketAt (refreshCall h).c k) (marketAt (Attempt.after (refreshCall h)) k) :=
    h_use k mk
  simp_all only

theorem onlyMoneyMoved_refl (m : Rec.Market) : OnlyMoneyMoved m m := by
  simp_all only [OnlyMoneyMoved]

theorem onlyMoneyMoved_trans {a b c : Rec.Market} (h1 : OnlyMoneyMoved a b) (h2 : OnlyMoneyMoved b c) :
    OnlyMoneyMoved a c := by
  (grind [OnlyMoneyMoved])

theorem onlyMoneyMoved_mm_im {m m' : Rec.Market} (h : OnlyMoneyMoved m m') (l : Rec.Leg) (s : UInt8) :
    index m' s = index m s ∧ mm l m' = mm l m ∧ im l m' = im l m := by
  have h_use :
    ∀ {x_0 : Rec.Leg},
      mm x_0 m' = mm x_0 m ∧ im x_0 m' = im x_0 m ∧ index m' x_0.side = index m x_0.side :=
    Proofs.PortfolioThen.margin_moved h rfl rfl
  have fwd : index m' s = index m s := onlyMoneyMoved_index h s
  simp_all only [and_self]

theorem money_eq_of_acct {c c' : Chain} {q : Pubkey}
    (h : c'.acctOrEmpty q = c.acctOrEmpty q) : money c' q = money c q := by
  have fwd : portfolioAt c' q = portfolioAt c q := portfolioAt_eq_of_acct h
  simp_all only [money]

theorem upToDate_of_onlyMoneyMoved {c c' : Chain} {pid dex p : Pubkey}
    (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p)
    (same : c'.acctOrEmpty p = c.acctOrEmpty p)
    (om : ∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt c' k))
    (up : UpToDate c p) (zero : ∀ l ∈ positions c p, l.posPnl = 0) :
    UpToDate c' p := by
  have pos_eq : positions c' p = positions c p := positions_eq_of_acct same
  have port_eq : portfolioAt c' p = portfolioAt c p := portfolioAt_eq_of_acct same
  obtain ⟨settled, locks, full⟩ := up
  refine ⟨fun l mem flat => ?_, fun l mem => ?_, ?_⟩
  · rw [pos_eq] at mem
    obtain ⟨i, m, initial⟩ :=
      onlyMoneyMoved_mm_im (om l.market (sane_leg_market sane isP mem)) l l.side
    dsimp only
    rw [i, m, initial]
    exact settled l mem flat
  · rw [pos_eq] at mem
    rw [zero l mem]
    exact ⟨Proofs.PortfolioThen.payable_zero _ _, (locks l mem).2⟩
  · rw [pos_eq, port_eq]
    exact full

theorem refresh_settled_full {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (settled : ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side)
    (can : ∀ l ∈ positions c p, CanPay (marketAt c l.market)) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c' pid dex vault ∧ Exit.Move c c' pid dex p ∧ UpToDate c' p ∧
      (∀ l' ∈ positions c' p, l'.posPnl = 0) ∧ (money c' p : Int) = worthNow c p ∧
      (∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt c' k)) ∧
      (∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s) ∧
      (∀ k, MarketOf c pid dex k → CanPay (marketAt c k) → CanPay (marketAt c' k)) ∧
      (∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
      (∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
        l.side = l'.side ∧ l.rawBasis = l'.rawBasis) := by
  have pays : PaysOwnLosses c p :=
    by
    have fwd : PaysOwnLosses c p := settled_paysOwnLosses settled
    simp_all only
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
  have zero : ∀ l' ∈ positions (refreshCall h).after p, l'.posPnl = 0 :=
    by
    intro l'
    intro _
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [call_mine, refreshCall_c, refreshCall_portfolio]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [call_posPnl_zero, call_mine, Call.m, refreshCall_c, refreshCall_portfolio,
        refreshCall_step])
  have w :
    (money (refreshCall h).after p : Int) +
        ((positions (refreshCall h).after p).map (·.posPnl.toNat)).sum =
      money c p + ((positions c p).map (·.posPnl.toNat)).sum +
        ((positions c p).map (result c)).sum :=
    by simp_all only [not_false_eq_true, implies_true, refreshCall_worth]
  have z1 : ((positions (refreshCall h).after p).map (·.posPnl.toNat)).sum = 0 := by
    simp_all only [UInt64.toNat_zero, implies_true, nat_sum_zero, Int.cast_ofNat_Int, Int.add_zero]
  have z2 : ((positions c p).map (result c)).sum = 0 :=
    by
    have fwd : (List.map (result c) (positions c p)).sum = 0 := settled_result_sum_zero settled
    simp_all only [Int.cast_ofNat_Int, Int.add_zero, implies_true, settled_result_sum_zero]
  have moneyEq : (money (refreshCall h).after p : Int) = worthNow c p :=
    by
    have fwd :
      worthNow c p =
        HAdd.hAdd (α := Int) (↑(money c p) : Int)
          (↑(List.sum (List.map (fun (x : Rec.Leg) => x.posPnl.toNat) (positions c p))) : Int) :=
      settled_worthNow_eq settled
    simp_all only [Int.cast_ofNat_Int, Int.add_zero, implies_true, settled_worthNow_eq]
  have om :
    ∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt (refreshCall h).after k) :=
    by
    intro k
    intro _
    have h_use := refreshCall_onlyMoneyMoved h ok none
    rename_i a
    have fwd : OnlyMoneyMoved (marketAt c k) (marketAt (Attempt.after (refreshCall h)) k) :=
      h_use k a
    simp_all only [Int.cast_ofNat_Int, Int.add_zero]
  have idx :
    ∀ k,
      MarketOf c pid dex k →
        ∀ s, index (marketAt (refreshCall h).after k) s = index (marketAt c k) s :=
    by
    intro k
    intro _
    intro s
    rename_i a
    have fwd : OnlyMoneyMoved (marketAt c k) (marketAt (Attempt.after (refreshCall h)) k) := om k a
    simp_all only [Int.cast_ofNat_Int, Int.add_zero, not_false_eq_true, implies_true,
      refreshCall_index]
  have canPres :
    ∀ k, MarketOf c pid dex k → CanPay (marketAt c k) → CanPay (marketAt (refreshCall h).after k) :=
    by
    intro k
    intro _
    intro _
    rename_i a a_1
    have fwd : OnlyMoneyMoved (marketAt c k) (marketAt (Attempt.after (refreshCall h)) k) := om k a
    simp_all only [Int.cast_ofNat_Int, Int.add_zero]
    have fwd : OnlyMoneyMoved (marketAt c k) (marketAt (Attempt.after (refreshCall h)) k) := om k a
    simp_all only
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [refreshCall_canPay, refreshCall_step])
  have stay1 :
    ∀ l ∈ sided c p,
      ∃ l' ∈ positions (refreshCall h).after p,
        l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro l
    intro _
    rename_i a
    have fwd : l.entryK = index (marketAt c l.market) l.side := settled l a
    have fwd_1 : (refreshCall h).c = c := refreshCall_c h
    have fwd_2 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [Int.cast_ofNat_Int, Int.add_zero, refreshCall_c, refreshCall_portfolio]
    have fwd : l.entryK = index (marketAt c l.market) l.side := settled l a
    simp_all only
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
    have fwd : l'.posPnl = 0 := zero l' a
    simp_all only [Int.cast_ofNat_Int, Int.add_zero]
    have fwd : l'.posPnl = 0 := zero l' a
    simp_all only
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    have fwd :
      ∃ (l : Rec.Leg),
        l ∈ positions c p ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      refreshCall_stay_bwd h happ l' a
    simp_all only
  simp_all only [Int.cast_ofNat_Int, Int.add_zero]
  obtain ⟨left, right⟩ := mv
  obtain ⟨left_1, right⟩ := right
  (grind [refreshCall_step])

structure RoundTwoOut (c c' : Chain) (pid dex vault : Pubkey) (todo : List Pubkey) : Prop where
  ready : Exit.Ready c' pid dex vault
  there : DexOf c' pid dex
  lives : (c'.acctOrEmpty dex).lamports ≠ 0
  numbers : Exit.Numbers c' pid dex
  portfolios : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k
  markets : ∀ k, MarketOf c' pid dex k ↔ MarketOf c pid dex k
  onlyMoney : ∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt c' k)
  can : ∀ q, PortfolioOf c' pid dex q → ∀ l ∈ positions c' q, CanPay (marketAt c' l.market)
  settled : ∀ q, PortfolioOf c' pid dex q → ∀ l ∈ sided c' q, l.entryK = index (marketAt c' l.market) l.side
  done : ∀ p ∈ todo, UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧
    (money c' p : Int) = worthNow c p ∧
    (∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
    (∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
      l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
  untouched : ∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q

theorem roundTwoOut_refl {c : Chain} {pid dex vault : Pubkey}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (can : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, CanPay (marketAt c l.market))
    (settled : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side) :
    RoundTwoOut c c pid dex vault [] := by
  simp_all only [ne_eq]
  (grind [RoundTwoOut.mk, onlyMoneyMoved_refl])

theorem roundTwoOut_cons_done_eq {c c2 c' : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey}
    (notMem : p ∉ rest) (sane2 : Sane c2 pid dex) (isP : PortfolioOf c pid dex p)
    (mv2 : Exit.Move c c2 pid dex p) (up2 : UpToDate c2 p)
    (zero2 : ∀ l' ∈ positions c2 p, l'.posPnl = 0) (money2 : (money c2 p : Int) = worthNow c p)
    (fwd2 : ∀ l ∈ sided c p, ∃ l' ∈ positions c2 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd2 : ∀ l' ∈ positions c2 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (out : RoundTwoOut c2 c' pid dex vault rest) :
    UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧ (money c' p : Int) = worthNow c p ∧
    (∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
    (∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
      l.side = l'.side ∧ l.rawBasis = l'.rawBasis) := by
  have isP2 : PortfolioOf c2 pid dex p :=
    by
    have h_use := mv2.portfolio
    simp_all only
  have same_acct : c'.acctOrEmpty p = c2.acctOrEmpty p :=
    by
    have h_use := out.untouched
    have fwd : c'.acctOrEmpty p = c2.acctOrEmpty p := h_use p notMem isP2
    simp_all only [not_false_eq_true]
  have up' : UpToDate c' p :=
    by
    have h_use := upToDate_of_onlyMoneyMoved sane2 isP2 same_acct out.onlyMoney up2 zero2
    simp_all only
  have pos_eq : positions c' p = positions c2 p :=
    by
    have fwd : positions c' p = positions c2 p := positions_eq_of_acct same_acct
    simp_all only
  have zero' : ∀ l ∈ positions c' p, l.posPnl = 0 :=
    by
    intro l
    intro _
    have h_use := zero2
    simp_all only [implies_true]
  have money' : (money c' p : Int) = worthNow c p :=
    by
    have h_use := money2
    have fwd : money c' p = money c2 p := money_eq_of_acct same_acct
    simp_all only [implies_true]
  have fwd' :
    ∀ l ∈ sided c p,
      ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro l
    intro _
    have h_use := fwd2
    rename_i a
    have fwd :
      ∃ (l' : Rec.Leg),
        l' ∈ positions c2 p ∧ l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
      fwd2 l a
    simp_all only [implies_true]
  have bwd' :
    ∀ l' ∈ positions c' p,
      ∃ l ∈ positions c p,
        l.marketId = l'.marketId ∧
          l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    by
    intro l'
    intro _
    have h_use := bwd2
    rename_i a
    have fwd : l'.posPnl = 0 := zero' l' a
    simp_all only [implies_true]
  simp_all only [implies_true, and_self]

theorem roundTwoOut_cons_done_ne {c c2 c' : Chain} {pid dex vault p q : Pubkey} {rest : List Pubkey}
    (ne : q ≠ p) (hq : q ∈ rest) (isQ : PortfolioOf c pid dex q)
    (mv2 : Exit.Move c c2 pid dex p)
    (settled : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ sided c r, l.entryK = index (marketAt c l.market) l.side)
    (settled2 : ∀ r, PortfolioOf c2 pid dex r → ∀ l ∈ sided c2 r, l.entryK = index (marketAt c2 l.market) l.side)
    (out : RoundTwoOut c2 c' pid dex vault rest) :
    UpToDate c' q ∧ (∀ l ∈ positions c' q, l.posPnl = 0) ∧ (money c' q : Int) = worthNow c q ∧
    (∀ l ∈ sided c q, ∃ l' ∈ positions c' q, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
    (∀ l' ∈ positions c' q, ∃ l ∈ positions c q, l.marketId = l'.marketId ∧ l.market = l'.market ∧
      l.side = l'.side ∧ l.rawBasis = l'.rawBasis) := by
  have isQ2 : PortfolioOf c2 pid dex q :=
    by
    have h_use := mv2.portfolio
    simp_all only [ne_eq]
  have same_acct : c2.acctOrEmpty q = c.acctOrEmpty q :=
    by
    have h_use := mv2.others
    have fwd : c2.acctOrEmpty q = c.acctOrEmpty q := h_use q ne isQ
    simp_all only [ne_eq, not_false_eq_true]
  have pos_eq : positions c2 q = positions c q :=
    by
    have fwd : positions c2 q = positions c q := positions_eq_of_acct same_acct
    simp_all only [ne_eq]
  have sided_eq : sided c2 q = sided c q :=
    by
    have fwd : sided c2 q = sided c q := sided_eq_of_acct same_acct
    simp_all only [ne_eq]
  have money_eq : money c2 q = money c q :=
    by
    have fwd : money c2 q = money c q := money_eq_of_acct same_acct
    simp_all only [ne_eq]
  have worth_eq : worthNow c2 q = worthNow c q :=
    by
    have h_use := settled_worthNow_eq (settled q isQ)
    have h_use_1 := settled_worthNow_eq (settled2 q isQ2)
    simp_all only [ne_eq]
  have h_use := out.done
  have fwd :
    UpToDate c' q ∧
      (∀ (l : Rec.Leg), l ∈ positions c' q → l.posPnl = 0) ∧
        (↑(money c' q) : Int) = worthNow c2 q ∧
          (∀ (l : Rec.Leg),
              l ∈ sided c2 q →
                ∃ (l' : Rec.Leg),
                  l' ∈ positions c' q ∧
                    l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
            ∀ (l' : Rec.Leg),
              l' ∈ positions c' q →
                ∃ (l : Rec.Leg),
                  l ∈ positions c2 q ∧
                    l.marketId = l'.marketId ∧
                      l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    h_use q hq
  simp_all only [ne_eq, implies_true, true_and, and_self]

theorem roundTwoOut_cons_done {c c2 c' : Chain} {pid dex vault p q : Pubkey} {rest : List Pubkey}
    (notMem : p ∉ rest) (sane2 : Sane c2 pid dex) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (mv2 : Exit.Move c c2 pid dex p) (up2 : UpToDate c2 p)
    (zero2 : ∀ l' ∈ positions c2 p, l'.posPnl = 0) (money2 : (money c2 p : Int) = worthNow c p)
    (settled : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ sided c r, l.entryK = index (marketAt c l.market) l.side)
    (settled2 : ∀ r, PortfolioOf c2 pid dex r → ∀ l ∈ sided c2 r, l.entryK = index (marketAt c2 l.market) l.side)
    (fwd2 : ∀ l ∈ sided c p, ∃ l' ∈ positions c2 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd2 : ∀ l' ∈ positions c2 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (out : RoundTwoOut c2 c' pid dex vault rest)
    (hq : q ∈ p :: rest) :
    UpToDate c' q ∧ (∀ l ∈ positions c' q, l.posPnl = 0) ∧ (money c' q : Int) = worthNow c q ∧
    (∀ l ∈ sided c q, ∃ l' ∈ positions c' q, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
    (∀ l' ∈ positions c' q, ∃ l ∈ positions c q, l.marketId = l'.marketId ∧ l.market = l'.market ∧
      l.side = l'.side ∧ l.rawBasis = l'.rawBasis) := by
  by_cases h_case_90 : q = p
  · subst h_case_90
    simp_all only [List.mem_cons, or_false]
    (grind [roundTwoOut_cons_done_eq, roundTwoOut_cons_done_ne])
  · simp_all only [List.mem_cons, false_or]
    have fwd : PortfolioOf c pid dex q := restAre q hq
    have fwd_1 :
      UpToDate c' q ∧
        (∀ (l : Rec.Leg), l ∈ positions c' q → l.posPnl = 0) ∧
          (↑(money c' q) : Int) = worthNow c q ∧
            (∀ (l : Rec.Leg),
                l ∈ sided c q →
                  ∃ (l' : Rec.Leg),
                    l' ∈ positions c' q ∧
                      l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
              ∀ (l' : Rec.Leg),
                l' ∈ positions c' q →
                  ∃ (l : Rec.Leg),
                    l ∈ positions c q ∧
                      l.marketId = l'.marketId ∧
                        l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      roundTwoOut_cons_done_ne h_case_90 hq fwd mv2 settled settled2 out
    simp_all only [implies_true, and_self]

theorem roundTwoOut_cons {c c2 c' : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey}
    (notMem : p ∉ rest) (sane2 : Sane c2 pid dex) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (mv2 : Exit.Move c c2 pid dex p) (up2 : UpToDate c2 p)
    (zero2 : ∀ l' ∈ positions c2 p, l'.posPnl = 0) (money2 : (money c2 p : Int) = worthNow c p)
    (om2 : ∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt c2 k))
    (settled : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ sided c r, l.entryK = index (marketAt c l.market) l.side)
    (settled2 : ∀ r, PortfolioOf c2 pid dex r → ∀ l ∈ sided c2 r, l.entryK = index (marketAt c2 l.market) l.side)
    (fwd2 : ∀ l ∈ sided c p, ∃ l' ∈ positions c2 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd2 : ∀ l' ∈ positions c2 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (out : RoundTwoOut c2 c' pid dex vault rest) :
    RoundTwoOut c c' pid dex vault (p :: rest) := by
  have pf : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k :=
    by
    intro k
    have h_use := out.portfolios
    have h_use_1 := mv2.portfolio
    simp_all only
  have mk : ∀ k, MarketOf c' pid dex k ↔ MarketOf c pid dex k :=
    by
    intro k
    have h_use := out.markets
    have h_use_1 := mv2.market
    have h_use_2 := mv2.back
    simp_all only
    (grind [])
  have om : ∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt c' k) :=
    by
    intro k
    intro _
    have h_use := om2
    have h_use_1 := out.onlyMoney
    have h_use_2 := mv2.market
    rename_i a
    have fwd : OnlyMoneyMoved (marketAt c k) (marketAt c2 k) := om2 k a
    have fwd_1 : MarketOf c2 pid dex k ∧ Exit.Calm (marketAt c k) (marketAt c2 k) := h_use_2 k a
    simp_all only [implies_true, and_self]
    (grind [onlyMoneyMoved_trans])
  have doneAll :
    ∀ q ∈ p :: rest,
      UpToDate c' q ∧
        (∀ l ∈ positions c' q, l.posPnl = 0) ∧
          (money c' q : Int) = worthNow c q ∧
            (∀ l ∈ sided c q,
                ∃ l' ∈ positions c' q,
                  l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
              (∀ l' ∈ positions c' q,
                ∃ l ∈ positions c q,
                  l.marketId = l'.marketId ∧
                    l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis) :=
    by
    intro q
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ p :: rest →
          UpToDate c' x_0 ∧
            (∀ (l : Rec.Leg), l ∈ positions c' x_0 → l.posPnl = 0) ∧
              (↑(money c' x_0) : Int) = worthNow c x_0 ∧
                (∀ (l : Rec.Leg),
                    l ∈ sided c x_0 →
                      ∃ (l' : Rec.Leg),
                        l' ∈ positions c' x_0 ∧
                          l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
                  ∀ (l' : Rec.Leg),
                    l' ∈ positions c' x_0 →
                      ∃ (l : Rec.Leg),
                        l ∈ positions c x_0 ∧
                          l.marketId = l'.marketId ∧
                            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      roundTwoOut_cons_done notMem sane2 isP restAre mv2 up2 zero2 money2 settled settled2 fwd2 bwd2
        out
    rename_i a
    have fwd :
      UpToDate c' q ∧
        (∀ (l : Rec.Leg), l ∈ positions c' q → l.posPnl = 0) ∧
          (↑(money c' q) : Int) = worthNow c q ∧
            (∀ (l : Rec.Leg),
                l ∈ sided c q →
                  ∃ (l' : Rec.Leg),
                    l' ∈ positions c' q ∧
                      l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
              ∀ (l' : Rec.Leg),
                l' ∈ positions c' q →
                  ∃ (l : Rec.Leg),
                    l ∈ positions c q ∧
                      l.marketId = l'.marketId ∧
                        l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      h_use a
    simp_all only [List.mem_cons, or_false, forall_eq_or_imp, implies_true, and_self]
  have unt : ∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q :=
    by
    intro q
    intro _
    intro _
    have h_use := out.untouched
    have h_use_1 := mv2.portfolio
    have h_use_2 := mv2.others
    simp_all only [List.mem_cons, or_false, forall_eq_or_imp, not_or, ne_eq, not_false_eq_true]
  have h_use :=
    RoundTwoOut.mk out.ready out.there out.lives out.numbers pf mk om out.can out.settled doneAll
      unt
  simp_all only [List.mem_cons, or_false, forall_eq_or_imp, not_or, and_imp]

theorem round_two_step_settled {c c2 : Chain} {pid dex p q : Pubkey}
    (sane : Sane c pid dex) (mv2 : Exit.Move c c2 pid dex p) (up2 : UpToDate c2 p)
    (idx2 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c2 k) s = index (marketAt c k) s)
    (settled : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ sided c r, l.entryK = index (marketAt c l.market) l.side)
    (isQ2 : PortfolioOf c2 pid dex q) :
    ∀ l ∈ sided c2 q, l.entryK = index (marketAt c2 l.market) l.side := by
  intro l
  intro _
  have eq_h : q = p → ∀ l ∈ sided c2 q, l.entryK = index (marketAt c2 l.market) l.side :=
    by
    intro _
    intro l
    intro _
    rename_i a_1 a_2
    subst a_1
    simp_all only [sided, ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, and_imp, UpToDate, Settled, not_false_eq_true]
  have ne_h : q ≠ p → ∀ l ∈ sided c2 q, l.entryK = index (marketAt c2 l.market) l.side :=
    by
    intro _
    intro l
    intro _
    have isQ : PortfolioOf c pid dex q :=
      by
      have h_use := mv2.portfolio
      simp_all only [false_implies, ne_eq]
    simp_all only [false_implies, ne_eq]
    (grind [move_keeps_settled])
  by_cases h_case_114 : q = p
  · subst h_case_114
    simp_all only [forall_const, ne_eq, not_true_eq_false, implies_true]
  · rename_i a
    have fwd : l.entryK = index (marketAt c2 l.market) l.side := ne_h h_case_114 l a
    simp_all only [ne_eq, not_false_eq_true, not_true_eq_false, implies_true, forall_const]

theorem round_two_step_can {c c2 : Chain} {pid dex p q : Pubkey}
    (sane : Sane c pid dex) (mv2 : Exit.Move c c2 pid dex p)
    (canPres2 : ∀ k, MarketOf c pid dex k → CanPay (marketAt c k) → CanPay (marketAt c2 k))
    (bwd2 : ∀ l' ∈ positions c2 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (can : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ positions c r, CanPay (marketAt c l.market))
    (isQ2 : PortfolioOf c2 pid dex q) :
    ∀ l' ∈ positions c2 q, CanPay (marketAt c2 l'.market) := by
  intro l'
  intro _
  have isQ : PortfolioOf c pid dex q :=
    by
    have h_use := mv2.portfolio
    simp_all only
  have ex : ∀ l' ∈ positions c2 q, ∃ l ∈ positions c q, l.market = l'.market :=
    by
    intro l'
    intro _
    have h_use :
      ∀ {x_0 : Rec.Leg},
        x_0 ∈ positions c2 q → ∃ (l : Rec.Leg), l ∈ positions c q ∧ l.market = x_0.market :=
      move_leg_market_of mv2 (bwd_mkt_of bwd2) isQ2
    rename_i l'_1 a a_1
    have fwd : ∃ (l : Rec.Leg), l ∈ positions c q ∧ l.market = l'.market := h_use a_1
    have fwd_1 : ∃ (l : Rec.Leg), l ∈ positions c q ∧ l.market = l'_1.market := h_use a
    simp_all only
  have h_use := can
  have h_use_1 := canPres2
  rename_i a
  have fwd : ∃ (l : Rec.Leg), l ∈ positions c q ∧ l.market = l'.market := ex l' a
  simp_all only [implies_true]
  (grind [sane_leg_market])

theorem round_two_combine {pid dex vault p : Pubkey} {rest : List Pubkey} {c c2 c' : Chain} {n' : Nat}
    (notMem : p ∉ rest) (sane2 : Sane c2 pid dex) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (step2 : ∀ m c'', Unsigned pid c2 m c'' → Unsigned pid c (m + 1) c'')
    (mv2 : Exit.Move c c2 pid dex p) (up2 : UpToDate c2 p)
    (zero2 : ∀ l' ∈ positions c2 p, l'.posPnl = 0) (money2 : (money c2 p : Int) = worthNow c p)
    (om2 : ∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt c2 k))
    (settled : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ sided c r, l.entryK = index (marketAt c l.market) l.side)
    (settled2 : ∀ r, PortfolioOf c2 pid dex r → ∀ l ∈ sided c2 r, l.entryK = index (marketAt c2 l.market) l.side)
    (fwd2 : ∀ l ∈ sided c p, ∃ l' ∈ positions c2 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd2 : ∀ l' ∈ positions c2 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (hn : n' ≤ rest.length)
    (step' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c2 (n' + m) c'')
    (out : RoundTwoOut c2 c' pid dex vault rest) :
    ∃ n c'', n ≤ (p :: rest).length ∧ (∀ m c3, Unsigned pid c'' m c3 → Unsigned pid c (n + m) c3) ∧
      RoundTwoOut c c'' pid dex vault (p :: rest) := by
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
    have fwd : Unsigned pid c2 (n' + m) c3 := step' m c3 a
    have fwd_1 : Unsigned pid c (n' + m + 1) c3 := step2 (n' + m) c3 fwd
    simp_all only [Nat.add_comm, List.length_cons, Nat.add_le_add_iff_right, Nat.add_assoc]
    (grind [Nat.add_assoc, Nat.add_comm])
  have out2 : RoundTwoOut c c' pid dex vault (p :: rest) :=
    by
    simp_all only [List.length_cons]
    (grind [roundTwoOut_cons])
  simp_all only [List.length_cons, exists_and_left]
  apply Exists.intro
  · apply And.intro
    · exact hn1
    · (grind [])

theorem round_two_combine_ex {pid dex vault p : Pubkey} {rest : List Pubkey} {c c2 : Chain}
    (notMem : p ∉ rest) (sane2 : Sane c2 pid dex) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (step2 : ∀ m c'', Unsigned pid c2 m c'' → Unsigned pid c (m + 1) c'')
    (mv2 : Exit.Move c c2 pid dex p) (up2 : UpToDate c2 p)
    (zero2 : ∀ l' ∈ positions c2 p, l'.posPnl = 0) (money2 : (money c2 p : Int) = worthNow c p)
    (om2 : ∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt c2 k))
    (settled : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ sided c r, l.entryK = index (marketAt c l.market) l.side)
    (settled2 : ∀ r, PortfolioOf c2 pid dex r → ∀ l ∈ sided c2 r, l.entryK = index (marketAt c2 l.market) l.side)
    (fwd2 : ∀ l ∈ sided c p, ∃ l' ∈ positions c2 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd2 : ∀ l' ∈ positions c2 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (ih_ex : ∃ n' c', n' ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c2 (n' + m) c'') ∧
      RoundTwoOut c2 c' pid dex vault rest) :
    ∃ n c'', n ≤ (p :: rest).length ∧ (∀ m c3, Unsigned pid c'' m c3 → Unsigned pid c (n + m) c3) ∧
      RoundTwoOut c c'' pid dex vault (p :: rest) := by
  have h_use :
    ∀ {x_0 : Nat} {x_1 : Chain} {x_2 : Pubkey},
      x_0 ≤ rest.length →
        (∀ (m : Nat) (c'' : Chain), Unsigned pid x_1 m c'' → Unsigned pid c2 (x_0 + m) c'') →
          RoundTwoOut c2 x_1 pid dex x_2 rest →
            ∃ (n : Nat),
              ∃ (c'' : Chain),
                n ≤ (p :: rest).length ∧
                  (∀ (m : Nat) (c3 : Chain), Unsigned pid c'' m c3 → Unsigned pid c (n + m) c3) ∧
                    RoundTwoOut c c'' pid dex x_2 (p :: rest) :=
    round_two_combine notMem sane2 isP restAre step2 mv2 up2 zero2 money2 om2 settled settled2 fwd2
      bwd2
  set_option tactic.hygienic false in cases h_case_2 : ih_ex
  subst h_case_2
  simp_all only [List.length_cons, exists_and_left]
  obtain ⟨left, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  have fwd :
    ∃ (n : Nat),
      n ≤ rest.length + 1 ∧
        ∃ (x : Chain),
          (∀ (m : Nat) (c3 : Chain), Unsigned pid x m c3 → Unsigned pid c (n + m) c3) ∧
            RoundTwoOut c x pid dex vault (p :: rest) :=
    h_use left left_1 right
  simp_all only

theorem round_two_step_apply {pid dex vault p : Pubkey} {rest : List Pubkey} {c c2 : Chain}
    (once : (p :: rest).Nodup) (ready : Exit.Ready c pid dex vault)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q)
    (can : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, CanPay (marketAt c l.market))
    (settled : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side)
    (h : Exit.Holder c pid dex vault p)
    (ref2 : (∀ m c'', Unsigned pid c2 m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c2 pid dex vault ∧ Exit.Move c c2 pid dex p ∧ UpToDate c2 p ∧
      (∀ l' ∈ positions c2 p, l'.posPnl = 0) ∧ (money c2 p : Int) = worthNow c p ∧
      (∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt c2 k)) ∧
      (∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c2 k) s = index (marketAt c k) s) ∧
      (∀ k, MarketOf c pid dex k → CanPay (marketAt c k) → CanPay (marketAt c2 k)) ∧
      (∀ l ∈ sided c p, ∃ l' ∈ positions c2 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
      (∀ l' ∈ positions c2 p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
        l.side = l'.side ∧ l.rawBasis = l'.rawBasis))
    (ih : ∀ {c2 : Chain}, rest.Nodup → Exit.Ready c2 pid dex vault → DexOf c2 pid dex →
      (c2.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c2 pid dex →
      (∀ q ∈ rest, PortfolioOf c2 pid dex q) →
      (∀ q, PortfolioOf c2 pid dex q → ∀ l ∈ positions c2 q, CanPay (marketAt c2 l.market)) →
      (∀ q, PortfolioOf c2 pid dex q → ∀ l ∈ sided c2 q, l.entryK = index (marketAt c2 l.market) l.side) →
      ∃ n c', n ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c2 (n + m) c'') ∧
        RoundTwoOut c2 c' pid dex vault rest) :
    ∃ n c', n ≤ (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundTwoOut c c' pid dex vault (p :: rest) := by
  have apart : p ∉ rest ∧ rest.Nodup := by
    simp_all only [List.nodup_cons, List.mem_cons, forall_eq_or_imp, ne_eq, exists_and_left,
      forall_const, not_false_eq_true, and_self]
  have restAre : ∀ r ∈ rest, PortfolioOf c pid dex r :=
    by
    intro r
    intro _
    have h_use := each
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, implies_true, ne_eq,
      exists_and_left, forall_const, forall_eq_or_imp]
  have h2 : Exit.Holder c2 pid dex vault p :=
    by
    have h_use := h.move ref2.2.1 ref2.2.2.1 h.is
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      implies_true, and_true, ne_eq, exists_and_left, forall_const]
  have each2 : ∀ q ∈ rest, PortfolioOf c2 pid dex q :=
    by
    intro q
    intro _
    have h_use := ref2.2.2.1.portfolio
    have h_use_1 := each
    rename_i a
    have fwd : PortfolioOf c pid dex q := restAre q a
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, implies_true, ne_eq,
      exists_and_left, forall_const, or_true, forall_eq_or_imp]
  have set2 :
    ∀ q,
      PortfolioOf c2 pid dex q → ∀ l ∈ sided c2 q, l.entryK = index (marketAt c2 l.market) l.side :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        PortfolioOf c2 pid dex x_0 →
          ∀ (l : Rec.Leg), l ∈ sided c2 x_0 → l.entryK = index (marketAt c2 l.market) l.side :=
      round_two_step_settled ready.sane ref2.2.2.1 ref2.2.2.2.1 ref2.2.2.2.2.2.2.2.1 settled
    rename_i a a_1
    have fwd : l.entryK = index (marketAt c2 l.market) l.side := h_use a l a_1
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      implies_true, and_true, ne_eq, exists_and_left, forall_const]
  have can2 : ∀ q, PortfolioOf c2 pid dex q → ∀ l ∈ positions c2 q, CanPay (marketAt c2 l.market) :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        PortfolioOf c2 pid dex x_0 →
          ∀ (l' : Rec.Leg), l' ∈ positions c2 x_0 → Positions.CanPay (marketAt c2 l'.market) :=
      round_two_step_can ready.sane ref2.2.2.1 ref2.2.2.2.2.2.2.2.2.1 ref2.2.2.2.2.2.2.2.2.2.2 can
    rename_i a a_1
    have fwd : Positions.CanPay (marketAt c2 l.market) := h_use a l a_1
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      implies_true, and_true, ne_eq, exists_and_left, forall_const]
  have ih_ex :
    ∃ n' c',
      n' ≤ rest.length ∧
        (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c2 (n' + m) c'') ∧
          RoundTwoOut c2 c' pid dex vault rest :=
    by
    have h_use :
      ∀ {x_0 : Chain},
        rest.Nodup →
          Exit.Ready x_0 pid dex vault →
            DexOf x_0 pid dex →
              (x_0.acctOrEmpty dex).lamports ≠ 0 →
                Exit.Numbers x_0 pid dex →
                  (∀ (q : Pubkey), q ∈ rest → PortfolioOf x_0 pid dex q) →
                    (∀ (q : Pubkey),
                        PortfolioOf x_0 pid dex q →
                          ∀ (l : Rec.Leg),
                            l ∈ positions x_0 q → Positions.CanPay (marketAt x_0 l.market)) →
                      (∀ (q : Pubkey),
                          PortfolioOf x_0 pid dex q →
                            ∀ (l : Rec.Leg),
                              l ∈ sided x_0 q → l.entryK = index (marketAt x_0 l.market) l.side) →
                        ∃ (n : Nat),
                          ∃ (c' : Chain),
                            n ≤ rest.length ∧
                              (∀ (m : Nat) (c'' : Chain),
                                  Unsigned pid c' m c'' → Unsigned pid x_0 (n + m) c'') ∧
                                RoundTwoOut x_0 c' pid dex vault rest :=
      ih
    have h_use_1 := h2.there
    have h_use_2 := h2.lives
    have h_use_3 := h2.numbered
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      implies_true, and_true, ne_eq, exists_and_left, forall_const]
    obtain ⟨left, right⟩ := ref2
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
    apply h_use
    · simp_all only [not_false_eq_true, implies_true]
    · simp_all only [not_false_eq_true, implies_true]
    · simp_all only [not_false_eq_true, implies_true]
    · exact h_use_3
    · intro q a
      have fwd : PortfolioOf c2 pid dex q := each2 q a
      have fwd_1 : PortfolioOf c pid dex q := restAre q a
      simp_all only [not_false_eq_true, implies_true]
    · intro q a l a_1
      have fwd : Positions.CanPay (marketAt c2 l.market) := can2 q a l a_1
      simp_all only [not_false_eq_true, implies_true]
    · intro q a l a_1
      have fwd : l.entryK = index (marketAt c2 l.market) l.side := set2 q a l a_1
      simp_all only [not_false_eq_true, implies_true]
  have h_use :=
    round_two_combine_ex apart.1 h2.ready.sane h.is restAre ref2.1 ref2.2.2.1 ref2.2.2.2.1
      ref2.2.2.2.2.1 ref2.2.2.2.2.2.1 ref2.2.2.2.2.2.2.1 settled set2 ref2.2.2.2.2.2.2.2.2.2.1
      ref2.2.2.2.2.2.2.2.2.2.2 ih_ex
  simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
    implies_true, and_true, ne_eq, exists_and_left, forall_const, List.length_cons]

theorem round_two_nil {pid dex vault : Pubkey} {c : Chain}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (can : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, CanPay (marketAt c l.market))
    (settled : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side) :
    ∃ n c', n ≤ ([] : List Pubkey).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundTwoOut c c' pid dex vault [] := by
  have fwd : RoundTwoOut c c pid dex vault [] :=
    roundTwoOut_refl ready there lives numbers can settled
  simp_all only [ne_eq, List.length_nil, Nat.le_zero_eq, exists_and_left, exists_eq_left,
    Nat.zero_add]
  (grind [roundTwoOut_refl])

theorem round_two_cons {pid dex vault p : Pubkey} {rest : List Pubkey} {c : Chain}
    (once : (p :: rest).Nodup) (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q)
    (can : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, CanPay (marketAt c l.market))
    (settled : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side)
    (ih : ∀ {c2 : Chain}, rest.Nodup → Exit.Ready c2 pid dex vault → DexOf c2 pid dex →
      (c2.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c2 pid dex →
      (∀ q ∈ rest, PortfolioOf c2 pid dex q) →
      (∀ q, PortfolioOf c2 pid dex q → ∀ l ∈ positions c2 q, CanPay (marketAt c2 l.market)) →
      (∀ q, PortfolioOf c2 pid dex q → ∀ l ∈ sided c2 q, l.entryK = index (marketAt c2 l.market) l.side) →
      ∃ n c', n ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c2 (n + m) c'') ∧
        RoundTwoOut c2 c' pid dex vault rest) :
    ∃ n c', n ≤ (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundTwoOut c c' pid dex vault (p :: rest) := by
  have h : Exit.Holder c pid dex vault p :=
    by
    have h_use := each
    simp_all only [List.nodup_cons, ne_eq, List.mem_cons, implies_true, exists_and_left,
      forall_const, forall_eq_or_imp]
    obtain ⟨left, right⟩ := once
    obtain ⟨left_1, right_1⟩ := h_use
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
  set_option tactic.hygienic false in
    cases h_case_53 :
      refresh_settled_full h (settled p (each p (.head _))) (can p (each p (.head _)))
  have fwd :
    ∃ (n : Nat),
      ∃ (c' : Chain),
        n ≤ (p :: rest).length ∧
          (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
            RoundTwoOut c c' pid dex vault (p :: rest) :=
    round_two_step_apply once ready each can settled h h_1 @ih
  simp_all only [List.nodup_cons, ne_eq, exists_and_left, forall_const, List.length_cons]

theorem round_two_nil_wrap {pid dex vault : Pubkey} {c : Chain} {todo : List Pubkey} (hx : todo = [])
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (can : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, CanPay (marketAt c l.market))
    (settled : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side) :
    ∃ n c', n ≤ todo.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundTwoOut c c' pid dex vault todo := by
  have hn : 0 ≤ todo.length := by
    subst hx
    simp_all only [ne_eq, List.length_nil, Std.le_refl]
  have step0 : ∀ m c'', Unsigned pid c m c'' → Unsigned pid c (0 + m) c'' :=
    by
    intro m
    intro c''
    intro _
    subst hx
    simp_all only [ne_eq, List.length_nil, Std.le_refl, Nat.zero_add]
  have out0 : RoundTwoOut c c pid dex vault todo :=
    by
    set_option tactic.hygienic false in cases h_case_7 : hx
    subst h_case_7
    have fwd : RoundTwoOut c c pid dex vault [] :=
      roundTwoOut_refl ready there lives numbers can settled
    simp_all only [ne_eq, Nat.zero_add, implies_true, List.length_nil, Std.le_refl]
  subst hx
  simp_all only [ne_eq, Nat.zero_add, implies_true, List.length_nil, Std.le_refl, Nat.le_zero_eq,
    exists_and_left, exists_eq_left]
  (grind [])

theorem round_two_nil_simp {pid dex vault : Pubkey} {c : Chain}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (can : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, CanPay (marketAt c l.market))
    (settled : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side) :
    ∃ x, (∀ m c'', Unsigned pid x m c'' → Unsigned pid c m c'') ∧ RoundTwoOut c x pid dex vault [] := by
  have fwd : RoundTwoOut c c pid dex vault [] :=
    roundTwoOut_refl ready there lives numbers can settled
  simp_all only [ne_eq]
  (grind [roundTwoOut_refl])

theorem round_two {pid dex vault : Pubkey} : ∀ (todo : List Pubkey) {c : Chain},
    todo.Nodup → Exit.Ready c pid dex vault → DexOf c pid dex →
    (c.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c pid dex →
    (∀ p ∈ todo, PortfolioOf c pid dex p) →
    (∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, CanPay (marketAt c l.market)) →
    (∀ q, PortfolioOf c pid dex q → ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side) →
    ∃ n c', n ≤ todo.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundTwoOut c c' pid dex vault todo := by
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
      ∃ (x : Chain),
        (∀ (m : Nat) (c'' : Chain), Unsigned pid x m c'' → Unsigned pid c m c'') ∧
          RoundTwoOut c x pid dex vault [] :=
      round_two_nil_simp a_1 a_2 a_3 a_4 a_6 a_7
    simp_all only [List.nodup_nil, ne_eq, List.not_mem_nil, false_implies, implies_true,
      List.length_nil, Nat.le_zero_eq, exists_and_left, exists_eq_left, Nat.zero_add]
  · rename_i a a_1 a_2 a_3 a_4 a_5 a_6 a_7
    have fwd :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ (head :: tail).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              RoundTwoOut c c' pid dex vault (head :: tail) :=
      round_two_cons a a_1 a_2 a_3 a_4 a_5 a_6 a_7 @tail_ih
    have fwd_1 :
      ∃ (x : Chain),
        (∀ (m : Nat) (c'' : Chain), Unsigned pid x m c'' → Unsigned pid c m c'') ∧
          RoundTwoOut c x pid dex vault [] :=
      round_two_nil_simp a_1 a_2 a_3 a_4 a_6 a_7
    simp_all only [ne_eq, exists_and_left, List.nodup_cons, List.mem_cons, forall_eq_or_imp,
      List.length_cons]

theorem owes_of_active_good {dep : Deployment} {c : Chain} {dex : Pubkey}
    (q_good : ∀ q, PortfolioOf c dep.progId dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ ReachedWithLossesInFull dep dex l.market c ∧
      LossesFit c dep.progId dex l.market)
    {q : Pubkey} (hq : PortfolioOf c dep.progId dex q) {l : Rec.Leg} (hl : l ∈ positions c q) :
    (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c dep.progId dex l.market ∧
      Lent.Owes c dep.progId dex l.market := by
  have g :
    (marketAt c l.market).status = STATUS_ACTIVE ∧
      ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
    by
    have h_use := q_good
    have fwd :
      (marketAt c l.market).status = STATUS_ACTIVE ∧
        ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      q_good q hq l hl
    simp_all only [and_self]
  have h_use := Lent.owes_reached g.2.1
  simp_all only [and_self]

theorem everyGainPaid_ready {dep : Deployment} {c : Chain} {dex : Pubkey} {traders : List Pubkey}
    (reached : Reached Percolator.Core.program dep c) (there : DexOf c dep.progId dex)
    (only : OnlyItSigns dep (dexAt c dex).vaultPda)
    (few : tokens c (dexAt c dex).vaultPda < most)
    (sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (allTraders : ∀ p, PortfolioOf c dep.progId dex p → positions c p ≠ [] → p ∈ traders)
    (good : ∀ p ∈ traders, PaysOwnLosses c p ∧ ∀ l ∈ positions c p, (marketAt c l.market).status = STATUS_ACTIVE ∧
      ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market) :
    Exit.Ready c dep.progId dex (dexAt c dex).vaultPda ∧ (c.acctOrEmpty dex).lamports ≠ 0 ∧
    Exit.Numbers c dep.progId dex ∧
    (∀ p, PortfolioOf c dep.progId dex p → p ∉ traders →
      ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) ∧
    (∀ q, PortfolioOf c dep.progId dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c dep.progId dex l.market ∧
        Lent.Owes c dep.progId dex l.market) := by
  have ss :
    Sane c dep.progId dex ∧
      (OnlyItSigns dep (dexAt c dex).vaultPda →
        Audit.Headline.VaultIsThere c dex ∧ VaultCovers c dep.progId dex (dexAt c dex).vaultPda) :=
    by
    have h_use := Proofs.HistoryMoneyAll.staysSane Proofs.Never.opsStep dep c dex reached there
    simp_all only [ne_eq, forall_const, and_self]
  have usable :
    Audit.Headline.VaultIsThere c dex ∧ VaultCovers c dep.progId dex (dexAt c dex).vaultPda :=
    by
    have h_use := ss
    simp_all only [ne_eq, and_self, imp_self, forall_const]
  have tok : (c.acctOrEmpty (dexAt c dex).vaultPda).data.size = 165 := usable.1.1.2.1
  have ex : Audit.Exact.ExactCounts c dep.progId dex :=
    by
    have h_use := Proofs.Exact.reached_exact_of Proofs.Never.opsStep reached dex
    simp_all only [ne_eq, and_self, imp_self, and_true]
  have ready : Exit.Ready c dep.progId dex (dexAt c dex).vaultPda :=
    by
    simp_all only [ne_eq, and_self, imp_self, and_true]
    obtain ⟨left, right⟩ := usable
    have fwd : Exit.Ready c dep.progId dex (dexAt c dex).vaultPda :=
      { sane := ss, exact := ex, backed := right, token := tok, few := few, sizes := sizes }
    simp_all only
  have lives : (c.acctOrEmpty dex).lamports ≠ 0 :=
    by
    have h_use := ss.1.2.2.2
    simp_all only [ne_eq, and_self, imp_self, and_true, true_or, not_false_eq_true]
  have nums : Exit.Numbers c dep.progId dex := by
    intro k
    intro _
    have h_use : ∀ {x_0 : Pubkey}, MarketOf c dep.progId dex x_0 → (marketAt c x_0).marketId ≠ 0 :=
      Percolator.DexSol.numbered ss.1
    rename_i a
    have fwd : (marketAt c k).marketId ≠ 0 := h_use a
    simp_all only [ne_eq, and_self, imp_self, and_true, not_false_eq_true]
  have q_tr : ∀ q, PortfolioOf c dep.progId dex q → ∀ l ∈ positions c q, q ∈ traders :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use := allTraders
    rename_i a a_1
    have fwd : positions c q ≠ [] := List.ne_nil_of_mem a_1
    have fwd_1 : q ∈ traders := allTraders q a fwd
    have fwd_2 :
      PaysOwnLosses c q ∧
        ∀ (l : Rec.Leg),
          l ∈ positions c q →
            (marketAt c l.market).status = STATUS_ACTIVE ∧
              ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      good q fwd_1
    have fwd_3 : traders ≠ [] := List.ne_nil_of_mem fwd_1
    simp_all only [ne_eq, not_false_eq_true, implies_true, and_self, and_true, true_and]
  have setOut :
    ∀ p,
      PortfolioOf c dep.progId dex p →
        p ∉ traders → ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side :=
    by
    intro p
    intro _
    intro _
    intro l
    intro _
    rename_i a a_1 a_2
    simp_all only [ne_eq, and_self, imp_self, and_true, sided, decide_not, List.mem_filter,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    obtain ⟨left, right⟩ := usable
    obtain ⟨left_1, right_1⟩ := a_2
    have fwd : p ∈ traders := q_tr p a l left_1
    have fwd_1 :
      PaysOwnLosses c p ∧
        ∀ (l : Rec.Leg),
          l ∈ positions c p →
            (marketAt c l.market).status = STATUS_ACTIVE ∧
              ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      good p fwd
    simp_all only [not_true_eq_false]
  have q_good :
    ∀ q,
      PortfolioOf c dep.progId dex q →
        ∀ l ∈ positions c q,
          (marketAt c l.market).status = STATUS_ACTIVE ∧
            ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use := good
    rename_i a a_1
    have fwd : q ∈ traders := q_tr q a l a_1
    have fwd_1 :
      PaysOwnLosses c q ∧
        ∀ (l : Rec.Leg),
          l ∈ positions c q →
            (marketAt c l.market).status = STATUS_ACTIVE ∧
              ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      good q fwd
    simp_all only [ne_eq, true_and, and_self, imp_self, and_true]
  have allActive :
    ∀ q,
      PortfolioOf c dep.progId dex q →
        ∀ l ∈ positions c q,
          (marketAt c l.market).status = STATUS_ACTIVE ∧
            LossesFit c dep.progId dex l.market ∧ Lent.Owes c dep.progId dex l.market :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        PortfolioOf c dep.progId dex x_0 →
          ∀ {l : Rec.Leg},
            l ∈ positions c x_0 →
              (marketAt c l.market).status = STATUS_ACTIVE ∧
                LossesFit c dep.progId dex l.market ∧ Lent.Owes c dep.progId dex l.market :=
      owes_of_active_good q_good
    rename_i a a_1
    have fwd :
      (marketAt c l.market).status = STATUS_ACTIVE ∧
        ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      q_good q a l a_1
    have fwd_1 : q ∈ traders := q_tr q a l a_1
    have fwd_2 :
      PaysOwnLosses c q ∧
        ∀ (l : Rec.Leg),
          l ∈ positions c q →
            (marketAt c l.market).status = STATUS_ACTIVE ∧
              ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      good q fwd_1
    have fwd_3 :
      (marketAt c l.market).status = STATUS_ACTIVE ∧
        LossesFit c dep.progId dex l.market ∧ Lent.Owes c dep.progId dex l.market :=
      h_use a a_1
    simp_all only [ne_eq, and_self, imp_self, and_true, true_and]
  simp_all only [ne_eq, and_self, imp_self, and_true, not_false_eq_true, true_and]
  obtain ⟨left, right⟩ := usable
  (grind [])

theorem stay_trans_of {c1 c2 : Chain} {p : Pubkey} {l l1 : Rec.Leg}
    (hl1 : l1 ∈ positions c1 p) (m_eq : l1.market = l.market) (s_eq : l1.side = l.side)
    (b_eq : l1.rawBasis = l.rawBasis) (ne : l.side ≠ SIDE_FLAT)
    (f2 : ∀ l1 ∈ sided c1 p, ∃ l2 ∈ positions c2 p, l2.market = l1.market ∧ l2.side = l1.side ∧
      l2.rawBasis = l1.rawBasis) :
    ∃ l2 ∈ positions c2 p, l2.market = l.market ∧ l2.side = l.side ∧ l2.rawBasis = l.rawBasis := by
  have mem1 : l1 ∈ sided c1 p := by
    simp_all only [ne_eq, sided, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, and_imp, decide_false, Bool.not_false, and_self]
  have h_use := f2 l1 mem1
  simp_all only [ne_eq]

theorem stay_trans {c c1 c2 : Chain} {p : Pubkey}
    (f1 : ∀ l ∈ sided c p, ∃ l1 ∈ positions c1 p, l1.market = l.market ∧ l1.side = l.side ∧ l1.rawBasis = l.rawBasis)
    (f2 : ∀ l1 ∈ sided c1 p, ∃ l2 ∈ positions c2 p, l2.market = l1.market ∧ l2.side = l1.side ∧
      l2.rawBasis = l1.rawBasis)
    (l : Rec.Leg) (hl : l ∈ sided c p) :
    ∃ l2 ∈ positions c2 p, l2.market = l.market ∧ l2.side = l.side ∧ l2.rawBasis = l.rawBasis := by
  have ne : l.side ≠ SIDE_FLAT :=
    by
    have fwd :
      ∃ (l1 : Rec.Leg),
        l1 ∈ positions c1 p ∧ l1.market = l.market ∧ l1.side = l.side ∧ l1.rawBasis = l.rawBasis :=
      f1 l hl
    simp_all only [sided, ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, and_imp, not_false_eq_true]
  have h_use :=
    Exists.elim (f1 l hl) (fun l1 h1 => stay_trans_of h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 ne f2)
  have fwd :
    ∃ (l1 : Rec.Leg),
      l1 ∈ positions c1 p ∧ l1.market = l.market ∧ l1.side = l.side ∧ l1.rawBasis = l.rawBasis :=
    f1 l hl
  simp_all only [ne_eq]

theorem everyGainPaid_stay {c c1 c2 : Chain} {traders : List Pubkey}
    (f1 : ∀ p ∈ traders, ∀ l ∈ sided c p, ∃ l1 ∈ positions c1 p,
      l1.market = l.market ∧ l1.side = l.side ∧ l1.rawBasis = l.rawBasis)
    (f2 : ∀ p ∈ traders, UpToDate c2 p ∧ (∀ l ∈ positions c2 p, l.posPnl = 0) ∧
      (money c2 p : Int) = worthNow c1 p ∧
      (∀ l1 ∈ sided c1 p, ∃ l2 ∈ positions c2 p, l2.market = l1.market ∧ l2.side = l1.side ∧
        l2.rawBasis = l1.rawBasis) ∧
      (∀ l2 ∈ positions c2 p, ∃ l1 ∈ positions c1 p, l1.marketId = l2.marketId ∧ l1.market = l2.market ∧
        l1.side = l2.side ∧ l1.rawBasis = l2.rawBasis))
    {p : Pubkey} (hp : p ∈ traders) {l : Rec.Leg} (hl : l ∈ sided c p) :
    ∃ l2 ∈ positions c2 p, l2.market = l.market ∧ l2.side = l.side ∧ l2.rawBasis = l.rawBasis := by
  have h_use := stay_trans (f1 p hp) (f2 p hp).2.2.2.1 l hl
  have fwd :
    ∃ (l1 : Rec.Leg),
      l1 ∈ positions c1 p ∧ l1.market = l.market ∧ l1.side = l.side ∧ l1.rawBasis = l.rawBasis :=
    f1 p hp l hl
  have fwd_1 :
    UpToDate c2 p ∧
      (∀ (l : Rec.Leg), l ∈ positions c2 p → l.posPnl = 0) ∧
        (↑(money c2 p) : Int) = worthNow c1 p ∧
          (∀ (l1 : Rec.Leg),
              l1 ∈ sided c1 p →
                ∃ (l2 : Rec.Leg),
                  l2 ∈ positions c2 p ∧
                    l2.market = l1.market ∧ l2.side = l1.side ∧ l2.rawBasis = l1.rawBasis) ∧
            ∀ (l2 : Rec.Leg),
              l2 ∈ positions c2 p →
                ∃ (l1 : Rec.Leg),
                  l1 ∈ positions c1 p ∧
                    l1.marketId = l2.marketId ∧
                      l1.market = l2.market ∧ l1.side = l2.side ∧ l1.rawBasis = l2.rawBasis :=
    f2 p hp
  simp_all only [implies_true, and_self, and_true, true_and]

theorem everyGainPaid_finish {pid dex vault : Pubkey} {traders : List Pubkey} {c c1 c2 : Chain} {n1 n2 : Nat}
    (hn1 : n1 ≤ traders.length)
    (step1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n1 + m) c'')
    (out1 : RoundOneOut c c1 pid dex vault traders)
    (hn2 : n2 ≤ traders.length)
    (step2 : ∀ m c'', Unsigned pid c2 m c'' → Unsigned pid c1 (n2 + m) c'')
    (out2 : RoundTwoOut c1 c2 pid dex vault traders) :
    ∃ calls c', calls ≤ 2 * traders.length ∧ Unsigned pid c calls c' ∧ ∀ p ∈ traders,
      UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧
      ∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  have u2 : Unsigned pid c1 n2 c2 :=
    by
    have h_use := Nat.add_zero n2 ▸ step2 0 c2 (Unsigned.done c2)
    have fwd : Unsigned pid c (n1 + n2) c2 := step1 n2 c2 h_use
    simp_all only
  have u : Unsigned pid c (n1 + n2) c2 :=
    by
    have h_use := step1 n2 c2 u2
    simp_all only
  have stayAll :
    ∀ p ∈ traders,
      ∀ l ∈ sided c p,
        ∃ l' ∈ positions c2 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro p
    intro _
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ traders →
          ∀ {l : Rec.Leg},
            l ∈ sided c x_0 →
              ∃ (l2 : Rec.Leg),
                l2 ∈ positions c2 x_0 ∧
                  l2.market = l.market ∧ l2.side = l.side ∧ l2.rawBasis = l.rawBasis :=
      everyGainPaid_stay out1.stayFwd out2.done
    rename_i a a_1
    have fwd :
      ∃ (l2 : Rec.Leg),
        l2 ∈ positions c2 p ∧ l2.market = l.market ∧ l2.side = l.side ∧ l2.rawBasis = l.rawBasis :=
      h_use a a_1
    simp_all only
  have h_use := out2.done
  simp_all only [exists_and_left]
  (grind [])

theorem everyGainPaid_combine {pid dex vault : Pubkey} {traders : List Pubkey} {c c1 : Chain} {n1 : Nat}
    (once : traders.Nodup) (are : ∀ p ∈ traders, PortfolioOf c pid dex p)
    (hn1 : n1 ≤ traders.length)
    (step1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n1 + m) c'')
    (out1 : RoundOneOut c c1 pid dex vault traders) :
    ∃ calls c', calls ≤ 2 * traders.length ∧ Unsigned pid c calls c' ∧ ∀ p ∈ traders,
      UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧
      ∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  have can1 : ∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q, CanPay (marketAt c1 l.market) :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use := round_one_canPay out1.ready.sane out1.settled out1.all
    rename_i a a_1
    have fwd : Positions.CanPay (marketAt c1 l.market) := h_use q a l a_1
    simp_all only
  have are1 : ∀ p ∈ traders, PortfolioOf c1 pid dex p :=
    by
    intro p
    intro _
    have h_use := out1.portfolios
    have h_use_1 := are
    rename_i a
    have fwd : PortfolioOf c pid dex p := are p a
    simp_all only [implies_true]
  set_option tactic.hygienic false in
    cases h_case_45 :
      round_two traders once out1.ready out1.there out1.lives out1.numbers are1 can1 out1.settled
  simp_all only [exists_and_left]
  simp_all only [exists_and_left]
  obtain ⟨left, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  have fwd :
    ∃ (calls : Nat),
      ∃ (c' : Chain),
        calls ≤ 2 * traders.length ∧
          Unsigned pid c calls c' ∧
            ∀ (p : Pubkey),
              p ∈ traders →
                UpToDate c' p ∧
                  (∀ (l : Rec.Leg), l ∈ positions c' p → l.posPnl = 0) ∧
                    ∀ (l : Rec.Leg),
                      l ∈ sided c p →
                        ∃ (l' : Rec.Leg),
                          l' ∈ positions c' p ∧
                            l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    everyGainPaid_finish hn1 step1 out1 left left_1 right
  simp_all only [exists_and_left]

theorem everyGainPaid (dep : Deployment) (c : Chain) (dex : Pubkey) (traders : List Pubkey)
    (reached : Reached Percolator.Core.program dep c) (there : DexOf c dep.progId dex)
    (only : OnlyItSigns dep (dexAt c dex).vaultPda)
    (few : tokens c (dexAt c dex).vaultPda < most)
    (sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (once : traders.Nodup) (are : ∀ p ∈ traders, PortfolioOf c dep.progId dex p)
    (allTraders : ∀ p, PortfolioOf c dep.progId dex p → positions c p ≠ [] → p ∈ traders)
    (good : ∀ p ∈ traders, PaysOwnLosses c p ∧ ∀ l ∈ positions c p, (marketAt c l.market).status = STATUS_ACTIVE ∧
      ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market) :
    ∃ calls c', calls ≤ 2 * traders.length ∧ Unsigned dep.progId c calls c' ∧ ∀ p ∈ traders,
      UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧
      ∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  have rdy :
    Exit.Ready c dep.progId dex (dexAt c dex).vaultPda ∧
      (c.acctOrEmpty dex).lamports ≠ 0 ∧
        Exit.Numbers c dep.progId dex ∧
          (∀ p,
              PortfolioOf c dep.progId dex p →
                p ∉ traders → ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) ∧
            (∀ q,
              PortfolioOf c dep.progId dex q →
                ∀ l ∈ positions c q,
                  (marketAt c l.market).status = STATUS_ACTIVE ∧
                    LossesFit c dep.progId dex l.market ∧ Lent.Owes c dep.progId dex l.market) :=
    by
    have fwd :
      Exit.Ready c dep.progId dex (dexAt c dex).vaultPda ∧
        (c.acctOrEmpty dex).lamports ≠ 0 ∧
          Exit.Numbers c dep.progId dex ∧
            (∀ (p : Pubkey),
                PortfolioOf c dep.progId dex p →
                  ¬p ∈ traders →
                    ∀ (l : Rec.Leg),
                      l ∈ sided c p → l.entryK = index (marketAt c l.market) l.side) ∧
              ∀ (q : Pubkey),
                PortfolioOf c dep.progId dex q →
                  ∀ (l : Rec.Leg),
                    l ∈ positions c q →
                      (marketAt c l.market).status = STATUS_ACTIVE ∧
                        LossesFit c dep.progId dex l.market ∧ Lent.Owes c dep.progId dex l.market :=
      everyGainPaid_ready reached there only few sizes allTraders good
    simp_all only [ne_eq, not_false_eq_true, true_and]
    obtain ⟨left, right⟩ := fwd
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    (grind [everyGainPaid_combine])
  have each : ∀ p ∈ traders, PortfolioOf c dep.progId dex p ∧ PaysOwnLosses c p :=
    by
    intro p
    intro _
    have h_use := are
    have h_use_1 := good
    rename_i a
    have fwd :
      PaysOwnLosses c p ∧
        ∀ (l : Rec.Leg),
          l ∈ positions c p →
            (marketAt c l.market).status = STATUS_ACTIVE ∧
              ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      good p a
    simp_all only [implies_true, ne_eq, true_and, and_self]
  set_option tactic.hygienic false in
    cases h_case_53 :
      round_one traders once rdy.1 there rdy.2.1 rdy.2.2.1 each rdy.2.2.2.1 rdy.2.2.2.2
  simp_all only [implies_true, ne_eq, true_and, exists_and_left]
  simp_all only [ne_eq, exists_and_left]
  obtain ⟨left, right⟩ := rdy
  obtain ⟨left_1, right_1⟩ := h
  obtain ⟨left_2, right⟩ := right
  obtain ⟨w_1, h⟩ := right_1
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right_1⟩ := h
  obtain ⟨left_5, right⟩ := right
  (grind [everyGainPaid_combine])

end Percolator.Core.Proofs.CrossMarginFull
