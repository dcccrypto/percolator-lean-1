import LeanSVM.Verify.Hygiene
import Percolator.Core.Proofs.PortfolioExamples
import Percolator.Core.Proofs.Booked
import Percolator.Proofs.KeepersPaid
import Percolator.Core.Proofs.PortfolioAgain

/-!
# An example that meets all premises of `PaidMeansSameResult`

One market with an empty pool and no cross-margin buffer to lend, two winners (7 each) and one loser (14). In the order
winner A, loser, winner B, A, the first refresh pays A nothing: the market cannot. In the order loser, A, B it is paid
at once. In both, everybody is paid at the end.
-/
set_option autoImplicit false

namespace Percolator.Proofs.KeepersExample
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Audit
  Percolator.Core.Audit.Positions
open Percolator.Audit.Keepers Percolator.Proofs.Keepers
open Percolator.Core.Audit.PortfolioText (Call resultOf)
open Percolator.Core.Proofs.PortfolioExamples (Spec key legOf headerOf marketOf marketWords portfolioWords
  bytes find_mem sum_only word_fast leg_fast read_byte)

def won : Spec := { id := 1, entryK := 99930000 }
def lost : Spec := { id := 1, entryK := 100140000, lock := 20 }
/-- The market of `won` with three positions of a coin each. -/
def big : Spec := { id := 1, units := 3000000 }
def mk : Pubkey := Percolator.Core.Proofs.PortfolioExamples.place won
def M : Rec.Market := { marketOf big with activeLegs := 3 }
def mkWords : List (Nat × UInt64) := (marketWords big).map fun p => if p.1 = 352 then (352, 3) else p

def pf (k : Pubkey) (s : Spec) : ChainAcct := ⟨k, key 1, 1, bytes 904 (portfolioWords ⟨0, [s]⟩), false⟩
def dexAcct : ChainAcct := Percolator.Core.Proofs.PortfolioExamples.dex
def vaultAcct : ChainAcct := Percolator.Core.Proofs.PortfolioExamples.vault
def mktAcct : ChainAcct := ⟨mk, key 1, 1, bytes Rec.Market.size.toNat mkWords, false⟩
def accounts : List ChainAcct := [dexAcct, pf (key 12) won, pf (key 14) won, pf (key 15) lost, vaultAcct, mktAcct]
def start : Chain := WitnessAuto.mkChain 100 accounts

def all : List Pubkey := [key 12, key 14, key 15]
def spec (p : Pubkey) : Spec := if p = key 15 then lost else won

/-! ### What the kernel checks -/

theorem once : (accounts.map (·.key)).Nodup := by decide +kernel

theorem acct {a : ChainAcct} (m : a ∈ accounts) : start.acctOrEmpty a.key = a := by
  have : start.accts a.key = some a := find_mem once m
  simp only [Chain.acctOrEmpty, this]

theorem pf_mem {p : Pubkey} (m : p ∈ all) : pf p (spec p) ∈ accounts := by
  simp only [all, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> simp [accounts, spec, show key 12 ≠ key 15 by decide,
    show key 14 ≠ key 15 by decide]

theorem pf_acct {p : Pubkey} (m : p ∈ all) : start.acctOrEmpty p = pf p (spec p) := acct (pf_mem m)
theorem dex_acct : start.acctOrEmpty (key 10) = dexAcct := acct (List.mem_cons_self ..)
theorem vault_acct : start.acctOrEmpty (key 13) = vaultAcct := acct (show vaultAcct ∈ accounts by simp [accounts])
theorem mkt_acct : start.acctOrEmpty mk = mktAcct := acct (show mktAcct ∈ accounts by simp [accounts])

/-- Everything about one of the three portfolios at the start. -/
structure Is (p : Pubkey) : Prop where
  isP : PortfolioOf start (key 1) (key 10) p
  header : portfolioAt start p = headerOf ⟨0, [spec p]⟩
  places : ∀ j < 8, positionIn (start.acctOrEmpty p).data j = if j = 0 then legOf (spec p) else noPosition
  mine : positions start p = [legOf (spec p)]
  sums : SumsExact (start.acctOrEmpty p).data

/-- What the bytes of such a portfolio say. -/
structure Read (s : Spec) : Prop where
  header : Rec.Portfolio.readBytes (bytes 904 (portfolioWords ⟨0, [s]⟩)) = headerOf ⟨0, [s]⟩
  marker : byteArrayReadU32 (bytes 904 (portfolioWords ⟨0, [s]⟩)) 0 = Rec.Portfolio.marker
  places : ∀ j < 8, positionIn (bytes 904 (portfolioWords ⟨0, [s]⟩)) j = if j = 0 then legOf s else
    Percolator.Core.Audit.noPosition
  taken : ((List.range 8).map (positionIn (bytes 904 (portfolioWords ⟨0, [s]⟩)))).filter (·.active ≠ 0) = [legOf s]
  locked : (Rec.Portfolio.readBytes (bytes 904 (portfolioWords ⟨0, [s]⟩))).totalLockedMm = s.lock
  margins : (Rec.Portfolio.readBytes (bytes 904 (portfolioWords ⟨0, [s]⟩))).totalMm = 0 ∧
    (Rec.Portfolio.readBytes (bytes 904 (portfolioWords ⟨0, [s]⟩))).totalIm = 0

local macro "read!" : term => `(⟨by
    simp only [Rec.Portfolio.readBytes, byteArrayReadPubkey, word_fast, byteArrayReadU32, read_byte]
    decide +kernel, by
    simp only [byteArrayReadU32, read_byte]
    decide +kernel, by
    simp only [leg_fast]
    decide +kernel, by
    rw [show positionIn (bytes 904 (portfolioWords ⟨0, [_]⟩)) = _ from funext (leg_fast _ _)]
    decide +kernel, by
    simp only [Rec.Portfolio.readBytes, byteArrayReadPubkey, word_fast, byteArrayReadU32, read_byte]
    decide +kernel, by
    simp only [Rec.Portfolio.readBytes, byteArrayReadPubkey, word_fast, byteArrayReadU32, read_byte]
    decide +kernel⟩)

theorem read_won : Read won := read!
theorem read_lost : Read lost := read!

theorem sums {s : Spec} (read : Read s) (side : s.side ≠ SIDE_FLAT) :
    SumsExact (bytes 904 (portfolioWords ⟨0, [s]⟩)) := by
  have sum (f : Rec.Leg → UInt64) : sumOf f (bytes 904 (portfolioWords ⟨0, [s]⟩)) = (f (legOf s)).toNat := by
    unfold sumOf
    have each : ∀ j ∈ List.range MAX_LEGS.toNat,
        (let l := positionIn (bytes 904 (portfolioWords ⟨0, [s]⟩)) j
          if l.active = 0 then 0 else (f l).toNat) = if j = 0 then (f (legOf s)).toNat else 0 := by
      intro j m
      dsimp only
      rw [read.places j (List.mem_range.mp m)]
      split
      · rfl
      · rfl
    rw [List.map_congr_left each]
    change ((List.range 8).map _).sum = _
    simp [List.range_succ]
  unfold SumsExact
  dsimp only
  refine ⟨?_, ?_, ?_, fun j lt none => ?_⟩
  · rw [sum, read.locked]
    rfl
  · rw [sum, read.margins.1]
    rfl
  · rw [sum, read.margins.2]
    rfl
  · rw [read.places j lt] at none ⊢
    split
    · rename_i z
      rw [ite_eq_left z] at none
      rcases none with none | none
      · exact absurd (show (1 : UInt8) = 0 from none) (by decide)
      · exact absurd none side
    · exact ⟨rfl, rfl, rfl⟩

theorem one (p : Pubkey) : spec p = won ∨ spec p = lost := by
  unfold spec
  split <;> simp

theorem is_ (p : Pubkey) (m : p ∈ all) : Is p := by
  have data : (start.acctOrEmpty p).data = bytes 904 (portfolioWords ⟨0, [spec p]⟩) := by
    rw [pf_acct m]
    rfl
  have read : Read (spec p) := by
    rcases one p with h | h <;> rw [h]
    · exact read_won
    · exact read_lost
  have header : portfolioAt start p = headerOf ⟨0, [spec p]⟩ := by
    unfold portfolioAt
    rw [data]
    exact read.header
  have side : (spec p).side ≠ SIDE_FLAT := by
    rcases one p with h | h <;> rw [h] <;> decide
  refine ⟨?_, header, fun j lt => by rw [data]; exact read.places j lt, ?_, data ▸ sums read side⟩
  · unfold PortfolioOf
    rw [header, data, pf_acct m]
    exact ⟨rfl, Percolator.Core.Proofs.PortfolioExamples.bytes_size .., read.marker, rfl⟩
  · unfold positions
    rw [data]
    exact read.taken

theorem market : marketAt start mk = M ∧ MarketOf start (key 1) (key 10) mk ∧ Limits M := by
  have read : marketAt start mk = M := by
    unfold marketAt
    rw [mkt_acct]
    decide +kernel
  have limits : Limits M := by
    unfold Limits
    decide +kernel
  refine ⟨read, ?_, limits⟩
  unfold MarketOf
  rw [read, mkt_acct]
  decide +kernel

theorem only {k : Pubkey} (own : (start.acctOrEmpty k).owner = key 1) : ∃ a ∈ accounts, a.key = k ∧
    start.acctOrEmpty k = a := by
  cases f : start.accts k with
  | some a =>
    have f' : accounts.find? (fun b => b.key == k) = some a := f
    exact ⟨a, List.mem_of_find?_eq_some f', by simpa only [beq_iff_eq] using List.find?_some f', by
      simp only [Chain.acctOrEmpty, f]⟩
  | none =>
    simp only [Chain.acctOrEmpty, f] at own
    exact absurd own (by decide)

theorem only_portfolio {k : Pubkey} (is : PortfolioOf start (key 1) (key 10) k) : k ∈ all := by
  obtain ⟨a, m, rfl, e⟩ := only is.1
  have size := is.2.1
  rw [e] at size
  simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd ((show dexAcct.data.size = 80 by decide +kernel).symm.trans size) (by decide)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact absurd ((show vaultAcct.data.size = 165 by decide +kernel).symm.trans size) (by decide)
  · exact absurd ((show mktAcct.data.size = Rec.Market.size.toNat by decide +kernel).symm.trans size) (by decide)

theorem only_market {k : Pubkey} (is : MarketOf start (key 1) (key 10) k) : k = mk := by
  obtain ⟨a, m, rfl, e⟩ := only is.1
  have size := is.2.1
  rw [e] at size
  simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd ((show dexAcct.data.size = 80 by decide +kernel).symm.trans size) (by decide)
  iterate 3
    exact absurd ((show (pf _ _).data.size = 904 from by
      unfold pf
      exact Percolator.Core.Proofs.PortfolioExamples.bytes_size ..).symm.trans size) (by decide)
  · exact absurd ((show vaultAcct.data.size = 165 by decide +kernel).symm.trans size) (by decide)
  · rfl

/-- A sum over some of the three portfolios is at most the sum over all three. -/
theorem held_le {qs : List Pubkey} (nodup : qs.Nodup) (sub : ∀ q ∈ qs, q ∈ all) (k : Pubkey) (f : Rec.Leg → Nat) :
    heldIn start qs k f ≤ heldIn start all k f := by
  unfold heldIn
  exact sum_only _ all qs nodup fun q m no => absurd (sub q m) no

theorem sane : Sane start (key 1) (key 10) := by
  refine ⟨fun ps nodup every k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have sub (q : Pubkey) (m : q ∈ ps) : q ∈ all := only_portfolio (every q m)
    obtain rfl := only_market hk
    have mine : ∀ f : Rec.Leg → Nat, heldIn start all mk f = f (legOf won) + f (legOf won) + f (legOf lost) := by
      intro f
      unfold heldIn all
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [(is_ (key 12) (by simp [all])).mine, (is_ (key 14) (by simp [all])).mine,
        (is_ (key 15) (by simp [all])).mine]
      have a : spec (key 12) = won := rfl
      have b : spec (key 14) = won := rfl
      have c : spec (key 15) = lost := rfl
      have market (s : Spec) (h : s.id = 1) : (legOf s).market = mk := by
        unfold legOf mk Percolator.Core.Proofs.PortfolioExamples.place
        rw [h]
        rfl
      rw [a, b, c]
      simp only [List.filter_cons, List.filter_nil, market won rfl, market lost rfl, decide_true, ↓reduceIte,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    dsimp only
    rw [market.1]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      refine Nat.le_trans (held_le nodup sub _ _) ?_
      rw [mine]
      decide +kernel
  · have m := only_portfolio hp
    have x := is_ p m
    have one := one p
    refine ⟨x.sums, fun j small none => ?_, ?_, fun l ml => ?_⟩
    · rw [x.places j small] at none ⊢
      split
      · rename_i z
        rw [ite_eq_left z] at none
        exact absurd (show (1 : UInt8) = 0 from none) (by decide)
      · rfl
    · rw [x.mine]
      simp
    · rw [x.mine] at ml
      obtain rfl := List.mem_singleton.mp ml
      have at_ : (legOf (spec p)).market = mk := by rcases one with h | h <;> rw [h] <;> rfl
      rw [at_, market.1]
      refine ⟨market.2.1, ?_⟩
      rcases one with h | h <;> rw [h] <;> decide +kernel
  · obtain rfl := only_market hk
    rw [market.1]
    exact ⟨market.2.2, by decide +kernel⟩
  · rcases hk with ⟨rfl, -⟩ | hk | hk
    · rw [dex_acct]; decide +kernel
    · obtain rfl := only_market hk
      rw [mkt_acct]; decide +kernel
    · rw [pf_acct (only_portfolio hk)]
      exact (by decide : (1 : UInt64) ≠ 0)

theorem backed : VaultCovers start (key 1) (key 10) (key 13) := by
  intro ks nodup
  have few : tokens start (key 13) = 1000 := by
    unfold tokens
    rw [vault_acct]
    decide +kernel
  rw [few]
  refine Nat.le_trans (sum_only _ (mk :: all) ks nodup fun k _ no => ?_) ?_
  · unfold owedBy
    dsimp only
    rw [ite_eq_right fun is => ?_, ite_eq_right fun is => ?_]
    · exact no (List.mem_cons_of_mem _ (only_portfolio is))
    · exact no (only_market is ▸ List.mem_cons_self)
  have m : owedBy start (key 1) (key 10) mk = 0 := by
    unfold owedBy
    dsimp only
    rw [ite_eq_left market.2.1, market.1]
    decide +kernel
  have p (q : Pubkey) (mq : q ∈ all) : owedBy start (key 1) (key 10) q ≤ 20 := by
    have x := is_ q mq
    unfold owedBy
    dsimp only
    rw [ite_eq_right fun is => absurd (x.isP.2.1.symm.trans is.2.1) (by decide), ite_eq_left x.isP, x.header]
    rcases one q with h | h <;> rw [h] <;> decide +kernel
  have a := p (key 12) (by simp [all])
  have b := p (key 14) (by simp [all])
  have c := p (key 15) (by simp [all])
  simp only [all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [m]
  omega

/-! ### The calls -/

theorem room_ (k : Pubkey) (qs : List Pubkey) (nodup : qs.Nodup) (sub : ∀ q ∈ qs, q ∈ all) :
    (marketAt start k).totalPosPnl.toNat + heldIn start qs k (rawGain (marketAt start k)) ≤ Positions.most := by
  by_cases is : k = mk
  · subst is
    have le := held_le nodup sub mk (rawGain (marketAt start mk))
    have sum : heldIn start all mk (rawGain M) = 14 := by
      unfold heldIn all
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [(is_ (key 12) (by simp [all])).mine, (is_ (key 14) (by simp [all])).mine,
        (is_ (key 15) (by simp [all])).mine]
      decide +kernel
    have owed : M.totalPosPnl.toNat = 0 := by decide +kernel
    rw [market.1] at le ⊢
    rw [sum] at le
    have : 14 ≤ Positions.most := by decide
    omega
  · have none : heldIn start qs k (rawGain (marketAt start k)) = 0 := by
      unfold heldIn
      refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun v mv => ?_
      obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mv
      rw [(is_ q (sub q mq)).mine]
      have at_ : (legOf (spec q)).market = mk := by rcases one q with h | h <;> rw [h] <;> rfl
      rw [List.filter_cons, at_, show decide (mk = k) = false from decide_eq_false (Ne.symm is)]
      rfl
    rw [none, Nat.add_zero]
    exact Nat.le_of_lt_succ (marketAt start k).totalPosPnl.toNat_lt


theorem gain_start (p : Pubkey) (m : p ∈ all) : gain start p 0 = (if p = key 15 then 0 else 7) ∧
    loss start p 0 = (if p = key 15 then 14 else 0) := by
  have s : slot start p 0 = legOf (spec p) := (is_ p m).places 0 (by decide)
  have at_ : (legOf (spec p)).market = mk := by rcases one p with h | h <;> rw [h] <;> rfl
  have pl : place start p 0 = M := by unfold place; rw [s, at_, market.1]
  unfold gain loss result
  rw [s, pl]
  simp only [all, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  all_goals decide +kernel

/-- What the three portfolios are after some of them were refreshed. -/
structure At (d : Chain) (S : List Pubkey) : Prop where
  sub : ∀ p ∈ S, p ∈ all
  inv : Inv (key 1) (key 10) start d S
  sane : Sane d (key 1) (key 10)
  covers : VaultCovers d (key 1) (key 10) (key 13)

theorem at_start : At start [] :=
  ⟨fun _ m => (List.not_mem_nil m).elim, inv_start sane, sane, backed⟩

theorem not_market (p : Pubkey) (m : p ∈ all) : p ≠ mk := by
  simp only [all, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> decide

/-- The accounts that are no portfolio and not the market are as at the start. -/
theorem untouched {d : Chain} {S : List Pubkey} (x : At d S) {k : Pubkey} (no : k ∉ all) (ne : k ≠ mk) :
    d.acctOrEmpty k = start.acctOrEmpty k := by
  have data : (d.acctOrEmpty k).data = (start.acctOrEmpty k).data := by
    refine x.inv.other k (fun m => no (x.sub k m)) fun p m j lt => ?_
    refine Bool.eq_false_iff.mpr fun at_ => ?_
    have at_ : (slot start p j).active ≠ 0 ∧ (slot start p j).market = k := by simpa [inMarket] using at_
    have i := is_ p (x.sub p m)
    have mem : slot start p j ∈ positions start p := mine_slot.mpr ⟨j, lt, rfl, at_.1⟩
    rw [i.mine] at mem
    have market : (legOf (spec p)).market = mk := by rcases one p with h | h <;> rw [h] <;> rfl
    rw [← at_.2, List.mem_singleton.mp mem, market] at ne
    exact ne rfl
  have f := x.inv.frame k
  rw [← data] at f
  exact f

/-- The one position of a portfolio, and its market. -/
theorem place_at {d : Chain} {S : List Pubkey} (x : At d S) (p : Pubkey) (m : p ∈ all) :
    positions d p = [slot d p 0] ∧ (slot d p 0).market = mk ∧ (slot d p 0).active ≠ 0 ∧
    (p ∉ S → slot d p 0 = legOf (spec p) ∧ unpaid d p 0 = 0) ∧
    (p ∈ S → (slot d p 0).side = SIDE_LONG ∧ (slot d p 0).entryK = M.kLong) := by
  have i := is_ p m
  have s0 : slot start p 0 = legOf (spec p) := i.places 0 (by decide)
  have taken : (slot start p 0).active ≠ 0 := by rw [s0]; exact (by decide : (1 : UInt8) ≠ 0)
  have at_ : (legOf (spec p)).market = mk := by rcases one p with h | h <;> rw [h] <;> rfl
  have long : (legOf (spec p)).side = SIDE_LONG := by rcases one p with h | h <;> rw [h] <;> rfl
  have pl : place start p 0 = M := by unfold place; rw [s0, at_, market.1]
  have fresh (no : p ∉ S) (j : Nat) : slot d p j = slot start p j := by
    have data : (d.acctOrEmpty p).data = (start.acctOrEmpty p).data := by
      refine x.inv.other p no fun q mq j lt => ?_
      refine Bool.eq_false_iff.mpr fun h => ?_
      have h : (slot start q j).active ≠ 0 ∧ (slot start q j).market = p := by simpa [inMarket] using h
      have mem : slot start q j ∈ positions start q := mine_slot.mpr ⟨j, lt, rfl, h.1⟩
      rw [(is_ q (x.sub q mq)).mine] at mem
      have market : (legOf (spec q)).market = mk := by rcases one q with h | h <;> rw [h] <;> rfl
      rw [List.mem_singleton.mp mem, market] at h
      exact not_market p m h.2.symm
    unfold slot
    rw [data]
  have zero : p ∉ S → slot d p 0 = legOf (spec p) ∧ unpaid d p 0 = 0 := by
    intro no
    have is : slot d p 0 = legOf (spec p) := (fresh no 0).trans s0
    refine ⟨is, ?_⟩
    unfold unpaid
    rw [is]
    rcases one p with h | h <;> rw [h] <;> rfl
  have again : p ∈ S → (slot d p 0).market = mk ∧ (slot d p 0).active ≠ 0 ∧ (slot d p 0).side = SIDE_LONG ∧
      (slot d p 0).entryK = M.kLong := by
    intro m'
    have is := (x.inv.port p m').slots 0 (by decide)
    rw [ite_eq_left taken] at is
    unfold slotAfter at is
    rw [s0, ite_eq_right fun c => absurd (long.symm.trans c.1) (by decide), pl] at is
    rw [is]
    refine ⟨at_, (by decide : (1 : UInt8) ≠ 0), long, ?_⟩
    change (if (legOf (spec p)).side = SIDE_FLAT then _ else index M (legOf (spec p)).side) = _
    rw [long]
    rfl
  have market0 : (slot d p 0).market = mk ∧ (slot d p 0).active ≠ 0 := by
    by_cases m' : p ∈ S
    · exact ⟨(again m').1, (again m').2.1⟩
    · rw [(zero m').1]
      exact ⟨at_, (by decide : (1 : UInt8) ≠ 0)⟩
  have others (j : Nat) (lt : j < 8) (ne : j ≠ 0) : slot d p j = Percolator.Core.Audit.noPosition := by
    have none : slot start p j = Percolator.Core.Audit.noPosition := by
      unfold slot
      rw [i.places j lt, ite_eq_right ne]
    by_cases m' : p ∈ S
    · have is := (x.inv.port p m').slots j lt
      rwa [ite_eq_right (by rw [none]; exact fun h => h rfl), none] at is
    · rw [fresh m', none]
  refine ⟨?_, market0.1, market0.2, zero, fun m' => ⟨(again m').2.2.1, (again m').2.2.2⟩⟩
  unfold positions
  have each : (List.range 8).map (positionIn (d.acctOrEmpty p).data) =
      (List.range 8).map fun j => if j = 0 then slot d p 0 else Percolator.Core.Audit.noPosition := by
    refine List.map_congr_left fun j mj => ?_
    split
    · subst j; rfl
    · exact others j (List.mem_range.mp mj) ‹_›
  rw [each]
  have no : decide (Percolator.Core.Audit.noPosition.active ≠ 0) = false := by decide
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    Nat.reduceEqDiff, ↓reduceIte, List.filter_cons, List.filter_nil, no, Bool.false_eq_true,
    show decide ((slot d p 0).active ≠ 0) = true from decide_eq_true market0.2]

/-- The market's money, from what is unpaid. -/
theorem money_at {d : Chain} {S : List Pubkey} (x : At d S) :
    OnlyMoneyMoved M (marketAt d mk) ∧ (marketAt d mk).crossMarginBuffer.toNat = 0 ∧
    (marketAt d mk).totalPosPnl.toNat = (S.map fun q => unpaid d q 0).sum ∧
    (marketAt d mk).realizedPool.toNat + (S.map fun q => paidSoFar start d q 0).sum =
      (S.map fun q => loss start q 0).sum := by
  have out : mk ∉ S := fun m => not_market mk (x.sub _ m) rfl
  have a := x.inv.money mk out
  have one_ (f : Pubkey → Nat → Nat) : total start mk S f = (S.map fun q => f q 0).sum := by
    unfold total
    refine congrArg List.sum (List.map_congr_left fun q m => ?_)
    have i := is_ q (x.sub q m)
    have s0 : slot start q 0 = legOf (spec q) := i.places 0 (by decide)
    have at_ : (legOf (spec q)).market = mk := by rcases one q with h | h <;> rw [h] <;> rfl
    refine over_single (j := 0) List.nodup_range (by decide) ?_ fun j mj h => ?_
    · unfold inMarket
      rw [s0, at_]
      exact decide_eq_true ⟨(by decide : (1 : UInt8) ≠ 0), rfl⟩
    · have h : (slot start q j).active ≠ 0 ∧ (slot start q j).market = mk := by simpa [inMarket] using h
      refine Classical.byContradiction fun ne => h.1 ?_
      unfold slot
      rw [i.places j (List.mem_range.mp mj), ite_eq_right ne]
      rfl
  have only := a.only
  rw [market.1] at only
  have is : MarketOf d (key 1) (key 10) mk := by
    have owner := congrArg ChainAcct.owner (x.inv.frame mk)
    have off (i : Nat) (h : i < 4) := x.inv.off mk out i (by
      intro o mo
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mo
      have : Rec.Market.realizedPoolOff.toNat = 360 ∧ Rec.Market.crossMarginBufferOff.toNat = 368 ∧
          Rec.Market.totalPosPnlOff.toNat = 376 ∧ Rec.Market.crossMarginLentOff.toNat = 384 := by decide
      omega)
    refine ⟨owner.trans market.2.1.1, (x.inv.size mk out).trans market.2.1.2.1, ?_, ?_⟩
    · have : byteArrayReadU32 (d.acctOrEmpty mk).data 0 = byteArrayReadU32 (start.acctOrEmpty mk).data 0 := by
        unfold byteArrayReadU32
        simp only [Nat.zero_add]
        rw [off 0 (by decide), off 1 (by decide), off 2 (by decide), off 3 (by decide)]
      exact this.trans market.2.1.2.2.1
    · rw [only]
      rfl
  have lim := (x.sane.2.2.1 mk is).1
  have limits := lim.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have zero : (marketAt d mk).maxFrontBps = 0 := by rw [only]; rfl
  have lent : (marketAt d mk).crossMarginLent.toNat = 0 := by
    rw [limits.2.1 zero]
    rfl
  have ins := a.crossMarginBacked
  have cash := a.cash
  have owed := a.owed
  rw [market.1] at ins cash owed
  have m0 : M.crossMarginBuffer.toNat = 0 ∧ M.crossMarginLent.toNat = 0 ∧ M.realizedPool.toNat = 0 ∧
      M.totalPosPnl.toNat = 0 := by
    decide +kernel
  have u0 : (S.map fun q => unpaid start q 0).sum = 0 := by
    refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun v mv => ?_
    obtain ⟨q, m, rfl⟩ := List.mem_map.mp mv
    unfold unpaid slot
    rw [(is_ q (x.sub q m)).places 0 (by decide)]
    rcases one q with h | h <;> rw [h] <;> rfl
  rw [one_, one_] at cash owed
  refine ⟨only, by omega, by omega, by omega⟩

/-- What a refresh pays, when the market has this pool and owes this much. -/
def pays (cash owed gain : Nat) : Nat := if owed ≤ cash then gain else cash - (owed - gain)

/-- **One refresh in the example**: it can be made, and this is what stays unpaid. -/
theorem step {d : Chain} {S : List Pubkey} (x : At d S) (p : Pubkey) (m : p ∈ all) (cash owed gn : Nat)
    (hcash : cash + (S.map fun q => paidSoFar start d q 0).sum = (S.map fun q => loss start q 0).sum)
    (howed : owed = (S.map fun q => unpaid d q 0).sum) (small : owed ≤ 100)
    (hgain : gn = if p ∈ S then unpaid d p 0 else if p = key 15 then 0 else 7) :
    ∃ d', At d' (add S p) ∧ unpaid d' p 0 = gn - pays cash (owed - unpaid d p 0 + gn) gn ∧
      (∀ q ∈ all, q ≠ p → unpaid d' q 0 = unpaid d q 0) ∧
      ∀ ps c', Refreshes (key 1) (key 10) d' ps c' → Refreshes (key 1) (key 10) d (p :: ps) c' := by
  obtain ⟨mine, at_, taken, fresh, again⟩ := place_at x p m
  obtain ⟨only, ins, owedIs, cashIs⟩ := money_at x
  have owedM : (marketAt d mk).totalPosPnl.toNat = owed := owedIs.trans howed.symm
  have cashM : (marketAt d mk).realizedPool.toNat = cash := by omega
  have isP : PortfolioOf d (key 1) (key 10) p := by
    by_cases s : p ∈ S
    · exact (x.inv.port p s).isP
    have data : (d.acctOrEmpty p).data = (start.acctOrEmpty p).data := by
      refine x.inv.other p s fun q mq j lt => ?_
      refine Bool.eq_false_iff.mpr fun h => ?_
      have h : (slot start q j).active ≠ 0 ∧ (slot start q j).market = p := by simpa [inMarket] using h
      have mem : slot start q j ∈ positions start q := mine_slot.mpr ⟨j, lt, rfl, h.1⟩
      rw [(is_ q (x.sub q mq)).mine] at mem
      have market : (legOf (spec q)).market = mk := by rcases one q with h | h <;> rw [h] <;> rfl
      rw [List.mem_singleton.mp mem, market] at h
      exact not_market p m h.2.symm
    have owner := congrArg ChainAcct.owner (x.inv.frame p)
    have i := (is_ p m).isP
    unfold PortfolioOf portfolioAt at i ⊢
    rw [data]
    exact ⟨owner.trans i.1, i.2⟩
  have out : mk ∉ S := fun h => not_market mk (x.sub _ h) rfl
  have isM : MarketOf d (key 1) (key 10) mk ∧ (marketAt d mk).marketId = 1 := by
    have owner := congrArg ChainAcct.owner (x.inv.frame mk)
    have off (i : Nat) (h : i < 4) := x.inv.off mk out i (by
      intro o mo
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mo
      have : Rec.Market.realizedPoolOff.toNat = 360 ∧ Rec.Market.crossMarginBufferOff.toNat = 368 ∧
          Rec.Market.totalPosPnlOff.toNat = 376 ∧ Rec.Market.crossMarginLentOff.toNat = 384 := by decide
      omega)
    refine ⟨⟨owner.trans market.2.1.1, (x.inv.size mk out).trans market.2.1.2.1, ?_, ?_⟩, ?_⟩
    · have : byteArrayReadU32 (d.acctOrEmpty mk).data 0 = byteArrayReadU32 (start.acctOrEmpty mk).data 0 := by
        unfold byteArrayReadU32
        simp only [Nat.zero_add]
        rw [off 0 (by decide), off 1 (by decide), off 2 (by decide), off 3 (by decide)]
      exact this.trans market.2.1.2.2.1
    · rw [only]; rfl
    · rw [only]; rfl
  have dexSame : d.acctOrEmpty (key 10) = start.acctOrEmpty (key 10) := untouched x (by decide) (by decide +kernel)
  have vaultSame : d.acctOrEmpty (key 13) = start.acctOrEmpty (key 13) := untouched x (by decide) (by decide +kernel)
  have metasOnce : (([⟨key 10, false⟩, ⟨p, true⟩, ⟨mk, true⟩] : List TxAccMeta).map TxAccMeta.key).Nodup := by
    simp only [all, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> decide +kernel
  have setup : LocalTxSetup d [⟨key 10, false⟩, ⟨p, true⟩, ⟨mk, true⟩] [] ⟨#[IxOp.refreshLeg]⟩ (key 1) := by
    refine ⟨fun a ma => ?_, (by decide : 3 ≤ MAX_TX_ACCOUNTS), (by decide : 1 ≤ PACKET_DATA_SIZE), metasOnce⟩
    have le : (d.acctOrEmpty a.key).data.size ≤ 904 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
      rcases ma with rfl | rfl | rfl
      · change (d.acctOrEmpty (key 10)).data.size ≤ 904
        rw [dexSame, dex_acct]
        decide +kernel
      · change (d.acctOrEmpty p).data.size ≤ 904
        rw [isP.2.1]
        decide
      · change (d.acctOrEmpty mk).data.size ≤ 904
        rw [isM.1.2.1]
        decide
    exact Nat.le_trans le (by decide)
  let r : Call IxOp.refreshLeg := ⟨d, key 1, [], ⟨#[IxOp.refreshLeg]⟩,
    [⟨key 10, false⟩, ⟨p, true⟩, ⟨mk, true⟩], defaultCpiHandler, [], fun _ _ => none, show 2 ≤ 3 by decide,
    setup.bounds, ⟨show 0 < 1 by decide, rfl⟩, defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked_nil⟩
  have rmine : r.mine = [slot d p 0] := mine
  have keys : r.markets.map (·.key) = [mk] := rfl
  have rm : r.m (slot d p 0) = marketAt d mk := by
    change marketAt d (slot d p 0).market = _
    rw [at_]
  -- the result of the position
  have result : r.gain (slot d p 0) = gn ∧ r.debt (slot d p 0) = 0 := by
    have res : r.result (slot d p 0) = resultOf M owed (slot d p 0) := by
      unfold Call.result
      rw [rm, owedM]
      exact (money_only only _ _).1
    by_cases s : p ∈ S
    · obtain ⟨side, entry⟩ := again s
      have zero : r.result (slot d p 0) = 0 := by
        rw [res]
        refine result_zero fun _ => ?_
        rw [side, entry]
        rfl
      have g : gn = unpaid d p 0 := by rw [hgain, ite_eq_left s]
      refine ⟨?_, ?_⟩
      · unfold Call.gain
        rw [zero, Int.add_zero, Int.toNat_natCast, g]
        rfl
      · unfold Call.debt Call.loss
        rw [zero, Int.add_zero]
        omega
    · have is := (fresh s).1
      have g : gn = if p = key 15 then 0 else 7 := by rw [hgain, ite_eq_right s]
      by_cases l : p = key 15
      · have sp : spec p = lost := by unfold spec; rw [ite_eq_left l]
        rw [sp] at is
        have value : resultOf M owed (legOf lost) = -14 := by
          have raw : (legOf lost).rawBasis.toNat = 1000000 := rfl
          have entry : (legOf lost).entryK.toNat = 100140000 := rfl
          have now : (index M (legOf lost).side).toNat = 100000000 := rfl
          have live : (legOf lost).side ≠ SIDE_FLAT := by decide
          have scale : POS_SCALE.toNat = 1000000 ∧ K_SCALE.toNat = 10000 := by decide
          unfold resultOf
          rw [ite_eq_right live, raw, entry, now, scale.1, scale.2]
          have : (Percolator.Core.Impl.Settle.most.toNat : Int) = Positions.most := rfl
          have : (Positions.most : Int) = 18446744073709551615 := by decide
          dsimp only
          omega
        rw [is, value] at res
        have pnl : (legOf lost).posPnl.toNat = 0 := rfl
        have lock : (legOf lost).lockedMm.toNat = 20 := by decide
        rw [g, ite_eq_left l, is]
        unfold Call.gain Call.debt Call.loss
        rw [res, pnl, lock]
        exact ⟨rfl, rfl⟩
      · have sp : spec p = won := by unfold spec; rw [ite_eq_right l]
        rw [sp] at is
        have value : resultOf M owed (legOf won) = 7 := by
          have raw : (legOf won).rawBasis.toNat = 1000000 := rfl
          have entry : (legOf won).entryK.toNat = 99930000 := rfl
          have now : (index M (legOf won).side).toNat = 100000000 := rfl
          have live : (legOf won).side ≠ SIDE_FLAT := by decide
          have scale : POS_SCALE.toNat = 1000000 ∧ K_SCALE.toNat = 10000 := by decide
          have pnl : (legOf won).posPnl.toNat = 0 := rfl
          unfold resultOf
          rw [ite_eq_right live, raw, entry, now, scale.1, scale.2, pnl]
          have : Positions.most = 18446744073709551615 := by decide
          dsimp only
          omega
        rw [is, value] at res
        have pnl : (legOf won).posPnl.toNat = 0 := rfl
        rw [g, ite_eq_right l, is]
        unfold Call.gain Call.debt Call.loss
        rw [res, pnl]
        exact ⟨rfl, by
          have : (-(((0 : Nat) : Int) + 7)).toNat = 0 := rfl
          rw [this]
          exact Nat.zero_sub _⟩
  have paid : r.paid (slot d p 0) = pays cash (owed - unpaid d p 0 + gn) gn := by
    have status : (marketAt d mk).status = STATUS_ACTIVE := by rw [only]; rfl
    have funds_ : funds (marketAt d mk) = cash := by
      unfold funds
      rw [ins, cashM, Nat.zero_min]
      omega
    unfold Call.paid Positions.payable pays
    dsimp only
    rw [rm, ite_eq_right (not_not_intro status), funds_, owedM, result.1, cashM]
    rfl
  have ok : r.ok := by
    refine (Percolator.Core.Proofs.PortfolioWorkable.oneOfThemWorks r (key 13) x.sane x.covers ?_ ?_ isP ?_ ?_
      (by change metaIsWritable _ _ = true
          simp [metaIsWritable, r]) (fun a ma => ?_)).1 rfl fun l ml broke => ?_
    · change tokens d (key 13) < _
      unfold tokens
      rw [vaultSame, vault_acct]
      decide +kernel
    · change DexOf d (key 1) (key 10)
      unfold DexOf
      rw [dexSame, dex_acct]
      exact ⟨rfl, by decide +kernel, by decide +kernel⟩
    · rw [keys, rmine]
      exact List.Perm.of_eq (congrArg (fun k => [k]) at_.symm)
    · change (([mk] : List Pubkey).map fun k => (marketAt d k).marketId.toNat).Pairwise (· < ·)
      exact List.pairwise_singleton _ _
    · obtain rfl := List.mem_singleton.mp (show a ∈ [_] from ma)
      change metaIsWritable _ _ = true
      simp [metaIsWritable, r]
    · rw [rmine] at ml
      obtain rfl := List.mem_singleton.mp ml
      unfold Call.Broke Call.missing at broke
      rw [result.2, Nat.zero_sub] at broke
      exact Nat.lt_irrefl 0 broke
  have happened : r.Happened := ⟨ok, x.sane⟩
  have isP0 : PortfolioOf start (key 1) (key 10) p := (is_ p m).isP
  have sub : ∀ q ∈ add S p, q ∈ all := fun q mq => by
    rcases mem_add.mp mq with rfl | mq
    · exact m
    · exact x.sub q mq
  have inv' : Inv (key 1) (key 10) start r.after (add S p) := by
    refine next sane x.inv happened rfl rfl isP0 fun k => ?_
    have nodup : (add S p).Nodup := by
      unfold add
      split
      · exact x.inv.nodup
      · exact List.nodup_cons.mpr ⟨‹_›, x.inv.nodup⟩
    exact room_ k _ nodup sub
  have covers' : VaultCovers r.after (key 1) (key 10) (key 13) := by
    have apart : key 13 ∉ r.portfolio.key :: r.markets.map (·.key) := by
      change key 13 ∉ [p, mk]
      simp only [all, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> decide +kernel
    have booked := Percolator.Core.Proofs.PortfolioAgain.moneyIsThere r (.inl rfl) happened (key 10) (key 13) apart
    refine Percolator.Core.Proofs.Booked.balanced_keeps ?_ booked x.covers
    change ([p, mk] : List Pubkey).Nodup
    exact List.nodup_cons.mpr ⟨fun h => not_market p m (List.mem_singleton.mp h), List.pairwise_singleton _ _⟩
  have after : unpaid r.after p 0 = gn - pays cash (owed - unpaid d p 0 + gn) gn := by
    obtain ⟨L, A, table⟩ := Percolator.Core.Proofs.PortfolioThen.refresh_table happened
    obtain ⟨i, hi, ha, isL, isA⟩ := table.records 0 (by decide) taken
    have mem : L[i] ∈ r.mine := table.perm.mem_iff.mp (List.getElem_mem hi)
    have notBroke := Percolator.Core.Proofs.PortfolioMoney.brokeIsRefused r rfl happened _ mem
    have notGoes : ¬ r.Goes L[i] := fun goes => goes.elim (fun broke => notBroke broke.2)
      (fun spent => absurd spent.1 (show IxOp.refreshLeg ≠ IxOp.liquidate by decide))
    have isL : L[i] = slot d p 0 := isL
    have isA : A[i] = slot r.after p 0 := isA
    unfold unpaid
    by_cases done : r.Done L[i]
    · have none := table.gone i hi ha (.inr done)
      rw [← isA, none]
      change 0 = gn - pays cash (owed - unpaid d p 0 + gn) gn
      rw [← paid, ← result.1, ← isL, done.2, Nat.sub_self]
    · have now := (table.stays i hi ha notGoes done).unpaid
      rw [isA, isL] at now
      rw [now, result.1, paid]
      rfl
  refine ⟨r.after, ⟨sub, inv', ?_, covers'⟩, after, fun q mq ne => ?_, fun ps c' h => ?_⟩
  · exact Percolator.Core.Proofs.PortfolioSane.sane_after (r := r) (.inl rfl) happened
  · have same : r.after.acctOrEmpty q = d.acctOrEmpty q := by
      refine (refresh_frame happened).2.1 q ne fun l ml => ?_
      rw [rmine] at ml
      obtain rfl := List.mem_singleton.mp ml
      rw [at_]
      exact (not_market q mq).symm
    unfold unpaid slot
    rw [same]
  · exact Refreshes.next r happened rfl rfl h

/-! ### The example -/

/-- A portfolio whose one position has no unpaid gain is paid. -/
theorem paid_of {d : Chain} {S : List Pubkey} (x : At d S) {p : Pubkey} (m : p ∈ all) (none : unpaid d p 0 = 0) :
    Paid d p := by
  intro l ml _
  rw [(place_at x p m).1] at ml
  obtain rfl := List.mem_singleton.mp ml
  exact UInt64.toNat_inj.mp none

/-- Winner A is key 12, winner B key 14, the loser key 15. In the first order the first refresh of A pays nothing. -/
theorem order_example : ∃ c₁ c₂ d,
    Refreshes (key 1) (key 10) start [key 12, key 15, key 14, key 12] c₁ ∧
    Refreshes (key 1) (key 10) start [key 15, key 12, key 14] c₂ ∧
    (∀ p, p ∈ [key 12, key 15, key 14, key 12] ↔ p ∈ [key 15, key 12, key 14]) ∧
    RoomForGains start [key 12, key 15, key 14, key 12] ∧
    (∀ p ∈ [key 12, key 15, key 14, key 12], Audit.Keepers.Paid c₁ p ∧ Audit.Keepers.Paid c₂ p) ∧
    Refreshes (key 1) (key 10) start [key 12] d ∧ ¬Audit.Keepers.Paid d (key 12) := by
  have a : key 12 ∈ all := by simp [all]
  have b : key 14 ∈ all := by simp [all]
  have l : key 15 ∈ all := by simp [all]
  have g0 (p : Pubkey) (m : p ∈ all) := gain_start p m
  have u0 (p : Pubkey) (m : p ∈ all) : unpaid start p 0 = 0 := ((place_at at_start p m).2.2.2.1 List.not_mem_nil).2
  have n1 : key 12 ≠ key 15 := by decide
  have n2 : key 14 ≠ key 15 := by decide
  have n3 : key 12 ≠ key 14 := by decide
  -- first order: A, loser, B, A
  obtain ⟨d1, x1, v1, o1, r1⟩ := step at_start (key 12) a 0 0 7 (by simp) (by simp) (by decide)
    (by simp [n1])
  rw [u0 _ a] at v1
  have v1 : unpaid d1 (key 12) 0 = 7 := v1
  have w1b : unpaid d1 (key 14) 0 = 0 := (o1 _ b n3.symm).trans (u0 _ b)
  have w1l : unpaid d1 (key 15) 0 = 0 := (o1 _ l n1.symm).trans (u0 _ l)
  have s1 : add [] (key 12) = [key 12] := by decide
  rw [s1] at x1
  obtain ⟨d2, x2, v2, o2, r2⟩ := step x1 (key 15) l 0 7 0 (by
      simp [paidSoFar, v1, (g0 _ a).1, (g0 _ a).2, n1]) (by simp [v1]) (by decide)
    (by simp [show key 15 ∉ [key 12] by decide])
  have v2 : unpaid d2 (key 15) 0 = 0 := v2.trans (Nat.zero_sub _)
  have w2a : unpaid d2 (key 12) 0 = 7 := (o2 _ a n1).trans v1
  have w2b : unpaid d2 (key 14) 0 = 0 := (o2 _ b n2).trans w1b
  have s2 : add [key 12] (key 15) = [key 15, key 12] := by decide
  rw [s2] at x2
  obtain ⟨d3, x3, v3, o3, r3⟩ := step x2 (key 14) b 14 7 7 (by
      simp [paidSoFar, v2, w2a, (g0 _ a).1, (g0 _ a).2, (g0 _ l).1, (g0 _ l).2, n1])
    (by simp [v2, w2a]) (by decide) (by simp [show key 14 ∉ [key 15, key 12] by decide, n2])
  rw [w2b] at v3
  have v3 : unpaid d3 (key 14) 0 = 0 := v3
  have w3a : unpaid d3 (key 12) 0 = 7 := (o3 _ a n3).trans w2a
  have w3l : unpaid d3 (key 15) 0 = 0 := (o3 _ l n2.symm).trans v2
  have s3 : add [key 15, key 12] (key 14) = [key 14, key 15, key 12] := by decide
  rw [s3] at x3
  obtain ⟨d4, x4, v4, o4, r4⟩ := step x3 (key 12) a 7 7 7 (by
      simp [paidSoFar, v3, w3a, w3l, (g0 _ a).1, (g0 _ a).2, (g0 _ b).1, (g0 _ b).2, (g0 _ l).1, (g0 _ l).2, n1, n2])
    (by simp [v3, w3a, w3l]) (by decide) (by simp [w3a])
  rw [w3a] at v4
  have v4 : unpaid d4 (key 12) 0 = 0 := v4
  have w4b : unpaid d4 (key 14) 0 = 0 := (o4 _ b n3.symm).trans v3
  have w4l : unpaid d4 (key 15) 0 = 0 := (o4 _ l n1.symm).trans w3l
  have s4 : add [key 14, key 15, key 12] (key 12) = [key 14, key 15, key 12] := by decide
  rw [s4] at x4
  -- second order: loser, A, B
  obtain ⟨e1, y1, q1, p1, t1⟩ := step at_start (key 15) l 0 0 0 (by simp) (by simp) (by decide) (by simp)
  have q1 : unpaid e1 (key 15) 0 = 0 := q1.trans (Nat.zero_sub _)
  have z1a : unpaid e1 (key 12) 0 = 0 := (p1 _ a n1).trans (u0 _ a)
  have z1b : unpaid e1 (key 14) 0 = 0 := (p1 _ b n2).trans (u0 _ b)
  have m1 : add [] (key 15) = [key 15] := by decide
  rw [m1] at y1
  obtain ⟨e2, y2, q2, p2, t2⟩ := step y1 (key 12) a 14 0 7 (by
      simp [paidSoFar, q1, (g0 _ l).1, (g0 _ l).2]) (by simp [q1]) (by decide)
    (by simp [n1])
  rw [z1a] at q2
  have q2 : unpaid e2 (key 12) 0 = 0 := q2
  have z2b : unpaid e2 (key 14) 0 = 0 := (p2 _ b n3.symm).trans z1b
  have z2l : unpaid e2 (key 15) 0 = 0 := (p2 _ l n1.symm).trans q1
  have m2 : add [key 15] (key 12) = [key 12, key 15] := by decide
  rw [m2] at y2
  obtain ⟨e3, y3, q3, p3, t3⟩ := step y2 (key 14) b 7 0 7 (by
      simp [paidSoFar, q2, z2l, (g0 _ a).1, (g0 _ a).2, (g0 _ l).1, (g0 _ l).2, n1])
    (by simp [q2, z2l]) (by decide) (by simp [show key 14 ∉ [key 12, key 15] by decide, n2])
  rw [z2b] at q3
  have q3 : unpaid e3 (key 14) 0 = 0 := q3
  have z3a : unpaid e3 (key 12) 0 = 0 := (p3 _ a n3).trans q2
  have z3l : unpaid e3 (key 15) 0 = 0 := (p3 _ l n2.symm).trans z2l
  have m3 : add [key 12, key 15] (key 14) = [key 14, key 12, key 15] := by decide
  rw [m3] at y3
  refine ⟨d4, e3, d1, r1 _ _ (r2 _ _ (r3 _ _ (r4 _ _ (.none _)))), t1 _ _ (t2 _ _ (t3 _ _ (.none _))),
    fun p => ?_, fun k qs nodup sub => ?_, fun p m => ?_, r1 _ _ (.none _), fun paid => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h => by rcases h with h | h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
  · refine room_ k qs nodup fun q mq => ?_
    have := sub q mq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl <;> assumption
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact ⟨paid_of x4 a v4, paid_of y3 a z3a⟩
    · exact ⟨paid_of x4 l w4l, paid_of y3 l z3l⟩
    · exact ⟨paid_of x4 b w4b, paid_of y3 b q3⟩
    · exact ⟨paid_of x4 a v4, paid_of y3 a z3a⟩
  · have at_ := place_at x1 (key 12) a
    have market_ : (marketAt d1 (slot d1 (key 12) 0).market).status = STATUS_ACTIVE := by
      rw [at_.2.1, (money_at x1).1]
      rfl
    have := paid (slot d1 (key 12) 0) (by rw [at_.1]; exact List.mem_singleton_self _) market_
    have none : unpaid d1 (key 12) 0 = 0 := by unfold unpaid; rw [this]; rfl
    omega

end Percolator.Proofs.KeepersExample

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Proofs.KeepersExample."
