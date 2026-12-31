import LeanSVM.Verify.OfferCallWorks
import Percolator.Core.Audit.TradeOp11
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.OfferCall

/-!
# What the trade examples share

The accounts of the example of Op 11, which the other trade examples start from, that what is always true holds with
them, and what every account holds after the writes of a call.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeExamples
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open LeanSVM.Verify.OfferCall.OfferCall (Replied)

/-! ### Accounts -/

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def u64 (v : UInt64) : List UInt8 := u64ToLeBytes v
def pk (n : UInt64) : List UInt8 := pubkeyToBytes (key n)
def blank (n : Nat) : List UInt8 := List.replicate n 0

def dex : ChainAcct := ⟨key 10, key 1, 1, ⟨⟨[0x50, 0x44, 0x45, 0x58] ++ blank (Rec.Dex.size.toNat - 4)⟩⟩, false⟩

/-- A market at 100 with margins of 10% and 5% and a fee of 0.1%. Without `cfg` it has no funding. -/
def market (k id oi raw legs cash owed : UInt64) (cfg : UInt64 := 0) : ChainAcct :=
  ⟨key k, key 1, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50, 0, 0, 0, 0] ++ u64 id ++ pk 10 ++ blank 32 ++ pk 32 ++ blank 96 ++
    u64 1000 ++ u64 500 ++ u64 100 ++ u64 10 ++ u64 75 ++ u64 1000000000000 ++ u64 1 ++ u64 200 ++ u64 cfg ++
    u64 100000000 ++ u64 1 ++ u64 PREM_ZERO ++ u64 K_ZERO ++ u64 K_ZERO ++ u64 oi ++ u64 oi ++ u64 raw ++
    u64 raw ++ u64 legs ++ u64 cash ++ u64 0 ++ u64 owed ++ blank 56 ++ u64 0 ++ u64 PREM_ZERO ++ blank 16⟩⟩, false⟩

/-- A record of a position. -/
def leg (side : UInt8) (id market raw gain mm im lock : UInt64) : List UInt8 :=
  [1, side, 0, 0, 0, 0, 0, 0] ++ u64 id ++ pk market ++ u64 raw ++ u64 K_ZERO ++ u64 gain ++ u64 mm ++ u64 im ++
    u64 lock

def portfolio (k owner capital locked mm im : UInt64) (legs : List UInt8) : ChainAcct :=
  ⟨key k, key 1, 1, ⟨⟨[0x50, 0x46, 0x4C, 0x4F, 0, 0, 0, 0] ++ pk 10 ++ pk owner ++ blank 32 ++ u64 capital ++
    u64 locked ++ u64 mm ++ u64 im ++ legs ++ blank (768 - legs.length)⟩⟩, false⟩

/-- 8 of cash in two locks, and a gain of 20 in market C. -/
def buyer : ChainAcct := portfolio 20 30 0 8000000 10000000 20000000
  (leg SIDE_SHORT 1 11 1000000 0 5000000 10000000 5000000 ++
   leg SIDE_SHORT 2 12 1000000 0 5000000 10000000 3000000 ++
   leg SIDE_FLAT 3 13 0 20000000 0 0 0)

def seller : ChainAcct := portfolio 21 31 100000000 5000000 5000000 10000000
  (leg SIDE_LONG 1 11 1000000 0 5000000 10000000 5000000)

def order (only : UInt8) (qty price : UInt64) : List UInt8 := [only, 0] ++ u64 qty ++ u64 price

/-! ### What is always true -/

/-- An account that the program owns is one of the list. -/
theorem listed {l : List ChainAcct} {k : Pubkey} (h : ((WitnessAuto.mkChain 1 l).acctOrEmpty k).owner = key 1) :
    ∃ a ∈ l, a.key = k := by
  cases e : (WitnessAuto.mkChain 1 l).accts k with
  | none =>
    simp only [Chain.acctOrEmpty, e] at h
    exact absurd h (by decide)
  | some a =>
    have found : l.find? (fun a => a.key == k) = some a := e
    exact ⟨a, List.mem_of_find?_eq_some found,
      eq_of_beq (List.find?_some (p := fun a : ChainAcct => a.key == k) found)⟩

theorem both {c : Chain} {k : Pubkey} (f : Rec.Leg → Nat)
    {bound : Nat} (all : heldIn c [key 20, key 21] k f ≤ bound) (ps : List Pubkey) (once : ps.Nodup)
    (are : ∀ p ∈ ps, p = key 20 ∨ p = key 21) : heldIn c ps k f ≤ bound := by
  refine Nat.le_trans ?_ all
  match ps, once, are with
  | [], _, _ => exact Nat.zero_le _
  | [p], _, are =>
    rcases are p List.mem_cons_self with rfl | rfl
    all_goals simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  | [p, q], once, are =>
    have differ : p ≠ q := fun e => (List.nodup_cons.mp once).1 (e ▸ List.mem_cons_self)
    rcases are p List.mem_cons_self with rfl | rfl <;>
      rcases are q (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
    all_goals first
      | exact absurd rfl differ
      | (simp only [heldIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  | p :: q :: r :: _, once, are =>
    have one := (List.nodup_cons.mp once)
    have two := (List.nodup_cons.mp one.2)
    have pq : p ≠ q := fun e => one.1 (e ▸ List.mem_cons_self)
    have pr : p ≠ r := fun e => one.1 (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have qr : q ≠ r := fun e => two.1 (e ▸ List.mem_cons_self)
    have hp := are p List.mem_cons_self
    have hq := are q (List.mem_cons_of_mem _ List.mem_cons_self)
    have hr := are r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    grind

/-- What is always true holds on any chain that has these two portfolios and three markets. -/
theorem sane_of {c : Chain}
    (isMarket : ∀ k, MarketOf c (key 1) (key 10) k → k ∈ [key 11, key 12, key 13])
    (isPortfolio : ∀ k, PortfolioOf c (key 1) (key 10) k → k = key 20 ∨ k = key 21)
    (sums : ∀ k ∈ [key 11, key 12, key 13], let m := marketAt c k
      heldIn c [key 20, key 21] k (Positions.units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
      heldIn c [key 20, key 21] k (Positions.units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
      heldIn c [key 20, key 21] k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
      heldIn c [key 20, key 21] k (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat)
    (totals : ∀ p ∈ [key 20, key 21], SumsExact (c.acctOrEmpty p).data)
    (free : ∀ p ∈ [key 20, key 21], ∀ j < 8, (positionIn (c.acctOrEmpty p).data j).active = 0 →
      positionIn (c.acctOrEmpty p).data j = noPosition)
    (once : ∀ p ∈ [key 20, key 21], ((positions c p).map (·.marketId)).Nodup)
    (real : ∀ p ∈ [key 20, key 21], ∀ l ∈ positions c p,
      MarketOf c (key 1) (key 10) l.market ∧ l.marketId = (marketAt c l.market).marketId ∧
      (l.side ≠ SIDE_FLAT ∨ 0 < l.posPnl) ∧ (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.side ≠ SIDE_FLAT → (marketAt c l.market).status ≠ STATUS_RESOLVED) ∧
      l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57)
    (limits : ∀ k ∈ [key 11, key 12, key 13],
      Limits (marketAt c k) ∧ (marketAt c k).premiumSlot.toNat ≤ c.slot.toNat)
    (held : ∀ k ∈ [key 10, key 11, key 12, key 13, key 20, key 21], (c.acctOrEmpty k).lamports ≠ 0) :
    Sane c (key 1) (key 10) := by
  refine ⟨fun ps once' all k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have are := fun p h => isPortfolio p (all p h)
    obtain ⟨a, b, d, e⟩ := sums k (isMarket k hk)
    exact ⟨both _ a ps once' are, both _ b ps once' are, both _ d ps once' are, both _ e ps once' are⟩
  · have mem : p ∈ [key 20, key 21] := by
      rcases isPortfolio p hp with rfl | rfl <;> decide
    exact ⟨totals p mem, free p mem, once p mem, real p mem⟩
  · exact limits k (isMarket k hk)
  · refine held k ?_
    rcases hk with ⟨rfl, -⟩ | hk | hk
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left [key 20, key 21] (isMarket k hk))
    · rcases isPortfolio k hk with rfl | rfl <;> decide

theorem mem_of_lookup {k : Pubkey} {d : ByteArray} : ∀ {l : List (Pubkey × ByteArray)}, l.lookup k = some d →
    (k, d) ∈ l
  | [], h => nomatch h
  | (x, y) :: rest, h => by
    rw [List.lookup_cons] at h
    split at h
    · next is =>
      rw [eq_of_beq is, Option.some.inj h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-! ### The chain after -/

/-- A chain with new data: what a key then holds. -/
theorem relooked (l : List ChainAcct) (o : List (Pubkey × ByteArray))
    (there : ∀ j ∈ o.map Prod.fst, (l.find? fun a => a.key == j).isSome) (k : Pubkey) :
    ((WitnessAuto.mkChain 1 (l.map fun a => { a with data := (o.lookup a.key).getD a.data })).acctOrEmpty k).data =
      (o.lookup k).getD ((WitnessAuto.mkChain 1 l).acctOrEmpty k).data := by
  have find : (l.map fun a => { a with data := (o.lookup a.key).getD a.data }).find? (fun a => a.key == k) =
        (l.find? (fun a => a.key == k)).map fun a => { a with data := (o.lookup a.key).getD a.data } := by
    rw [List.find?_map]
    rfl
  have new : (WitnessAuto.mkChain 1 (l.map fun a => { a with data := (o.lookup a.key).getD a.data })).accts k =
      (l.map fun a => { a with data := (o.lookup a.key).getD a.data }).find? (fun a => a.key == k) := rfl
  have old : (WitnessAuto.mkChain 1 l).accts k = l.find? (fun a => a.key == k) := rfl
  simp only [Chain.acctOrEmpty, new, old, find]
  cases e : l.find? (fun a => a.key == k) with
  | some a =>
    have same : a.key = k := eq_of_beq (List.find?_some (p := fun a : ChainAcct => a.key == k) e)
    simp only [Option.map_some, same]
  | none =>
    have none : o.lookup k = none := by
      refine List.lookup_eq_none_iff.mpr fun p mem => ?_
      refine bne_iff_ne.mpr fun eq => ?_
      have := there k (eq ▸ List.mem_map_of_mem (f := Prod.fst) mem)
      rw [e] at this
      cases this
    rw [none]
    rfl

theorem kept {c c' : Chain} {k : Pubkey}
    (h : (c'.acctOrEmpty k).lamports ≠ 0 ∨ SameAcct (c'.acctOrEmpty k) (c.acctOrEmpty k)) :
    (removeEmptied c c').acctOrEmpty k = c'.acctOrEmpty k := by
  cases is : c'.accts k with
  | none => simp only [Chain.acctOrEmpty, removeEmptied, is]
  | some a =>
    have mine : c'.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, is]
    have : ¬ (a.lamports = 0 ∧ ¬ SameAcct (c'.acctOrEmpty k) (c.acctOrEmpty k)) := fun both =>
      h.elim (fun held => held (mine ▸ both.1)) both.2
    simp only [Chain.acctOrEmpty, removeEmptied, is] at this ⊢
    rw [ite_eq_right this]

/-- The data of every account after a call. `c₂` is the chain that the writes are made on, which holds the data of
the list `l`; `C` is the chain that they leave, and `c` the chain before the instruction. -/
theorem data_after {c c₂ C : Chain} {pid : Pubkey} {o : List (Pubkey × ByteArray)} (l : List ChainAcct)
    (replied : Replied c c₂ C pid o)
    (base : ∀ j, (c₂.acctOrEmpty j).data = ((WitnessAuto.mkChain 1 l).acctOrEmpty j).data)
    (there : ∀ j ∈ o.map Prod.fst, (l.find? fun a => a.key == j).isSome)
    (held : ∀ j ∈ o.map Prod.fst, ∃ a, c₂.accts j = some a ∧ a.lamports ≠ 0)
    (size : ∀ j, (c₂.acctOrEmpty j).data.size ≤ (c.acctOrEmpty j).data.size + 10240)
    (stays : ∀ j, (c₂.acctOrEmpty j).lamports ≠ 0 ∨ SameAcct (c₂.acctOrEmpty j) (c.acctOrEmpty j)) (k : Pubkey) :
    ((removeEmptied c C).acctOrEmpty k).data =
      ((WitnessAuto.mkChain 1 (l.map fun a => { a with data := (o.lookup a.key).getD a.data })).acctOrEmpty
        k).data := by
  rw [relooked l o there k, ← base]
  cases found : o.lookup k with
  | some d =>
    have mem := mem_of_lookup found
    obtain ⟨a, was, lamports⟩ := held k (List.mem_map_of_mem (f := Prod.fst) mem)
    have new := replied.written (k, d) mem a was
    have mine : C.acctOrEmpty k = { a with data := d } := by
      simp only [Chain.acctOrEmpty, new]
    rw [kept (.inl (by rw [mine]; exact lamports)), mine]
    exact (Option.getD_some ..).symm
  | none =>
    have other : k ∉ o.map Prod.fst := by
      intro mem
      obtain ⟨⟨k', d⟩, inside, rfl⟩ := List.mem_map.mp mem
      have no := List.lookup_eq_none_iff.mp found _ inside
      simp at no
    have unchanged := replied.others k other (size k)
    rw [kept (by rw [unchanged]; exact stays k), unchanged]
    rfl

end Percolator.Core.Proofs.TradeExamples
