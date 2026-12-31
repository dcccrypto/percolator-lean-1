import Percolator.Core.Proofs.PortfolioWorkable
import LeanSVM.Verify.WitnessAuto
import Percolator.Core.Proofs.ClearPositionExamples

/-! # Refresh and mode 0: small DEXs, written down byte by byte, for the examples -/
namespace Percolator.Core.Proofs.PortfolioExamples
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core.Impl Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText
open Percolator.Core.Audit.PortfolioText.Call (sum)
open Percolator.Core.Proofs.PortfolioWorkable

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩

/-! ### Accounts from words -/

/-- Zero except for the listed words. -/
def byte (size : Nat) (ws : List (Nat × UInt64)) (i : Nat) : UInt8 :=
  if i < size then ((ws.lookup (i / 8 * 8)).getD 0 >>> UInt64.ofNat (8 * (i % 8))).toUInt8 else 0
def bytes (size : Nat) (ws : List (Nat × UInt64)) : ByteArray := ⟨⟨(List.range size).map (byte size ws)⟩⟩

theorem bytes_size (size : Nat) (ws : List (Nat × UInt64)) : (bytes size ws).size = size := by
  simp only [bytes, ByteArray.size, List.size_toArray, List.length_map, List.length_range]

theorem read_byte (size : Nat) (ws : List (Nat × UInt64)) (i : Nat) :
    byteArrayRead (bytes size ws) i = byte size ws i := by
  unfold byteArrayRead
  simp only [bytes_size]
  split
  · next h =>
    change (List.map _ (List.range size))[i]'(by simpa using h) = _
    rw [List.getElem_map, List.getElem_range]
  · next h =>
    unfold byte
    rw [ite_eq_right h]

/-- One position and its market. Both sides of the market have the units of this position. -/
structure Spec where
  id : UInt64
  status : UInt8 := STATUS_ACTIVE
  side : UInt8 := SIDE_LONG
  units : UInt64 := 1000000
  /-- The market's value index is 10^8; this is the one at which the position was last settled. -/
  entryK : UInt64 := 100000000
  unpaid : UInt64 := 0
  lock : UInt64 := 5
  pool : UInt64 := 0
  bankruptcyBuffer : UInt64 := 0
  /-- The slot of the last price. The call is in slot 100, and a price may be 10 slots old. -/
  last : UInt64 := 100
  /-- In a resolved market: a gain is paid at `num / den`. -/
  num : UInt64 := 0
  den : UInt64 := 0
  bankruptcyBufferKey : UInt64 := 0

def place (s : Spec) : Pubkey := key (100 + s.id)
def flat (s : Spec) : Bool := s.side == SIDE_FLAT

def marketWords (s : Spec) : List (Nat × UInt64) :=
  [(0, MAGIC_MARKET.toUInt64 ||| (s.status.toUInt64 <<< 32)), (8, s.id), (16, 10), (112, 9), (144,
      s.bankruptcyBufferKey),
    (256, 5), (264, 10), (280, 1000000), (288, s.last), (296, PREM_ZERO), (304, 100000000), (312, 100000000),
    (320, s.units), (328, s.units), (336, s.units), (344, s.units), (352, if flat s then 0 else 1), (360, s.pool),
    (376, s.unpaid), (392, s.bankruptcyBuffer), (408, s.num), (416, s.den), (448, PREM_ZERO)]

def marketOf (s : Spec) : Rec.Market where
  status := s.status
  reserved := 0
  maxFrontBps := 0
  marketId := s.id
  dex := key 10
  oracleAuth := Pubkey.zero
  rentTo := Pubkey.zero
  markPrice := 1000000
  lastOracleSlot := s.last
  maxStaleness := 10
  imBps := 0
  mmBps := 0
  liqFeeBps := 0
  tradeFeeBps := 0
  maxMoveBps := 0
  maxOi := 0
  realizedPool := s.pool
  crossMarginBuffer := 0
  totalPosPnl := s.unpaid
  oiLong := s.units
  oiShort := s.units
  rawBasisLong := s.units
  rawBasisShort := s.units
  kLong := 100000000
  kShort := 100000000
  resolvedNum := s.num
  resolvedDen := s.den
  activeLegs := if flat s then 0 else 1
  minMm := 5
  rewardAccrued := 0
  rewardRecipient := Pubkey.zero
  fundingCfg := 0
  premiumEwma := PREM_ZERO
  crossMarginLent := 0
  windDownSlot := 0
  minBankruptcyBufferBps := 0
  crossMarginBufferAuth := key 9
  bankruptcyBuffer := s.bankruptcyBuffer
  bankruptcyBufferAuth := key s.bankruptcyBufferKey
  remLong := 0
  remShort := 0
  premiumSlot := 0
  fundingOwed := PREM_ZERO

def legOf (s : Spec) : Rec.Leg := ⟨1, s.side, 0, 0, s.id, place s, s.units, s.entryK, s.unpaid, 0, 0, s.lock⟩
def legWords (o : Nat) (s : Spec) : List (Nat × UInt64) :=
  [(o, (1 : UInt64) ||| (s.side.toUInt64 <<< 8)), (o + 8, s.id), (o + 16, 100 + s.id), (o + 48, s.units),
    (o + 56, s.entryK), (o + 64, s.unpaid), (o + 88, s.lock)]

/-- One portfolio with `capital` free, and its markets. -/
structure World where
  capital : UInt64
  specs : List Spec

variable (w : World)

def locks : UInt64 := w.specs.foldl (fun a s => a + s.lock) 0
def headerWords : List (Nat × UInt64) :=
  [(0, MAGIC_PORTFOLIO.toUInt64), (8, 10), (104, w.capital), (112, locks w)]
def portfolioWords : List (Nat × UInt64) :=
  headerWords w ++ (w.specs.zipIdx.map fun p => legWords (136 + p.2 * 96) p.1).flatten
def headerOf : Rec.Portfolio :=
  ⟨0, key 10, Pubkey.zero, Pubkey.zero, w.capital, locks w, 0, 0⟩

def dex : ChainAcct := ⟨key 10, key 1, 1, bytes 80 [(0, MAGIC_DEX.toUInt64)], false⟩
def portfolio : ChainAcct := ⟨key 12, key 1, 1, bytes 904 (portfolioWords w), false⟩
/-- The DEX's vault with 1000 tokens. -/
def vault : ChainAcct := ⟨key 13, splTokenProgId, 1, bytes 165 [(64, 1000)], false⟩
def market (s : Spec) : ChainAcct := ⟨place s, key 1, 1, bytes Rec.Market.size.toNat (marketWords s), false⟩
def accounts : List ChainAcct := dex :: portfolio w :: vault :: w.specs.map market
def chain : Chain := WitnessAuto.mkChain 100 (accounts w)

/-! ### What the kernel checks -/

def positionHolds (s : Spec) : Prop :=
  (s.side = SIDE_FLAT ∨ s.side = SIDE_LONG ∨ s.side = SIDE_SHORT) ∧ (s.side = SIDE_FLAT ↔ s.units = 0) ∧
  (s.side ≠ SIDE_FLAT ∨ 0 < s.unpaid) ∧ (s.side ≠ SIDE_FLAT → s.status ≠ STATUS_RESOLVED) ∧
  (s.side = SIDE_FLAT → s.lock = 0)
instance (s : Spec) : Decidable (positionHolds s) := by unfold positionHolds; infer_instance

def marketHolds (s : Spec) : Prop :=
  let m := marketOf s
  Rec.Market.readBytes (bytes Rec.Market.size.toNat (marketWords s)) = m ∧
  byteArrayReadU32 (bytes Rec.Market.size.toNat (marketWords s)) 0 = Rec.Market.marker ∧ Limits m ∧ m.marketId ≠ 0 ∧
      positionHolds s

/-- Everything about one world that is not true of all of them. -/
structure Holds : Prop where
  once : ((accounts w).map (·.key)).Nodup
  each : ∀ s ∈ w.specs, marketHolds s
  up : (w.specs.map (·.id.toNat)).Pairwise (· < ·)
  names : (w.specs.map place).Nodup
  header : Rec.Portfolio.readBytes (bytes 904 (portfolioWords w)) = headerOf w
  marker : byteArrayReadU32 (bytes 904 (portfolioWords w)) 0 = Rec.Portfolio.marker
  legs : ∀ j < 8, positionIn (bytes 904 (portfolioWords w)) j = (w.specs[j]?.map legOf).getD noPosition
  few : w.specs.length ≤ 8
  locked : (locks w).toNat = (w.specs.map (·.lock.toNat)).sum
  money : w.capital.toNat + (locks w).toNat + (w.specs.map fun s => s.pool.toNat + s.bankruptcyBuffer.toNat).sum ≤ 1000

/-! ### Finding an account -/

variable {w}

theorem find_mem {as : List ChainAcct} (once : (as.map (·.key)).Nodup) {a : ChainAcct} (m : a ∈ as) :
    as.find? (fun b => b.key == a.key) = some a := by
  induction as with
  | nil => cases m
  | cons b as ih =>
    rw [List.map_cons, List.nodup_cons] at once
    rcases List.mem_cons.mp m with rfl | m
    · rw [List.find?_cons, beq_self_eq_true]
    · have ne : (b.key == a.key) = false := beq_false_of_ne fun e => once.1 (e ▸ List.mem_map.mpr ⟨a, m, rfl⟩)
      rw [List.find?_cons, ne]
      exact ih once.2 m

theorem acct_of (h : Holds w) {a : ChainAcct} (m : a ∈ accounts w) : (chain w).acctOrEmpty a.key = a := by
  have : (chain w).accts a.key = some a := find_mem h.once m
  simp only [Chain.acctOrEmpty, this]

theorem acct_cases (k : Pubkey) : (∃ a ∈ accounts w, a.key = k ∧ (chain w).acctOrEmpty k = a) ∨
    ((chain w).acctOrEmpty k).owner ≠ key 1 := by
  cases f : (chain w).accts k with
  | some a =>
    have f' : (accounts w).find? (fun b => b.key == k) = some a := f
    exact .inl ⟨a, List.mem_of_find?_eq_some f', by simpa only [beq_iff_eq] using List.find?_some f', by
      simp only [Chain.acctOrEmpty, f]⟩
  | none =>
    refine .inr ?_
    simp only [Chain.acctOrEmpty, f]
    decide

theorem mem_market {s : Spec} (m : s ∈ w.specs) : market s ∈ accounts w :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, m, rfl⟩)))
theorem mem_portfolio : portfolio w ∈ accounts w := List.mem_cons_of_mem _ (List.mem_cons_self ..)
theorem mem_dex : dex ∈ accounts w := List.mem_cons_self ..
theorem mem_vault : vault ∈ accounts w := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

section
variable (h : Holds w)
include h

theorem market_acct {s : Spec} (m : s ∈ w.specs) : (chain w).acctOrEmpty (place s) = market s :=
  acct_of h (mem_market m)
theorem portfolio_acct : (chain w).acctOrEmpty (key 12) = portfolio w := acct_of h mem_portfolio
theorem dex_acct : (chain w).acctOrEmpty (key 10) = dex := acct_of h mem_dex
theorem vault_acct : (chain w).acctOrEmpty (key 13) = vault := acct_of h mem_vault

theorem market_rec {s : Spec} (m : s ∈ w.specs) : marketAt (chain w) (place s) = marketOf s := by
  unfold marketAt
  rw [market_acct h m]
  exact (h.each s m).1

theorem portfolio_rec : portfolioAt (chain w) (key 12) = headerOf w := by
  unfold portfolioAt
  rw [portfolio_acct h]
  exact h.header

theorem is_market {s : Spec} (m : s ∈ w.specs) : MarketOf (chain w) (key 1) (key 10) (place s) := by
  unfold MarketOf
  rw [market_rec h m, market_acct h m]
  exact ⟨rfl, bytes_size .., (h.each s m).2.1, rfl⟩

theorem is_portfolio : PortfolioOf (chain w) (key 1) (key 10) (key 12) := by
  unfold PortfolioOf
  rw [portfolio_rec h, portfolio_acct h]
  exact ⟨rfl, bytes_size .., h.marker, rfl⟩

omit h in
theorem only_market {k : Pubkey} (is : MarketOf (chain w) (key 1) (key 10) k) : ∃ s ∈ w.specs, place s = k := by
  rcases acct_cases (w := w) k with ⟨a, m, rfl, e⟩ | no
  · have size := is.2.1
    have owner := is.1
    rw [e] at size owner
    simp only [accounts, List.mem_cons, List.mem_map] at m
    rcases m with rfl | rfl | rfl | ⟨s, m, rfl⟩
    · exact absurd ((bytes_size ..).symm.trans size) (by decide)
    · exact absurd ((bytes_size ..).symm.trans size) (by decide)
    · exact absurd owner (by decide)
    · exact ⟨s, m, rfl⟩
  · exact absurd is.1 no

omit h in
theorem only_portfolio {k : Pubkey} (is : PortfolioOf (chain w) (key 1) (key 10) k) : k = key 12 := by
  rcases acct_cases (w := w) k with ⟨a, m, rfl, e⟩ | no
  · have size := is.2.1
    have owner := is.1
    rw [e] at size owner
    simp only [accounts, List.mem_cons, List.mem_map] at m
    rcases m with rfl | rfl | rfl | ⟨s, m, rfl⟩
    · exact absurd ((bytes_size ..).symm.trans size) (by decide)
    · rfl
    · exact absurd owner (by decide)
    · exact absurd ((bytes_size ..).symm.trans size) (by decide)
  · exact absurd is.1 no

theorem mine_is : positions (chain w) (key 12) = w.specs.map legOf := by
  unfold positions
  rw [portfolio_acct h]
  have all : (List.range 8).map (positionIn (portfolio w).data) =
      (List.range 8).map fun j => (w.specs[j]?.map legOf).getD noPosition :=
    List.map_congr_left fun j m => h.legs j (List.mem_range.mp m)
  rw [all]
  have few := h.few
  match e : w.specs, few with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | [_, _, _, _], _ => rfl
  | [_, _, _, _, _], _ => rfl
  | [_, _, _, _, _, _], _ => rfl
  | [_, _, _, _, _, _, _], _ => rfl
  | [_, _, _, _, _, _, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, few =>
    simp only [List.length_cons] at few
    omega

/-- The portfolio holds one position in each market. -/
theorem in_market {s : Spec} (m : s ∈ w.specs) (f : Rec.Leg → Nat) :
    heldIn (chain w) [key 12] (place s) f = f (legOf s) := by
  unfold heldIn
  rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, mine_is h, List.filter_map, List.map_map]
  have : ∀ specs : List Spec, (specs.map place).Nodup → s ∈ specs →
      ((specs.filter ((fun l : Rec.Leg => decide (l.market = place s)) ∘ legOf)).map (f ∘ legOf)).sum =
        f (legOf s) := by
    intro specs once m
    induction specs with
    | nil => cases m
    | cons a specs ih =>
      rw [List.map_cons, List.nodup_cons] at once
      by_cases e : place a = place s
      · have isS : s = a := by
          rcases List.mem_cons.mp m with r | m
          · exact r
          · exact absurd (List.mem_map.mpr ⟨s, m, e.symm⟩) once.1
        subst isS
        have none : specs.filter ((fun l : Rec.Leg => decide (l.market = place s)) ∘ legOf) = [] :=
          List.filter_eq_nil_iff.mpr fun b m same => once.1 (List.mem_map.mpr ⟨b, m, of_decide_eq_true same⟩)
        rw [List.filter_cons, none]
        simp [legOf]
      · have m := (List.mem_cons.mp m).resolve_left fun r => e (r ▸ rfl)
        rw [List.filter_cons]
        simp only [Function.comp_apply, legOf, e, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih once.2 m
  exact this _ h.names m

theorem sane : Sane (chain w) (key 1) (key 10) := by
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨s, m, rfl⟩ := only_market hk
    match ps, once, all with
    | [], _, _ => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    | [p], _, all =>
      obtain rfl := only_portfolio (all p List.mem_cons_self)
      dsimp only
      rw [in_market h m, in_market h m, in_market h m, in_market h m, market_rec h m]
      refine ⟨?_, ?_, Nat.le_refl _, ?_⟩
      · unfold units
        split
        · exact Nat.le_refl _
        · exact Nat.zero_le _
      · unfold units
        split
        · exact Nat.le_refl _
        · exact Nat.zero_le _
      · change (if s.side = SIDE_FLAT then 0 else 1) ≤ (if (s.side == SIDE_FLAT) = true then (0 : UInt64) else 1).toNat
        simp only [beq_iff_eq]
        split
        · exact Nat.zero_le _
        · exact Nat.le_refl _
    | p :: q :: ps, once, all =>
      have hp := only_portfolio (all p List.mem_cons_self)
      have hq := only_portfolio (all q (List.mem_cons_of_mem _ List.mem_cons_self))
      exact absurd (hp.trans hq.symm) fun e => (List.nodup_cons.mp once).1 (e ▸ List.mem_cons_self)
  · obtain rfl := only_portfolio hp
    have legs : ∀ j < 8, positionIn ((chain w).acctOrEmpty (key 12)).data j = (w.specs[j]?.map legOf).getD
      noPosition := by
      rw [portfolio_acct h]
      exact h.legs
    have sums (f : Rec.Leg → UInt64) : sumOf f ((chain w).acctOrEmpty (key 12)).data =
        (w.specs.map fun s => (f (legOf s)).toNat).sum := by
      rw [PortfolioThen.active_sum]
      change sum _ (positions (chain w) (key 12)) = _
      rw [mine_is h]
      unfold sum
      rw [List.map_map]
      rfl
    have zeros : ∀ specs : List Spec, (specs.map fun _ => (0 : UInt64).toNat).sum = 0 := by
      intro specs
      induction specs with
      | nil => rfl
      | cons a specs ih => rw [List.map_cons, List.sum_cons, ih]; rfl
    have header : Rec.Portfolio.readBytes ((chain w).acctOrEmpty (key 12)).data = headerOf w := portfolio_rec h
    refine ⟨⟨?_, ?_, ?_, fun j small => ?_⟩, fun j small none => ?_, ?_, fun l m => ?_⟩
    · rw [sums, header]
      exact h.locked
    · rw [sums, header]
      exact (zeros _).symm
    · rw [sums, header]
      exact (zeros _).symm
    · dsimp only
      rw [legs j small]
      cases e : w.specs[j]? with
      | none => exact fun _ => ⟨rfl, rfl, rfl⟩
      | some s =>
        intro flat_
        have side : s.side = SIDE_FLAT := flat_.resolve_left (by change (1 : UInt8) ≠ 0; decide)
        exact ⟨(h.each s (List.mem_of_getElem? e)).2.2.2.2.2.2.2.2 side, rfl, rfl⟩
    · rw [legs j small] at none ⊢
      cases e : w.specs[j]? with
      | none => rfl
      | some s =>
        rw [e] at none
        exact absurd (show (1 : UInt8) = 0 from none) (by decide)
    · rw [mine_is h, List.map_map]
      refine List.Pairwise.imp (fun {a b} lt e => ?_) (List.pairwise_map.mp h.up) |> List.pairwise_map.mpr
      change a.id = b.id at e
      rw [e] at lt
      exact Nat.lt_irrefl _ lt
    · rw [mine_is h] at m
      obtain ⟨s, m', rfl⟩ := List.mem_map.mp m
      obtain ⟨-, -, -, -, sides, empty, some, live, -⟩ := h.each s m'
      change MarketOf _ _ _ (place s) ∧ s.id = (marketAt (chain w) (place s)).marketId ∧ _ ∧ _ ∧ _ ∧
        (s.side ≠ SIDE_FLAT → (marketAt (chain w) (place s)).status ≠ _) ∧ _ ∧ _
      rw [market_rec h m']
      exact ⟨is_market h m', rfl, some, sides, empty, live, Nat.zero_le _, Nat.zero_le _⟩
  · obtain ⟨s, m, rfl⟩ := only_market hk
    rw [market_rec h m]
    exact ⟨(h.each s m).2.2.1, Nat.zero_le _⟩
  · rcases hk with ⟨e, -⟩ | hk | hk
    · rw [e, dex_acct h]
      exact (by decide : (1 : UInt64) ≠ 0)
    · obtain ⟨s, m, rfl⟩ := only_market hk
      rw [market_acct h m]
      exact (by decide : (1 : UInt64) ≠ 0)
    · obtain rfl := only_portfolio hk
      rw [portfolio_acct h]
      exact (by decide : (1 : UInt64) ≠ 0)

theorem is_dex : DexOf (chain w) (key 1) (key 10) := by
  unfold DexOf
  rw [dex_acct h]
  exact ⟨rfl, bytes_size .., by decide +kernel⟩

theorem few_tokens : tokens (chain w) (key 13) = 1000 := by
  unfold tokens
  rw [vault_acct h]
  decide +kernel

omit h in
/-- The sum over different keys, if only the keys in `all` count. -/
theorem sum_only (f : Pubkey → Nat) : ∀ (all ks : List Pubkey), ks.Nodup → (∀ k ∈ ks, k ∉ all → f k = 0) →
    (ks.map f).sum ≤ (all.map f).sum
  | [], ks, _, zero => by
    have : ∀ ks : List Pubkey, (∀ k ∈ ks, f k = 0) → (ks.map f).sum = 0 := by
      intro ks zero
      induction ks with
      | nil => rfl
      | cons a ks ih =>
        rw [List.map_cons, List.sum_cons, zero a (List.mem_cons_self ..),
          ih fun k m => zero k (List.mem_cons_of_mem _ m)]
    rw [this ks fun k m => zero k m List.not_mem_nil]
    exact Nat.zero_le _
  | a :: all, ks, once, zero => by
    have one := Percolator.Core.Proofs.SaneStep.sum_erase f a ks
    have rest := sum_only f all (ks.erase a) (once.erase a) fun k m no => zero k (List.mem_of_mem_erase m) fun m' => by
      rcases List.mem_cons.mp m' with rfl | m'
      · exact once.not_mem_erase m
      · exact no m'
    rw [List.map_cons, List.sum_cons]
    omega

theorem backed : VaultCovers (chain w) (key 1) (key 10) (key 13) := by
  intro ks once
  rw [few_tokens h]
  refine Nat.le_trans (sum_only _ (key 12 :: w.specs.map place) ks once fun k _ no => ?_) ?_
  · unfold owedBy
    dsimp only
    rw [ite_eq_right fun is => ?_, ite_eq_right fun is => ?_]
    · exact no (only_portfolio is ▸ List.mem_cons_self ..)
    · obtain ⟨s, m, rfl⟩ := only_market is
      exact no (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, m, rfl⟩))
  · have pfl : owedBy (chain w) (key 1) (key 10) (key 12) = w.capital.toNat + (locks w).toNat := by
      unfold owedBy
      dsimp only
      rw [ite_eq_right fun is => absurd ((is_portfolio h).2.1.symm.trans is.2.1) (by decide),
        ite_eq_left (is_portfolio h), portfolio_rec h]
      rfl
    have mkts : ((w.specs.map place).map (owedBy (chain w) (key 1) (key 10))).sum =
        (w.specs.map fun s => s.pool.toNat + s.bankruptcyBuffer.toNat).sum := by
      rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun s m => ?_)
      dsimp only [Function.comp_apply]
      unfold owedBy
      dsimp only
      rw [ite_eq_left (is_market h m), market_rec h m]
      rfl
    rw [List.map_cons, List.sum_cons, pfl, mkts]
    exact h.money

end

end Percolator.Core.Proofs.PortfolioExamples
