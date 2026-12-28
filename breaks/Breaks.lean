import Percolator.Core.Impl.Takeover
import Percolator.Core.Impl.NewPrice
import Percolator.Core.Impl.ClearPosition
-- Runs the program's own functions on numbers and checks the sentences of Audit/Strangers and Audit/FundingCeiling.
-- The bounds are written out here again, from the sentences, not from the program.
open Percolator Percolator.Core.Impl LeanSVM.Verify.Query

def got {α} (what : String) (s : Scalar α) : IO α := match s.eval with
  | .ok a => pure a
  | .error e => throw (.userError s!"{what}: program error {e}")

def verdict (name : String) (ok : Bool) (more : String) : IO Unit :=
  IO.println s!"{if ok then "holds " else "BROKEN"} {name}: {more}"

-- ### Strangers
def raw (units k entry : UInt64) : Int :=
  Int.fdiv ((units.toNat : Int) * ((k.toNat : Int) - entry.toNat)) (POS_SCALE.toNat * K_SCALE.toNat)

def K0 : UInt64 := 4611686018427387904
def terms : TradeStep.Terms where
  mark := 1080000
  imBps := 6000
  mmBps := 5000
  minMargin := 1
  lendBps := 5000
  active := true
  feeBps := 10
  maxContracts := 1000000000000
  premTop := 0
  premSpeed := 0
  lastSlot := 1010
  premium := false

/-- Takeovers of a short of 1000 coins in pieces of `asks`, until nobody may any more. -/
def pieces (asks : UInt64) : IO Unit := do
  let book : TradeFill.Book := ⟨⟨K0, 1000000000, 1000000000⟩, ⟨K0, 1000000000, 1000000000⟩, ⟨0, 1600000000, 0, 0⟩,
    2, 0, K0, 1001, K0⟩
  let x0 : TradeFill.Position := ⟨0, 1000000000, K0, 0, 540000000, 648000000, 529000000⟩
  let y0 : TradeFill.Position := ⟨0, 0, 0, 0, 0, 0, 0⟩
  let purse (f l a i : UInt64) : TradeFill.Purse := ⟨f, l, a, i, ⟨0, 0, 0, 0, false⟩⟩
  let mut m := book; let mut x := x0; let mut y := y0
  let mut p := purse 0 529000000 540000000 648000000; let mut q := purse 2000000000 0 0 0
  let mut n := 0
  for _ in [0:50] do
    match (Takeover.takeOver terms 50 asks 0 true 0 m x y p q).eval with
    | .ok (m', (x', p'), (y', q')) =>
      m := m'; x := x'; y := y'; n := n + 1
      p := { p' with sum := ⟨0, 0, 0, 0, false⟩ }; q := { q' with sum := ⟨0, 0, 0, 0, false⟩ }
    | .error _ => break
  let fell : Int := 529000000 - ((p.free.toNat + p.locked.toNat : Nat) : Int)
  let bound : Int := ((1000000000 - x.short.toNat : Nat) * 1080000 * 50 : Nat)
  verdict s!"1 takeover, {n} pieces" (n > 0 && fell * 10 ^ 10 ≤ bound) s!"fell {fell} * 10^10, bound {bound}"

/-- A refresh of a trader by a stranger. -/
def refreshes (name : String) (k entry units cash unpaid : UInt64) (p : Settle.Pool) : IO Unit := do
  let (_, x, _) ← got "refresh" (Settle.refresh terms.toTerms ⟨k, units, units⟩ p ⟨cash, units, entry, unpaid, 0, 0⟩)
  let before := (cash.toNat : Int) + unpaid.toNat + raw units k entry
  let after := (x.cash.toNat : Int) + x.unpaid.toNat + raw units k x.entryK
  verdict s!"2 refresh, {name}" (before ≤ after) s!"{before} -> {after}"

def clears : IO Unit := do
  let s : ClearPosition.Seen := 
    { base := 136, word0 := 0, side := SIDE_LONG, entryK := K0, units := 1, locked := 700, mm := 700, im := 700, gain := 0, windsDown := true, kLong := K0, kShort := K0, oiLong := 5, oiShort := 5, rawLong := 5, rawShort := 5, activeLegs := 2, capital := 1000, totalLocked := 900, totalMm := 900, totalIm := 900 }
  let c ← got "clear" (ClearPosition.closeOne s)
  verdict "2 clear" (1900 ≤ c.capital.toNat + c.totalLocked.toNat) s!"1900 -> {c.capital.toNat + c.totalLocked.toNat}"

-- ### Funding
def full : Nat := PREM_FULL.toNat * SLOTS_PER_8H.toNat
def topOf (cfg maxMove : Nat) : Nat := min maxMove (cfg / 2 ^ 32 % 2 ^ 16) * (PREM_FULL.toNat / 10000)

/-- Price updates at the slots and prices of `ups`, without a trade between. The first mark is `mark`. -/
def updates (name : String) (mark cfg maxMove premium : UInt64) (ups : List (UInt64 × UInt64)) : IO Unit := do
  let s0 : NewPrice.Seen := 
    { price := 0, last := 1000, old := mark, maxMove, cfg, oiLong := 7000001, oiShort := 7000001, rawLong := 7000001, rawShort := 7000001, kLong := K0, kShort := K0, remLong := 0, remShort := 0, premium, premiumSlot := 1000, owed := K0 }
  let mut s := s0; let mut most := mark.toNat
  for (slot, price) in ups do
    let m ← got "price" (NewPrice.move { s with price } slot)
    most := max most s.old.toNat
    s := { s with last := slot, old := price, kLong := m.kLong, kShort := m.kShort, remLong := m.remLong,
                  remShort := m.remShort, owed := m.owed }
  let diff : Int := (s.old.toNat : Int) - mark.toNat
  let long : Int := (s.kLong.toNat : Int) - K0.toNat - diff * K_SCALE.toNat
  let short : Int := (s.kShort.toNat : Int) - K0.toNat + diff * K_SCALE.toNat
  let bound := most * (topOf cfg.toNat maxMove.toNat * (s.last.toNat - 1000)) * K_SCALE.toNat
  verdict s!"1 cap, {name}" (long.natAbs * full ≤ bound && long ≠ 0)
    s!"longs got {long}, bound {bound / full} and {bound % full} parts"
  verdict s!"2 mirror, {name}" (long + short = 0) s!"{long} + {short}"

def silence (cfg maxMove premium : UInt64) (slots : UInt64) : IO Unit := do
  let top := Funding.top cfg maxMove
  let owed := Funding.owedAt (Funding.speed cfg top) premium 1000 K0 1000 (1000 + slots)
  let size := ((owed.toNat : Int) - K0.toNat).natAbs
  let bound := topOf cfg.toNat maxMove.toNat * min slots.toNat (SLOTS_PER_8H.toNat * 10)
  verdict s!"3 silence of {slots} slots" (size ≤ bound) s!"owed {size}, bound {bound}"

def main : IO Unit := do
  IO.println "-- Strangers"
  pieces 0xFFFFFFFFFFFFFFFF
  pieces 2000007
  let rich : Settle.Pool := ⟨100000000, 1600000000, 80000000, 0⟩
  refreshes "a loss" (K0 - 80000 * K_SCALE) K0 1000000007 529000000 0 rich
  refreshes "a loss against an unpaid gain" (K0 - 80000 * K_SCALE - 7) K0 1000000007 529000000 5000 rich
  refreshes "a gain, paid" (K0 + 80000 * K_SCALE + 3) K0 1000000007 529000000 0 rich
  refreshes "a gain, pool too small" (K0 + 80000 * K_SCALE) K0 1000000007 529000000 0 ⟨30000000, 0, 50000000, 0⟩
  refreshes "a gain, paid in part" (K0 + 80000 * K_SCALE) K0 1000000007 529000000 0 ⟨60000000, 0, 50000000, 0⟩
  clears
  IO.println "-- Funding ceiling"
  -- cap 30 basis points per 8 hours, no fade, and the premium at its cap
  let cfg : UInt64 := (30 : UInt64) <<< 32
  let prem : UInt64 := K0 + 30 * 100000000
  let ups : List (UInt64 × UInt64) := (List.range 40).map fun i =>
    (1000 + 3 * (UInt64.ofNat i + 1), 1000000 + UInt64.ofNat (i * 7919 % 13))
  updates "40 quick updates" 1000000 cfg 800 prem ups
  let market : TradeStep.Terms := { terms with mark := 1000000, premium := true, premTop := Funding.top cfg 800 }
  let traded := (List.range 50).foldl (fun old _ => TradeStep.movePremium market 1000000 1000000 1050000 old) K0
  updates "50 trades at 5% above the mark, then 40 updates" 1000000 cfg 800 traded ups
  updates "40 updates at a mark of a million dollars" 999999999989 cfg 800 prem
    ((List.range 40).map fun i => (1000 + 3 * (UInt64.ofNat i + 1), 999999999989))
  updates "one late update" 1000003 cfg 800 prem [(73001, 1000100)]
  silence cfg 800 prem 2000000
