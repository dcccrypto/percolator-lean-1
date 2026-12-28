import Percolator.Records
import LeanSVM.Verify.PassedWalk
import Percolator.Core.Impl.Portfolio

/-!
# Refresh (`[10]`) and closing broke and spent positions (`[12]`), for a whole portfolio

Accounts: dex, portfolio, then all markets of the portfolio in ascending market number. Anybody may call.
Both calls are a `Walk`: it checks every market, and finds the position that names it.

1. The first pass only reads. It adds up the free money and the debts.
2. More debt than free money: something is broke. Then only `closeBroken` may go on. If free money is left, only
   `refresh` may.
3. The second pass settles each position, pays its debt and fills its lock from what no debt needs. `closeBroken`
   closes it if the free money was not enough, or if the position is spent.
4. The sums in the portfolio are added up again from its positions.

What happens to the numbers is defined in `Impl/Settle.lean` and `Impl/Portfolio.lean`. Here is only what is read and
what is written.
-/
namespace Percolator.Core.Impl.PortfolioWalk

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio

/-! ### What is read -/

/-- A position, as the portfolio records it. -/
structure Place where
  (side : UInt8) (units entryK unpaid lock : UInt64)

def place : View Rec.Leg.size.toNat Place := do
  return ⟨← View.u8 Rec.Leg.sideOff, ← View.u64 Rec.Leg.rawBasisOff, ← View.u64 Rec.Leg.entryKOff,
    ← View.u64 Rec.Leg.posPnlOff, ← View.u64 Rec.Leg.lockedMmOff⟩

/-- A position together with its market. -/
structure Seen where
  p : Position
  status : UInt8
  /-- The slot of the last price, and how old a price may be. -/
  (last maxAge : UInt64)
  /-- The first 8 bytes of the market: `status` is one of them. -/
  word0 : UInt64

/-- In a market, every number of the short side stands 8 bytes behind the same number of the long side. -/
def seen (l : Place) : View Rec.Market.size.toNat Seen := do
  let short := l.side != SIDE_LONG
  let status ← View.u8 Rec.Market.statusOff
  let k ← View.pair short Rec.Market.kLongOff
  return {
    status
    last := ← View.u64 Rec.Market.lastOracleSlotOff
    maxAge := ← View.u64 Rec.Market.maxStalenessOff
    word0 := ← View.u64 0
    p := {
      terms := {
        mark := ← View.u64 Rec.Market.markPriceOff, imBps := ← View.u64 Rec.Market.imBpsOff
        mmBps := ← View.u64 Rec.Market.mmBpsOff, minMargin := ← View.u64 Rec.Market.minMmOff
        lendBps := (← View.u16 Rec.Market.maxFrontBpsOff).toUInt64, active := status == STATUS_ACTIVE }
      side := {
        k := if l.side == SIDE_FLAT then l.entryK else k
        contracts := ← View.pair short Rec.Market.oiLongOff, units := ← View.pair short Rec.Market.rawBasisLongOff }
      pool := {
        cash := ← View.u64 Rec.Market.realizedPoolOff, insurance := ← View.u64 Rec.Market.insuranceOff
        owed := ← View.u64 Rec.Market.totalPosPnlOff, lent := ← View.u64 Rec.Market.insFrontedOff }
      rest := {
        contracts := ← View.pair (!short) Rec.Market.oiLongOff, units := ← View.pair (!short) Rec.Market.rawBasisLongOff
        buffer := ← View.u64 Rec.Market.bufferOff, openPositions := ← View.u64 Rec.Market.activeLegsOff
        mayClose := false, stepBps := ← View.u64 Rec.Market.maxMoveBpsOff
        feeBps := ← View.u64 Rec.Market.liqFeeBpsOff }
      trader := { cash := l.lock, units := l.units, entryK := l.entryK, unpaid := l.unpaid, im := 0, mm := 0 }
      debt := 0 } }

/-! ### What is computed

The walk hands on four words: `a` free money that is left, `b` the sum of the debts, `c` free money that no debt needs,
`d` the clock slot. -/

/-- First pass: what this position frees and what it owes. -/
def add (s : State) (m : Seen) (_ : Place) : Scalar State := do
  let (w, _) ← settleOne ⟨s.a, s.b⟩ m.p
  return { s with a := w.free, b := w.debt }

/-- The numbers that are written, one by one, because the compiler cannot hand on a whole `Position`. -/
structure Written where
  (free spare slot debt : UInt64)
  (cash insurance owed lent : UInt64)
  (word0 buffer openPositions : UInt64)
  (ownContracts ownUnits otherContracts : UInt64)
  side : UInt8
  (entryK unpaid mm im lock : UInt64)
  /-- Nothing is left of the position: its place is free again. -/
  gone : Bool

/-- Everything as it is after settling and paying. -/
def paid (s : State) (m : Seen) (l : Place) (free spare : UInt64) (q : Position) : Written :=
  let p := q.pool
  let t := q.trader
  ⟨free, spare, s.d, s.b, p.cash, p.insurance, p.owed, p.lent, m.word0, q.rest.buffer, q.rest.openPositions,
    q.side.contracts, q.side.units, q.rest.contracts, l.side, t.entryK, t.unpaid, t.mm, t.im, t.cash,
    l.side == SIDE_FLAT && l.units == 0 && t.unpaid == 0 && t.cash == 0⟩

/-- Second pass of the refresh. -/
def pay (s : State) (m : Seen) (l : Place) : Scalar Written := do
  let (free, spare, q) ← settleAndPayOne s.a s.c m.p
  return paid s m l free spare q

/-- Second pass of the closing call: a position with an unpaid debt is closed, and one that is spent. -/
def payOrClose (s : State) (m : Seen) (l : Place) : Scalar Written := do
  let (free, spare, q) ← settleAndPayOne s.a s.c m.p
  let mayClose := m.status == STATUS_WINDDOWN ||
    (m.status == STATUS_ACTIVE && young m.p.terms.mark s.d m.last m.maxAge)
  let q := { q with rest := { q.rest with mayClose } }
  let gone ← mustClose q
  Scalar.ite (gone = true) (do
    let q ← giveUp q
    let c ← close q
    let p := c.pool
    let status := if c.terms.active then STATUS_ACTIVE else STATUS_WINDDOWN
    return ⟨free, spare, s.d, s.b, p.cash, p.insurance, p.owed, p.lent, setByte m.word0 4 status, c.rest.buffer,
      c.rest.openPositions, c.side.contracts, c.side.units, c.rest.contracts, l.side, 0, 0, 0, 0, 0, true⟩)
    (Scalar.pure (paid s m l free spare q))

/-! ### What is written -/

def poolWords (w : Written) (next : Writes) : Writes :=
  .put Rec.Market.realizedPoolOff w.cash <| .put Rec.Market.insuranceOff w.insurance <|
  .put Rec.Market.totalPosPnlOff w.owed <| .put Rec.Market.insFrontedOff w.lent next

def sideWords (w : Written) : Writes :=
  let own : UInt64 := if w.side == SIDE_LONG then 0 else 8
  let other : UInt64 := if w.side == SIDE_LONG then 8 else 0
  .put 0 w.word0 <| .put Rec.Market.bufferOff w.buffer <|
  .put Rec.Market.activeLegsOff w.openPositions <| .put (Rec.Market.oiLongOff + own) w.ownContracts <|
  .put (Rec.Market.rawBasisLongOff + own) w.ownUnits <| .put (Rec.Market.oiLongOff + other) w.otherContracts .nil

def placeWords (w : Written) : Writes :=
  .put Rec.Leg.entryKOff w.entryK <| .put Rec.Leg.posPnlOff w.unpaid <| .put Rec.Leg.cachedMmOff w.mm <|
  .put Rec.Leg.cachedImOff w.im <| .put Rec.Leg.lockedMmOff w.lock .nil

/-! ### The two calls -/

/-- The part that both calls share. `bytes` is the length of the data. -/
@[reducible, inline] def walk (len : UInt64) (check_ : Query (Fin 2) len.toNat Unit) (decide_ : State → Scalar State)
    (compute : State → Seen → Place → Scalar Written) (marketWords : Written → Writes) :
    Walk 2 len Rec.Market.size.toNat Rec.Leg.size.toNat UInt64 Seen Place Written where
  specs := [(0, Rec.Dex.account {}), (1, Rec.Portfolio.accountOf Rec.Portfolio.accountSize { writable := true })]
  passed := Rec.Market.account { writable := true }
  backRefs := [(Rec.Market.dexOff, 0)]
  table := { acc := 1, first := Rec.Portfolio.size, size := Rec.Leg.size, count := MAX_LEGS, used := Rec.Leg.activeOff
             id := Rec.Leg.marketIdOff, key := Rec.Leg.marketOff, accId := Rec.Market.marketIdOff }
  max := MAX_LEGS
  read := do
    check (← same (.field 1 Rec.Portfolio.dexOff) (.account 0)) PErr.dexMismatch
    check_
    word 1 Rec.Portfolio.capitalOff
  start free slot := ⟨free, 0, 0, slot⟩
  look := { row := place, acc := seen, compute := add }
  decide _ := decide_
  step := { row := place, acc := seen, compute, next := fun w => ⟨w.free, w.debt, w.spare, w.slot⟩
            accWords := marketWords, recWords := placeWords, clear := (·.gone) }
  sums := [Rec.Leg.lockedMmOff, Rec.Leg.cachedMmOff, Rec.Leg.cachedImOff]
  finish
    -- If something was broke, all free money went into debts: then `c` is 0.
    | _, s, [locked, mm, im] => .put Rec.Portfolio.capitalOff s.c <| .put Rec.Portfolio.totalLockedMmOff locked <|
        .put Rec.Portfolio.totalMmOff mm <| .put Rec.Portfolio.totalImOff im .nil
    | _, _, _ => .nil
  errRecord := PErr.legNotFound
  errKey := PErr.marketMismatch
  errOrder := PErr.marketMismatch
  errCount := PErr.stalePortfolioLeg

/-- `[10]`: refused if a position is broke. -/
def refresh := walk 1 (do check ((← ixLen) == 1) Err.invalidInstructionData)
  (fun s => do
    Scalar.require (s.b ≤ s.a ∧ s.b ≠ most) PErr.insufficientMargin
    return { s with c := excess s.a s.b })
  pay fun w => poolWords w .nil

/-- `[12]`: refused if free money is left when all debts are paid. -/
def closeBroken := walk 1 (do check ((← ixLen) == 1) Err.invalidInstructionData)
  (fun s => do
    Scalar.require (s.a ≤ s.b) PErr.positionHealthy
    return { s with c := excess s.a s.b })
  payOrClose fun w => poolWords w (sideWords w)

end Percolator.Core.Impl.PortfolioWalk
