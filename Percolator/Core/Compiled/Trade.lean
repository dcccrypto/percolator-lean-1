import Percolator.Core.Impl.TradeWithMatcher
import Percolator.Core.Impl.Trade
import LeanSVM.Verify.OfferCallRun

/-!
# Ops 11 and 23, as compiled

Written by hand for the compiler. Each calculation here copies what it needs into its room on the stack and does what
its plain twin in `Impl/Trade.lean` or `Impl/TradeWithMatcher.lean` says: `Trade.direct` in `Proofs/TradeSigned.lean`
and `TradeWithMatcher.compiled` in `Proofs/TradeWithMatcher.lean`. Nothing in here has to be read.
-/
set_option autoImplicit false

open Lean Elab Term in
/-- `unroll_entry_flat` of what is listed and of what OfferCall reaches from `root`. -/
elab "unroll_reached " root:ident " [" ds:ident,* "] " t:term : term => do
  let w ← realizeGlobalConstNoOverload root
  let ids : Array Ident := ds.getElems ++ (LeanSVM.Verify.PassedWalk.reached (← getEnv) w).map mkIdent
  elabTerm (← `(unroll_entry_flat [$ids,*] $t)) none

namespace Percolator.Core.Impl.TradeWithMatcher

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.OfferCall Percolator
open Percolator.Core.Impl.TradeFill (Position Book Tally)

@[inline] instance : InMemory Read :=
  InMemory.iso (fun x => (x.capT, x.capM, x.seq)) (fun (a, b, c) => ⟨a, b, c⟩) (fun _ => rfl)
@[inline] instance : InMemory St :=
  InMemory.iso (fun x => (x.dT, x.fT, x.gT, x.pT, x.counts, x.dM, x.fM, x.gM, x.pM, x.slot, x.credT, x.credM))
    (fun (a, b, c, d, e, f, g, h, i, j, k, l) => ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩) (fun _ => rfl)

/-! ### On plain memory

Words of the input of `calcF`: 0.. the market, 20.. the taker's record, 30.. the maker's, 40.. the market's terms,
60.. the leg and the quote. -/

@[inline] def w (i : Ptr) (n : UInt64) : SolanaM UInt64 := loadU64 i (n * 8)
@[inline] def p (o : Ptr) (n v : UInt64) : SolanaM Unit := storeU64 o (n * 8) v
@[inline] def positionAt (i : Ptr) (n : UInt64) : SolanaM Position := do
  return positionOf (← w i n) (← w i (n+1)) (← w i (n+2)) (← w i (n+3)) (← w i (n+4)) (← w i (n+5)) (← w i (n+6))
@[inline] def marketAt (i : Ptr) : SolanaM Market := do
  return ⟨← w i 0, ← w i 1, ← w i 2, ← w i 3, ← w i 4, ← w i 5, ← w i 10, ← w i 11, ← w i 12, ← w i 13, ← w i 16,
    ← w i 17, ← w i 18, ← w i 40, ← w i 41, ← w i 42, ← w i 43, ← w i 44, ← w i 46, ← w i 47, ← w i 48,
    ← w i 6, ← w i 50, ← w i 7, ← w i 8⟩
@[inline] def putPosition (o : Ptr) (n : UInt64) (x : Position) : SolanaM Unit := do
  p o n (1 + TradeFill.pick x.long 256 (TradeFill.pick x.short 512 0)); p o (n+1) (x.long + x.short); p o (n+2) x.entryK
  p o (n+3) x.unpaid; p o (n+4) x.mm; p o (n+5) x.im; p o (n+6) x.lock

/-- `fillCalc`. Word 44 of the output is what `counts` grows by. -/
@[inline, dsl_unroll] def fillWords (i o : Ptr) : SolanaM Unit := do
  let m ← marketAt i
  let x ← positionAt i 20
  let y ← positionAt i 30
  let v ← (fillCalc (← w i 60) (← w i 61) (← w i 62) (← w i 63) (← w i 64) (← w i 65) (← w i 9) m x y).run
  p o 0 v.book.long.contracts; p o 1 v.book.long.units; p o 2 v.book.short.contracts; p o 3 v.book.short.units
  p o 4 v.book.pool.cash; p o 5 v.book.pool.insurance; p o 6 v.book.pool.owed; p o 7 v.book.pool.lent
  p o 8 v.book.openLegs; p o 9 v.book.fees; p o 10 v.book.premium; p o 11 v.book.premiumSlot; p o 12 v.book.fundingOwed
  putPosition o 20 v.a; putPosition o 30 v.b
  p o 40 v.n.debt; p o 41 v.n.freed; p o 42 v.n.gets; p o 43 v.n.pays
  p o 44 ((if v.n.needsInitial then 1 else 0) + (if v.k.needsInitial then 65536 else 0))
  p o 45 v.k.debt; p o 46 v.k.freed; p o 47 v.k.gets; p o 48 v.k.pays
  p o 50 v.creditA; p o 51 v.creditB

/-! ### The calculation of the first pass, on plain memory -/

@[inline, dsl_unroll] def askCalc (i o : Ptr) : SolanaM Unit := do
  let m : MarketAsk := ⟨← w i 0, ⟨← w i 1, ← w i 2, ← w i 3⟩, ⟨← w i 4, ← w i 5, ← w i 6⟩, ← w i 7, ← w i 8,
    ← w i 9, ← w i 10, ← w i 11, ← w i 12, ← w i 13, ← w i 14, ← w i 15, ← w i 16, ← w i 17⟩
  let x ← positionAt i 20
  let y ← positionAt i 27
  let slot ← w i 40
  let qty ← w i 43
  let (counts, credT, credM) ← (lookCalc (← w i 34) (← w i 35) qty slot (← w i 39) (← w i 41) (← w i 42) m x y).run
  p o 0 counts; p o 1 credT; p o 2 credM
  if qty != 0 then
    let r ← (offerCalc (← w i 36).toUInt8 qty (← w i 37) slot m y).run
    p o 3 r.flags; p o 4 r.marketId; p o 5 r.qty; p o 6 r.mark; p o 7 r.bandBps; p o 8 r.makerContracts

@[noinline] def askF (i o : Ptr) : SolanaM Unit :=
  unroll_entry_flat [askCalc, asks, w, p, positionAt, positionOf, lookCalc, offerCalc, upToDate, sideOf, creditOf,
    MatcherRequest.flagsWord, TradeFill.worth,
    Settle.credit, Settle.poolFunds, staleOf, isActive,
    TradeFill.pick, Portfolio.young, Settle.excess, Settle.contractsOf, Settle.marginFor, Settle.shareOfValue,
    Settle.shareDown,
    DslArith.bpsCeil, DslArith.bpsFloor, DslArith.mulDivCeil, DslArith.mulDivFloor, DslArith.checkedAdd,
    DslArith.checkedSub, Settle.least, Settle.greatest, Settle.most] (askCalc i o)

@[inline, dsl_unroll] def askWork (room run leg data pt pm at_ : Ptr) : SolanaM Unit := do
  copyWords data room
    [(8, 0), (304, 8), (320, 16), (336, 24), (312, 32), (328, 40), (344, 48), (360, 56), (368, 64), (376, 72),
     (384, 80), (280, 88), (208, 96), (216, 104), (256, 112), (0, 120), (288, 128), (264, 136)]
  copyWords pt room [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)]
  copyWords pm room [(0, 216), (48, 224), (56, 232), (64, 240), (72, 248), (80, 256), (88, 264)]
  copyWords run room [(96, 272), (104, 280), (224, 312), (264, 320), (272, 328), (280, 336)]
  storeU64 room 288 (← loadU8 leg 1).toUInt64
  storeU64 room 296 (← loadU64 leg 10)
  let qty ← loadU64 leg 2
  storeU64 room 344 qty
  askF room (room + 352)
  copyWords (room + 352) run [(0, 224), (8, 272), (16, 280)]
  if qty != 0 then copyWords (room + 352) at_ [(24, 0), (32, 8), (40, 16), (48, 24), (56, 32), (64, 40)]

@[noinline] def askOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached call [askBody, askWork, copyWords, zeroAt, stackSize, findAt, legAt]
    (askBody call askWork acc firstT firstM run i)

@[noinline] def calcF (i o : Ptr) : SolanaM Unit := unroll_entry_flat [fillWords, fillCalc, accept, w, p, marketAt,
    positionAt, positionOf, putPosition, isActive, TradeFill.pick, DslArith.checkedAdd, DslArith.checkedSub,
    DslArith.mulDivCeil,
    DslArith.mulDivFloor, DslArith.bpsCeil, DslArith.bpsFloor, Settle.credit, Settle.poolFunds, Settle.plus,
    TradeFill.fillTaker, TradeFill.fill, TradeFill.place, TradeFill.worth, TradeFill.pickPosition,
    TradeFill.pickTally, Settle.setMargins, Settle.marginFor, Settle.greatest, Settle.shareOfValue, Settle.contractsOf,
    Settle.payGains, Settle.payable,
    Settle.collect, Settle.settle, Settle.shareUp, Settle.shareDown, Settle.least, Settle.excess,
    Settle.most, TradeMoney.pay, TradeMoney.split, TradeMoney.Split.charged, TradeMoney.Split.takenOff,
    TradeStep.movePremium, Funding.premiumAt, Funding.thinned, Funding.owedAt, Funding.area, Funding.left,
    Funding.signed, Funding.sizeOf, Funding.top, Funding.speed, TradeSides.move, TradeBook.bookBoth, TradeBook.payBoth, TradeBook.book] (fillWords i o)

@[inline, dsl_unroll] def stepWork (room run leg ans d rt rm : Ptr) : SolanaM Unit := do
  copyWords d room
    [(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 80), (368, 88), (376, 96), (384, 104),
    (352, 128), (400, 136), (296, 144), (280, 320), (208, 328), (216, 336), (256, 344), (0, 352), (232, 368),
    (248, 376), (240, 384), (288, 400), (264, 408), (272, 48), (440, 56), (448, 64)]
  copyWords run room [(264, 72)]
  copyWords rt room [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)]
  copyWords rm room [(0, 240), (48, 248), (56, 256), (64, 264), (72, 272), (80, 280), (88, 288)]
  storeU64 room 480 (← loadU8 leg 1).toUInt64
  storeU64 room 488 (← loadU8 leg 0).toUInt64
  storeU64 room 496 (← loadU64 leg 2)
  storeU64 room 504 (← loadU64 leg 10)
  copyWords ans room [(0, 512), (8, 520)]
  let out := room + 528
  calcF room out
  copyWords out d
    [(0, 320), (8, 336), (16, 328), (24, 344), (32, 360), (40, 368), (48, 376), (56, 384), (64, 352), (72, 400),
    (80, 296), (88, 440), (96, 448)]
  copyWords out rt [(160, 0), (168, 48), (176, 56), (184, 64), (192, 72), (200, 80), (208, 88)]
  copyWords out rm [(240, 0), (248, 48), (256, 56), (264, 64), (272, 72), (280, 80), (288, 88)]
  addWords run out [(192, 320), (200, 328), (208, 336), (216, 344), (224, 352), (232, 360), (240, 368), (248, 376),
    (256, 384), (272, 400), (280, 408)]

@[noinline] def stepOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached call [stepBody, stepWork, copyWords, addWords, zeroAt, stackSize, placeAt, findAt, legAt]
    (stepBody call stepWork acc firstT firstM run i)

def askLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    askOne acc firstT firstM run i
    askLoop (← AccountView.nextPassed acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

def stepLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    stepOne acc firstT firstM run i
    stepLoop (← AccountView.nextPassed acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

@[noinline] def topOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached call [topBody, topOneRun, legAt, findAt, InMemory.load, InMemory.store, InMemory.size]
    (topBody topUp call acc firstT firstM run i)

def topLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    topOne acc firstT firstM run i
    topLoop (← AccountView.nextPassed acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

@[noinline] def callQuoter (prog answers maker sysvar : AccountView) (data len : UInt64) : SolanaM Unit :=
  svm_invoke_signed prog { ptr := data, len := len }
    metas [(answers, 1, 0), (maker, 0, 0), (sysvar, 0, 0)]
    infos [answers, maker, sysvar]
    seeds 0 0

def entry (input : Ptr) : SolanaM Unit :=
  unroll_reached call [main, zeroAt, stackSize, words, LeanSVM.Verify.DslPubkeyQuery.readKey, loadPubkeyAt, check,
      requireNotTokenProgram, requireInstructionsSysvar, keyDiff, MatcherRequest.headWord,
      settled, TradeFill.Purse.check, TradeFill.Purse.settled, TradeFill.topUp, Settle.least, Settle.excess,
      LeanSVM.Verify.PassedWalk.sumAll, LeanSVM.Verify.PassedWalk.saveKeys, InMemory.load, InMemory.store,
    InMemory.size]
    (main call askLoop stepLoop topLoop
      (fun slot data len => callQuoter (slot 4) (slot 5) (slot 3) (slot 6) data len) 944 LeanSVM.getClockSlot input)

end Percolator.Core.Impl.TradeWithMatcher

/-! ## Op 11, as compiled

The calculations of `Trade` on plain memory, as above. -/

namespace Percolator.Core.Impl.Trade

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.OfferCall Percolator
open Percolator.Core.Impl.TradeFill (Position Book)
open Percolator.Core.Impl.TradeRecords
open Percolator.Core.Impl.TradeWithMatcher (w p positionAt marketAt putPosition)

@[inline, dsl_unroll] def askCalc (i o : Ptr) : SolanaM Unit := do
  let m : MarketAsk := ⟨← w i 0, ⟨← w i 1, ← w i 2, ← w i 3⟩, ⟨← w i 4, ← w i 5, ← w i 6⟩, ← w i 7, ← w i 8,
    ← w i 9, ← w i 10, ← w i 11, ← w i 12, ← w i 13, ← w i 14, ← w i 15, ← w i 16, ← w i 17⟩
  let x ← positionAt i 20
  let y ← positionAt i 27
  let (counts, credT, credM) ←
    (lookCalc (← w i 34) (← w i 35) (← w i 43) (← w i 40) (← w i 39) (← w i 41) (← w i 42) m x y).run
  p o 0 counts; p o 1 credT; p o 2 credM

@[noinline] def askF (i o : Ptr) : SolanaM Unit :=
  unroll_entry_flat [askCalc, asks, w, p, positionAt, positionOf, lookCalc, upToDate, sideOf, creditOf,
    Settle.credit, Settle.poolFunds, staleOf, isActive,
    TradeFill.pick, Portfolio.young, Settle.excess, Settle.contractsOf, Settle.marginFor, Settle.shareOfValue,
      Settle.shareDown,
    DslArith.bpsCeil, DslArith.bpsFloor, DslArith.mulDivCeil, DslArith.mulDivFloor, DslArith.checkedAdd,
    DslArith.checkedSub, Settle.least, Settle.greatest, Settle.most] (askCalc i o)

@[inline, dsl_unroll] def askWork (room run leg data pt pm _at : Ptr) : SolanaM Unit := do
  copyWords data room
    [(8, 0), (304, 8), (320, 16), (336, 24), (312, 32), (328, 40), (344, 48), (360, 56), (368, 64), (376, 72),
     (384, 80), (280, 88), (208, 96), (216, 104), (256, 112), (0, 120), (288, 128), (264, 136)]
  copyWords pt room [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)]
  copyWords pm room [(0, 216), (48, 224), (56, 232), (64, 240), (72, 248), (80, 256), (88, 264)]
  copyWords run room [(96, 272), (104, 280), (224, 312), (264, 320), (272, 328), (280, 336)]
  storeU64 room 344 (← loadU64 leg 2)
  askF room (room + 352)
  copyWords (room + 352) run [(0, 224), (8, 272), (16, 280)]

@[noinline] def askOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached call [askBody, askWork, copyWords, zeroAt, stackSize, findAt, legAt]
    (askBody call askWork acc firstT firstM run i)

@[noinline] def stepOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached call [stepBody, inPlace, zeroAt, stackSize, placeAt, findAt, legAt, InMemory.load, InMemory.store,
    InMemory.size] (stepBody call (inPlace call) acc firstT firstM run i)

def askLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    askOne acc firstT firstM run i
    askLoop (← AccountView.nextPassed acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

def stepLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    stepOne acc firstT firstM run i
    stepLoop (← AccountView.nextPassed acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

@[noinline] def topOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached call [topBody, topOneRun, legAt, findAt, InMemory.load, InMemory.store, InMemory.size]
    (topBody topUp call acc firstT firstM run i)

def topLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    topOne acc firstT firstM run i
    topLoop (← AccountView.nextPassed acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

def entry (input : Ptr) : SolanaM Unit :=
  unroll_reached call [mainDirect, mainWith, zeroAt, stackSize, words, TradeRecords.check, settled,
      TradeFill.Purse.check, TradeFill.Purse.settled, TradeFill.topUp, Settle.least, Settle.excess,
      LeanSVM.Verify.PassedWalk.sumAll, LeanSVM.Verify.PassedWalk.saveKeys, InMemory.load, InMemory.store,
      InMemory.size]
    (mainDirect call askLoop stepLoop topLoop 944 LeanSVM.getClockSlot input)

end Percolator.Core.Impl.Trade
