import Percolator.Core.Impl.TakeoverProgram
import Percolator.Core.Compiled.Trade

/-!
# Op 15, as compiled

Written by hand for the compiler. Each calculation here copies what it needs into its room on the stack and does what
its plain twin in `Impl/TakeoverProgram.lean` says: `TakeoverProgram.direct` in `Proofs/TakeoverDirect.lean`. Nothing in
here has to be read.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.TakeoverProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.OfferCall Percolator
open Percolator.Core.Impl.TradeFill (Position Book)
open Percolator.Core.Impl.TradeRecords (MarketAsk positionOf upToDate creditOf isActive)
open Percolator.Core.Impl.TradeWithMatcher (w p positionAt marketAt putPosition)

@[inline] instance : InMemory Read :=
  InMemory.iso (fun x => (x.capT, x.lockT, x.mmT, x.imT, x.capL, x.lockL, x.mmL, x.imL, x.len))
    (fun (a, b, c, d, e, f, g, h, i) => ⟨a, b, c, d, e, f, g, h, i⟩) (fun _ => rfl)
@[inline] instance : InMemory St :=
  InMemory.iso (fun x => (x.capT, x.lockT, x.mmT, x.imT, x.capL, x.lockL, x.mmL, x.imL, x.gains, x.other, x.slot,
      x.flags))
    (fun (a, b, c, d, e, f, g, h, i, j, k, l) => ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩) (fun _ => rfl)

@[inline, dsl_unroll] def askCalc (i o : Ptr) : SolanaM Unit := do
  let m : MarketAsk := ⟨← w i 0, ⟨← w i 1, ← w i 2, ← w i 3⟩, ⟨← w i 4, ← w i 5, ← w i 6⟩, ← w i 7, ← w i 8,
    ← w i 9, ← w i 10, ← w i 11, ← w i 12, ← w i 13, ← w i 14, ← w i 15, ← w i 16, ← w i 17⟩
  let x ← positionAt i 20
  let y ← positionAt i 27
  let (gains, other, flags) ←
    (lookCalc (← w i 34) (← w i 35) (← w i 36) (← w i 37) (← w i 38) (← w i 39) (← w i 40) m x y).run
  p o 0 gains; p o 1 other; p o 2 flags

@[noinline] def askF (i o : Ptr) : SolanaM Unit :=
  unroll_entry_flat [askCalc, asks, w, p, positionAt, positionOf, lookCalc, noPayableGain, upToDate,
    TradeRecords.sideOf, creditOf, Settle.credit, Settle.poolFunds, Settle.payable, Settle.plus, isActive,
    TradeFill.pick, Portfolio.young, Settle.excess, Settle.contractsOf, Settle.marginFor, Settle.shareOfValue,
    Settle.shareDown, DslArith.bpsCeil, DslArith.bpsFloor, DslArith.mulDivCeil, DslArith.mulDivFloor,
    DslArith.checkedAdd, DslArith.checkedSub, Settle.least, Settle.greatest, Settle.most] (askCalc i o)

@[inline, dsl_unroll] def askWork (room run leg data pt pm _at : Ptr) : SolanaM Unit := do
  copyWords data room
    [(8, 0), (304, 8), (320, 16), (336, 24), (312, 32), (328, 40), (344, 48), (360, 56), (368, 64), (376, 72),
     (384, 80), (280, 88), (208, 96), (216, 104), (256, 112), (0, 120), (288, 128), (264, 136)]
  copyWords pt room [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)]
  copyWords pm room [(0, 216), (48, 224), (56, 232), (64, 240), (72, 248), (80, 256), (88, 264)]
  copyWords run room [(96, 272), (128, 280), (272, 296), (256, 304), (264, 312), (280, 320)]
  storeU64 room 288 (← loadU64 leg 0)
  askF room (room + 352)
  copyWords (room + 352) run [(0, 256), (8, 264), (16, 280)]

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
  unroll_reached call [mainDirect, mainWith, zeroAt, stackSize, words, LeanSVM.Verify.PassedWalk.sumAll,
      LeanSVM.Verify.PassedWalk.saveKeys, InMemory.load, InMemory.store, InMemory.size]
    (mainDirect call askLoop stepLoop topLoop 960 LeanSVM.getClockSlot input)

end Percolator.Core.Impl.TakeoverProgram
