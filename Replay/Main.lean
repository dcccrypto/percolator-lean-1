import Replay.World

/-! Two replays on the real `Percolator.Core.dispatch`, from `InitDex` on, legal instructions only.
    F1: a self-made, unpaid sibling gain and Op 12 (`#265`, `#366`), and what a liquidator can do about it.
    F2: sibling-gain credit (`#342`, `#381`) recycled through an own market, next to the same end state
        reached with real money and no credit. -/

namespace Replay
open LeanSVM LeanSVM.Verify Percolator Replay.Base

def usd (x : Int) : String :=
  let a := x.natAbs
  let c := (a % 1_000_000) / 10_000
  s!"{if x < 0 then "-" else ""}{a / 1_000_000}.{if c < 10 then "0" else ""}{c}"

def ok (label : String) (r : UInt64 × World) : Except String World := do
  if r.1 != 0 then throw s!"{label}: rc={r.1}"
  if let some e := checkInvariants r.2 then throw s!"{label}: {e}"
  return r.2

def walkX (w0 : World) (m steps : Nat) (up : Bool) : Except String World := do
  let mut w := w0
  for i in List.range steps do
    w := advanceClock w 2 2
    let p := (getMkt w m).markPrice
    let d := p * 90 / 10_000
    w ← ok s!"X oracle {i}" (txUpdateAtkOracle w m (if up then p + d else p - d))
  return w

def stepY (w0 : World) (m : Nat) (bps : UInt64) (up : Bool) (slots : UInt64 := 2) : Except String World := do
  let w := advanceClock w0 slots slots
  let p := (getMkt w m).markPrice
  let d := p * bps / 10_000
  let w := setFeed w m (if up then p + d else p - d) 0 false
  ok "Y oracle" (txCrankHonestOracle w m)

def real (w : World) (a : Nat) : Nat :=
  let h := getPflHdr w a; h.capital.toNat + h.totalLockedMm.toNat

def cfgX : MktCfg :=
  { initPrice := 100_000_000, imBps := 1000, mmBps := 500, liqFeeBps := 0, tradeFeeBps := 0, maxMoveBps := 95,
    maxStaleness := 300, minMm := 1, maxFrontBps := 0, initBuffer := 0, initIns := 0 }

/-! ### F1 -/

inductive Shield | none | plain | buffered (b : UInt64) | staleLeg
deriving BEq

/-- Transactions anyone can send to settle the loser behind the unpaid gain on X0 (market 2). -/
def clearShield (w0 : World) (s : Shield) : List UInt64 × World := Id.run do
  let mut w := w0
  let mut rcs : List UInt64 := []
  if s == .staleLeg then
    let (r1, w1) := txRefresh w 3 1; w := w1
    rcs := [r1]
  let (r, w') := txLiquidate w 2 1 liqActorIdx 0 0
  return (rcs ++ [r], w')

def f1Setup (im mm fee mv : UInt64) (s : Shield) : Except String World := do
  let xb : UInt64 := match s with | .buffered b => b | _ => 0
  let mut w ← initWorld {
    mkt0 := { imBps := im, mmBps := mm, liqFeeBps := fee, tradeFeeBps := 2, maxMoveBps := mv, maxFrontBps := 0 },
    mkt2 := { cfgX with initBuffer := xb },
    mkt3 := { cfgX with maxStaleness := 20 } }
  w ← ok "dep liq" (txDeposit w liqActorIdx 200_000_000_000)
  w ← ok "dep A0" (txDeposit w 0 (100_000_000_000 * im / 10_000 + 25_000_000 + (if s == .none then 0 else 600_000_000)))
  w ← ok "dep A2" (txDeposit w 2 200_000_000_000)
  if s != .none then
    w ← ok "dep A1" (txDeposit w 1 200_000_000)
    w ← ok "dep A3" (txDeposit w 3 200_000_000)
    w ← ok "dep A4" (txDeposit w 4 5_000_000_000)
    if s == .staleLeg then w ← ok "open X1" (txTrade w 3 1 3 0 1_000_000 0)
    w ← ok "open X0" (txTrade w 2 0 1 0 10_000_000 0)
    w ← walkX w 2 160 true
    w ← ok "refresh A0/X0" (txRefresh w 2 0)
    w ← ok "hand-off X0" (txTrade w 2 0 4 2 10_000_000 0)
  w ← stepY w 0 0 true 1
  w ← ok "open Y0" (txTrade w 0 0 2 0 1_000_000_000 0)
  let h := getPflHdr w 0
  let exc := real w 0 - (h.totalIm.toNat + 5_000_000)
  if exc > 0 then w ← ok "withdraw excess" (txWithdraw w 0 (UInt64.ofNat exc))
  return w

structure F1Row where
  belowMm : Nat := 0
  direct : Nat := 0
  cleared : Nat := 0
  bankrupt : Nat := 0
  fullDirect : Nat := 0
  fullCleared : Nat := 0
  note : String := ""

def f1Run (im mm fee mv : UInt64) (s : Shield) : Except String F1Row := do
  let mut w ← f1Setup im mm fee mv s
  let mut r : F1Row := {}
  let bal (w : World) := (getTokBal w kLiqTok).toNat
  for i in List.range 120 do
    w ← stepY w 0 mv false
    let full := 1_000 * (getMkt w 0).markPrice.toNat * fee.toNat / 10_000
    let (rcR, wR) := txRefresh w 0 0
    if rcR == 0 then
      if let some l := (getPflLegs wR 0).find? (fun l => l.active != 0 && l.marketId == 1) then
        if r.belowMm == 0 && (getPflHdr wR 0).capital.toNat + l.lockedMm.toNat + l.posPnl.toNat < l.cachedMm.toNat then
          r := { r with belowMm := i + 1 }
    let (d, wd) := txLiquidate w 0 0 liqActorIdx 1 0
    if d == 0 then
      if r.direct == 0 then r := { r with direct := i + 1 }
      if bal wd - bal w + 10 >= full then r := { r with fullDirect := r.fullDirect + 1 }
    let (rcs, wc) := if s == .none then ([], w) else clearShield w s
    let wc := if s == .none then wc else (txRefresh wc 2 0).2
    let (c, wc') := txLiquidate wc 0 0 liqActorIdx 1 0
    if c == 0 then
      if r.cleared == 0 then
        let x := getMkt wc 2
        r := { r with cleared := i + 1, note := s!"clear rcs={rcs}, X0 status={x.status}, A0 real after={usd (real wc 0)}" }
      if bal wc' - bal w + 10 >= full then r := { r with fullCleared := r.fullCleared + 1 }
    if i + 1 == r.belowMm && c != 0 then
      let x := getMkt wc 2
      r := { r with note := s!"at first move below MM: direct rc={d}; clear rcs={rcs}, then rc={c}; X0 status={x.status}, R={usd x.realizedPool.toNat}, P+={usd x.totalPosPnl.toNat}, A0 real {usd (real w 0)} -> {usd (real wc 0)}" }
    if (txLiquidate w 0 0 liqActorIdx 0 0).1 == 0 then
      return { r with bankrupt := i + 1 }
  return r

def f1Show (name : String) (im mm fee mv : UInt64) (s : Shield) : IO Unit :=
  match f1Run im mm fee mv s with
  | .error e => IO.println s!"  {name}: ERROR {e}"
  | .ok r => IO.println s!"  {name}: below MM @{r.belowMm}, Op 12 direct @{r.direct} ({r.fullDirect} full-fee), after settling the loser @{r.cleared} ({r.fullCleared} full-fee), bankrupt @{r.bankrupt}. {r.note}"

/-- Buffer loss on Y0 if the liquidator acts `delay` moves after Op 12 mode 1 first succeeds. -/
def f1Late (s : Shield) (clear : Bool) (delay : Nat) : Except String String := do
  let mut w ← f1Setup 500 250 50 5 s
  let b0 := (getMkt w 0).buffer.toNat
  let mut first := 0
  for i in List.range 200 do
    w ← stepY w 0 5 false
    if i % 50 == 49 && s != .none then
      w ← ok "X0 keep-alive" (txUpdateAtkOracle w 2 (getMkt w 2).markPrice)
    let wt := if clear then (clearShield w s).2 else w
    let (rc, _) := txLiquidate wt 0 0 liqActorIdx 1 0
    if first == 0 && rc == 0 then first := i + 1
    if first > 0 && i + 1 == first + delay then
      let (r1, w1) := txLiquidate wt 0 0 liqActorIdx 1 0
      if r1 == 0 then return s!"mode 1 ok @{i+1}, buffer {usd ((getMkt w1 0).buffer.toNat - (b0 : Int))}"
      let (r0, w0) := txLiquidate wt 0 0 liqActorIdx 0 0
      return s!"mode 1 rc={r1}, mode 0 rc={r0} @{i+1}, buffer {usd ((getMkt w0 0).buffer.toNat - (b0 : Int))}, Y0 status {(getMkt w0 0).status}"
  return "not reached"

/-- A0 long Y0, and a real gain on honest Y1 whose loser (H0) is solvent but not refreshed. -/
def f1Honest : Except String String := do
  let mut w ← initWorld { mkt0 := { maxFrontBps := 0 }, mkt1 := { maxFrontBps := 0 } }
  for (a, d) in [(0, (8_000_000_000 : UInt64)), (2, 100_000_000_000), (12, 100_000_000_000), (liqActorIdx, 100_000_000_000)] do
    w ← ok s!"dep {a}" (txDeposit w a d)
  w ← ok "open Y1" (txTrade w 1 0 12 0 500_000_000 0)
  w ← ok "open Y0" (txTrade w 0 0 2 0 1_000_000_000 0)
  for _ in List.range 110 do
    w ← stepY w 1 5 true 1
    w ← stepY w 0 5 false 1
  w ← ok "ref Y1" (txRefresh w 1 0)
  let before := real w 0
  let (d, _) := txLiquidate w 0 0 liqActorIdx 1 0
  w ← ok "refresh the loser on Y1" (txRefresh w 1 12)
  w ← ok "ref Y1" (txRefresh w 1 0)
  let (c, _) := txLiquidate w 0 0 liqActorIdx 1 0
  return s!"direct rc={d}; after refreshing the solvent loser rc={c}; A0 real money (Y0 loss not yet settled) {usd before} -> {usd (real w 0)}"

/-! ### F2 -/

structure F2 where
  peakR : Nat := 0
  credit : Nat := 0
  optX : Nat := 0
  optY : Nat := 0
  usedY : Nat := 0
  worstOver : Int := 0

def f2Base (w0 : World) : Except String World := do
  let mut w := w0
  w ← ok "dep A0" (txDeposit w 0 12_000_000_000)
  w ← ok "dep A1" (txDeposit w 1 12_000_000_000)
  ok "dep A11" (txDeposit w 11 200_000_000_000)

def f2End (w0 : World) (k : Nat) : Except String String := do
  let mut w := w0
  for a in [0, 1] do
    w ← ok s!"withdraw all {a}" (txWithdraw w a (getPflHdr w a).capital)
  let rs := (List.range k).map fun i => real w (2 + i)
  let im := ((List.range k).map fun i => (getPflHdr w (2 + i)).totalIm.toNat).sum
  let mm := ((List.range k).map fun i => (getPflHdr w (2 + i)).totalMm.toNat).sum
  return s!"R left {usd (getMkt w 2).realizedPool.toNat}; real money {usd rs.sum}, MM {usd mm}, IM {usd im}, below IM by {usd (im - rs.sum : Int)}"

/-- Credit route: gain on X0, open Y0 on credit, walk X0 back, close it, next portfolio. -/
def f2Credit (k : Nat) : Except String String := do
  let mut w ← f2Base (← initWorld { mkt2 := cfgX })
  let mut s : F2 := {}
  for i in List.range k do
    let a := 2 + i
    w ← ok "dep" (txDeposit w a 5_050_000_000)
    w ← ok "X0 a" (txTrade w 2 a 0 0 50_000_000 0)
    w ← ok "X0 b" (txTrade w 2 a 1 0 50_000_000 0)
    w ← walkX w 2 85 true
    w ← ok "ref A0" (txRefresh w 2 0)
    w ← stepY w 0 0 true 1
    w ← ok "ref a" (txRefresh w 2 a)
    let r := (getMkt w 2).realizedPool.toNat
    w ← ok "open Y0" (txTrade w 0 a 11 0 1_550_000_000 0)
    let used := (getPflHdr w a).totalIm.toNat - real w a
    s := { s with peakR := max s.peakR r, credit := s.credit + used,
                  optX := if used ≤ r then s.optX + 1 else s.optX }
    if s.usedY + used ≤ r then s := { s with optY := s.optY + 1, usedY := s.usedY + used }
    w ← walkX w 2 85 false
    for x in [a, 0, 1] do w ← ok "ref dn" (txRefresh w 2 x)
    w ← ok "close a" (txTrade w 2 a 0 1 50_000_000 0)
    w ← ok "close b" (txTrade w 2 a 1 1 50_000_000 0)
    for x in [0, 1, a] do w := (txRefresh w 2 x).2
    s := { s with worstOver := max s.worstOver ((s.usedY : Int) - (getMkt w 2).realizedPool.toNat) }
    w := advanceClock w 2 2
    w ← ok "reset X0" (txUpdateAtkOracle w 2 100_000_000)
  let e ← f2End w k
  return s!"peak R {usd s.peakR}, credit given {usd s.credit} ({s.credit * 100 / (max s.peakR 1)} %); {e}\n" ++
    s!"      Option 1, reserve released with the X0 leg: {s.optX} of {k} opens pass; released with the Y0 leg: {s.optY} of {k} pass, then reserve above R by {usd s.worstOver}"

/-- No credit: open Y0 with full IM in real money, then lose the free money on X0 to an own portfolio. -/
def f2Real (k : Nat) : Except String String := do
  let mut w ← f2Base (← initWorld { mkt2 := cfgX })
  let start := (getTokBal w kAtkTok).toNat
  for i in List.range k do
    let a := 2 + i
    w ← ok "dep" (txDeposit w a 9_000_000_000)
    w ← stepY w 0 0 true 1
    w ← ok "open Y0" (txTrade w 0 a 11 0 1_550_000_000 0)
    if real w a < (getPflHdr w a).totalIm.toNat then throw "not strict IM"
    w ← ok "X0" (txTrade w 2 a 0 0 100_000_000 0)
    if real w a < (getPflHdr w a).totalIm.toNat then throw "not strict IM"
    let mut n := 0
    for _ in List.range 90 do
      if (getPflHdr w a).capital > 60_000_000 then
        w ← walkX w 2 1 false
        w ← ok "ref a" (txRefresh w 2 a)
        n := n + 1
    w ← ok "ref A0" (txRefresh w 2 0)
    w ← ok "close X0" (txTrade w 2 a 0 1 100_000_000 0)
    w := (txRefresh w 2 0).2
    let c := (getPflHdr w 0).capital
    w ← ok "take the winnings out" (txWithdraw w 0 (c - 12_000_000_000))
    w := advanceClock w 2 2
    w ← ok "reset X0" (txUpdateAtkOracle w 2 100_000_000)
  let outlay := start - (getTokBal w kAtkTok).toNat
  let e ← f2End w k
  return s!"net wallet outlay for {k} portfolios {usd outlay}; {e}"

/-- #381's own case: `k` winners on X0, one paid-up loser (A0); each refreshes and opens the most it can on Y0. -/
def f2Winners (k : Nat) : Except String String := do
  let mut w ← initWorld { mkt2 := cfgX }
  w ← ok "dep A0" (txDeposit w 0 13_000_000_000)
  w ← ok "dep A1" (txDeposit w 1 80_000_000_000)
  w ← ok "dep A11" (txDeposit w 11 200_000_000_000)
  for i in List.range k do
    w ← ok "dep" (txDeposit w (2 + i) 7_000_000_000)
    w ← ok "X0" (txTrade w 2 (2 + i) (if i == 0 then 0 else 1) 0 100_000_000 0)
    w ← ok "X0 top" (txTrade w 2 (2 + i) 1 0 1_000_000 0)
  w ← walkX w 2 85 true
  w ← ok "ref loser" (txRefresh w 2 0)
  let pool := (getMkt w 2).realizedPool.toNat
  w ← stepY w 0 0 true 1
  let mut given := 0
  for i in List.range k do
    let a := 2 + i
    let r := txRefresh w 2 a
    w ← ok "ref winner" r
    let real0 := real w a
    let pool0 := (getMkt w 2).realizedPool.toNat
    for j in List.range 400 do
      let (rc, w') := txTrade w 0 a 11 0 (UInt64.ofNat (3_000_000_000 - 5_000_000 * j)) 0
      if rc == 0 then
        w := w'
        break
    if real w a > real0 then given := given + (pool0 - (getMkt w 2).realizedPool.toNat)
    else given := given + ((getPflHdr w a).totalIm.toNat - real w a)
  return s!"{k} winners, pool {usd pool}, credit given {usd given} ({given * 100 / pool} %), R left {usd (getMkt w 2).realizedPool.toNat}"

def main (_ : List String) : IO Unit := do
  let out ← IO.getStdout
  IO.println "F1 moves of Y0 against a 100,000 long (one move = 2 slots)"
  for (nm, im, mm, fee, mv) in [("500/250/50/5", (500 : UInt64), (250 : UInt64), (50 : UInt64), (5 : UInt64)),
      ("500/250/50/39", 500, 250, 50, 39), ("500/250/150/10", 500, 250, 150, 10)] do
    IO.println s!" im/mm/liqFee/maxMove = {nm}"
    f1Show "no sibling        " im mm fee mv .none
    f1Show "unpaid gain       " im mm fee mv .plain
    f1Show "+ stale 2nd leg   " im mm fee mv .staleLeg
    f1Show "+ X0 buffer 5,000 " im mm fee mv (.buffered 5_000_000_000)
    f1Show "+ X0 buffer 1,000 " im mm fee mv (.buffered 1_000_000_000)
    out.flush
  IO.println " late liquidator, 500/250/50/5: moves after Op 12 mode 1 first succeeds"
  for d in [0, 20, 30, 40, 60] do
    let sh : Except String String → String := fun | .ok s => s | .error e => "ERROR " ++ e
    IO.println s!"  +{d}: no sibling: {sh (f1Late .none false d)} | unpaid gain: {sh (f1Late .plain false d)} | settling the loser first: {sh (f1Late .plain true d)}"
    out.flush
  IO.println s!" honest sibling gain: {match f1Honest with | .ok s => s | .error e => "ERROR " ++ e}"
  IO.println "F2, 8 portfolios with 155,000 each on Y0"
  IO.println s!"  credit route: {match f2Credit 8 with | .ok s => s | .error e => "ERROR " ++ e}"
  IO.println s!"  real money  : {match f2Real 8 with | .ok s => s | .error e => "ERROR " ++ e}"
  IO.println s!"  #381 case   : {match f2Winners 6 with | .ok s => s | .error e => "ERROR " ++ e}"

end Replay

def main := Replay.main
