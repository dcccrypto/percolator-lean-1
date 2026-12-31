import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerForm
import Percolator.Records

/-! Core Op 2: anybody creates a market in a dex, with rules that never change. -/
set_option autoImplicit false

namespace Percolator.Core.Impl.CreateMarket
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.VerifiedHandler
open Percolator
open Percolator.Rec (Dex)

accounts Create := dex, market, mint, oracle

/-- What the creator asks for. A key of 32 zero bytes means "nobody". -/
structure Terms where
  (imBps mmBps liqFeeBps tradeFeeBps maxMoveBps maxOi maxStaleness minMm fundingCfg maxFrontBps : UInt64)
  (rewardRecipient crossMarginBufferAuth bankruptcyBufferAuth rentTo : Pubkey)
  minBankruptcyBufferBps : UInt64

/-- What Op 2 reads. -/
structure Seen where
  terms : Terms
  number : UInt64
  (dexKey oracleKey : Pubkey)

/-- A share in parts of 10,000, rounded up. -/
@[inline] def bpsUp (x : UInt64) : UInt64 := (x + 9999) / BPS_DEN

/-- What five price moves in a row, each by the largest step, change at most (in parts of 10,000). -/
@[inline] def fiveSteps (step : UInt64) : UInt64 := 5 * step + bpsUp (12 * (step * step))

@[inline] def isKey (k : Pubkey) : Bool := !(k == Pubkey.zero)

/-- The rules of the market are sound. The first line keeps all numbers after it small. -/
@[inline] def sound (t : Terms) : Scalar Unit := do
  Scalar.require (t.imBps <= BPS_DEN && t.mmBps <= t.imBps && t.liqFeeBps <= t.mmBps) PErr.invalidParams
  Scalar.require (1 <= t.maxMoveBps && t.maxMoveBps <= 1500) PErr.invalidParams
  -- the maintenance margin covers five moves and then the fee of a takeover; a new position survives one move,
  -- also a short one, whose margin grows with the price
  let five := fiveSteps t.maxMoveBps
  Scalar.require (five + t.liqFeeBps + bpsUp (t.liqFeeBps * five) <= t.mmBps) PErr.invalidParams
  Scalar.require (t.mmBps + t.maxMoveBps + bpsUp (t.mmBps * t.maxMoveBps) <= t.imBps) PErr.invalidParams
  Scalar.require (1 <= t.maxStaleness && t.maxStaleness <= MAX_STALENESS) PErr.invalidParams
  Scalar.require (0 < t.minMm && t.minMm <= MAX_MKT_NOTIONAL) PErr.invalidParams
  Scalar.require (0 < t.maxOi && t.maxOi <= MAX_OI) PErr.invalidParams
  Scalar.require (t.tradeFeeBps <= 1000 && t.maxFrontBps <= BPS_DEN && t.minBankruptcyBufferBps <= BPS_DEN)
      PErr.invalidParams
  let most := (t.fundingCfg >>> 32) &&& 0xFFFF
  Scalar.require (t.fundingCfg == 0 || (1 <= most && most <= MAX_FUND_8H_BPS)) PErr.invalidParams
  -- somebody receives the trading fees, and somebody what is left at the end. One line, because the compiler cannot
  -- certify two choices in a row that end with the same key (lean-svm#229).
  Scalar.require (isKey t.rewardRecipient || (t.tradeFeeBps == 0 && isKey t.crossMarginBufferAuth)) PErr.invalidParams
  Scalar.require (isKey t.rentTo) PErr.invalidParams

/-- The new market. It has no price until its oracle gives one: `markPrice` is 0. -/
@[inline] def marketOf (s : Seen) (now : UInt64) : Rec.Market :=
  let t := s.terms
  { status := STATUS_ACTIVE, reserved := 0, maxFrontBps := t.maxFrontBps.toUInt16, marketId := s.number
    dex := s.dexKey, oracleAuth := s.oracleKey, markPrice := 0, lastOracleSlot := now, rentTo := t.rentTo
    imBps := t.imBps, mmBps := t.mmBps, liqFeeBps := t.liqFeeBps, tradeFeeBps := t.tradeFeeBps
    maxMoveBps := t.maxMoveBps, maxOi := t.maxOi, minMm := t.minMm, maxStaleness := t.maxStaleness
    rewardRecipient := t.rewardRecipient, crossMarginBufferAuth := t.crossMarginBufferAuth,
    bankruptcyBufferAuth := t.bankruptcyBufferAuth
    fundingCfg := t.fundingCfg
    -- nothing has moved yet
    kLong := K_ZERO, kShort := K_ZERO, premiumEwma := PREM_ZERO, premiumSlot := 0, fundingOwed := PREM_ZERO
    -- no money and no positions
    realizedPool := 0, crossMarginBuffer := 0, totalPosPnl := 0, oiLong := 0, oiShort := 0
    rawBasisLong := 0, rawBasisShort := 0, resolvedNum := 0, resolvedDen := 0, activeLegs := 0, remLong := 0
    remShort := 0
    rewardAccrued := 0, crossMarginLent := 0, bankruptcyBuffer := 0, windDownSlot := 0,
    minBankruptcyBufferBps := t.minBankruptcyBufferBps }

/-- The market account exists already: it belongs to this program, was never used, and signs. -/
@[inline] def unused : AccountSpec (Fin Create.count) where
  writable  := true
  signer    := true
  owner     := .program
  minSize   := Rec.Market.size
  exactSize := some Rec.Market.size
  tag       := some (0, 0)
  errTag    := Err.accountAlreadyInitialized

open Create in
/-- Op 2. -/
@[inline] def create (_ : UInt64) : Handler 2 (Fin Create.count) 217 Seen UInt64 where
  targets  := fun i => if i = 0 then dex else market
  specs    := [(dex, Dex.account { writable := true }),
    (market, unused)]
  distinct := [(dex, market), (market, dex)]
  errAlias := PErr.aliasedAccounts
  read     := do
    check ((← ixLen) == 217) Err.invalidInstructionData
    check (← same (Dex.q.quoteMint dex) (.account mint)) PErr.mintMismatch
    let terms : Terms := {
      imBps := ← arg 1, mmBps := ← arg 9, liqFeeBps := ← arg 17, tradeFeeBps := ← arg 25, maxMoveBps := ← arg 33
      maxOi := ← arg 41, maxStaleness := ← arg 49, minMm := ← arg 57, fundingCfg := ← arg 65, maxFrontBps := ← arg 73
      rewardRecipient := ← argPubkey 81, crossMarginBufferAuth := ← argPubkey 113,
          bankruptcyBufferAuth := ← argPubkey 145
      rentTo := ← argPubkey 177, minBankruptcyBufferBps := ← arg 209 }
    let number ← Dex.q.nextMarketId dex
    check (0 < number) PErr.invalidParams
    return ⟨terms, number, ← readKey dex, ← readKey oracle⟩
  compute  := fun s _ => do
    sound s.terms
    Scalar.add s.number 1
  fields   := fun i s now next =>
    if i = 0 then Dex.set [.nextMarketId next] else Rec.Market.init (marketOf s now)
  event    := fun s now _ => ⟨IxOp.createMarket.toUInt64, now, s.number, 0, 0⟩

end Percolator.Core.Impl.CreateMarket
