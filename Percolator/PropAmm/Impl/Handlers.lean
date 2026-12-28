import LeanSVM.Program
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.StepHandler
import Percolator.Oracle.Impl.Formats
import Percolator.Oracle.Records
import Percolator.PropAmm.Impl.Quote
import Percolator.PropAmm.QuoteStep

/-!
# The PropAMM's four instructions
-/
set_option autoImplicit false

namespace Percolator.PropAmm
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.StepHandler Percolator
open Percolator.Oracle (Now freshAt)

def paused : UInt64 := 200

/-- The impact in basis points of the largest fill, for an impact of at most 10,000: `maxFill * impact / 1000000`. -/
@[inline] def largestMove (maxFill impact : UInt64) : UInt64 :=
  maxFill / 1000000 * impact + maxFill % 1000000 * impact / 1000000

/-! ### Op 0 `InitPropAmm`: `context` (writable, signer), `owner` (signer)

The context signs, so nobody can take it between its creation and this instruction. -/

/-- A fresh account of this program. -/
@[inline] def freshSpec : AccountSpec (Fin 2) :=
  { writable := true, signer := true, owner := .program, minSize := contextSize, exactSize := some contextSize,
    tag := some (0, 0), errTag := Err.accountAlreadyInitialized }

/-- Market slot `i`: a number that is not zero if the list is that long, and zero after its end. -/
@[inline] def marketSlot (i count id : UInt64) : Query (Fin 2) 404 UInt64 := do
  Query.check ((decide (i < count)) == (id != 0)) PErr.invalidParams
  return id

/-- What `InitPropAmm` writes: the record and the eight adapters behind it. -/
structure Made where
  record : Context
  (a0 a1 a2 a3 a4 a5 a6 a7 : Pubkey)

@[inline] def initHandler : Handler 1 (Fin 2) 404 Made Made where
  targets := fun _ => 0
  specs := [(0, freshSpec), (1, { signer := true })]
  read := do
    let paused ← Query.argByteAt 1
    let allowedCount ← Query.argByteAt 2
    let count := allowedCount.toUInt64
    let halfSpread ← Query.arg 4
    let impact ← Query.arg 12
    let maxFill ← Query.arg 20
    let maxAge ← Query.arg 92
    let maxConf ← Query.arg 100
    let rate ← Query.arg 108
    Query.check (1 <= count && count <= 8) PErr.invalidParams
    Query.check (paused <= 1 && halfSpread <= BPS_DEN && impact <= BPS_DEN && maxFill > 0) PErr.invalidParams
    Query.check (maxAge > 0 && maxConf <= BPS_DEN) PErr.invalidParams
    Query.check (spreadFits halfSpread (largestMove maxFill impact) maxAge rate) PErr.invalidParams
    let owner ← readKey 1
    let market0 ← marketSlot 0 count (← Query.arg 28)
    let market1 ← marketSlot 1 count (← Query.arg 36)
    Query.check (market1 == 0 || market1 != market0) PErr.invalidParams
    let market2 ← marketSlot 2 count (← Query.arg 44)
    Query.check (market2 == 0 || (market2 != market0 && market2 != market1)) PErr.invalidParams
    let market3 ← marketSlot 3 count (← Query.arg 52)
    Query.check (market3 == 0 || (market3 != market0 && market3 != market1 && market3 != market2)) PErr.invalidParams
    let market4 ← marketSlot 4 count (← Query.arg 60)
    Query.check (market4 == 0 || (market4 != market0 && market4 != market1 && market4 != market2 &&
      market4 != market3)) PErr.invalidParams
    let market5 ← marketSlot 5 count (← Query.arg 68)
    Query.check (market5 == 0 || (market5 != market0 && market5 != market1 && market5 != market2 &&
      market5 != market3 && market5 != market4)) PErr.invalidParams
    let market6 ← marketSlot 6 count (← Query.arg 76)
    Query.check (market6 == 0 || (market6 != market0 && market6 != market1 && market6 != market2 &&
      market6 != market3 && market6 != market4 && market6 != market5)) PErr.invalidParams
    let market7 ← marketSlot 7 count (← Query.arg 84)
    Query.check (market7 == 0 || (market7 != market0 && market7 != market1 && market7 != market2 &&
      market7 != market3 && market7 != market4 && market7 != market5 && market7 != market6)) PErr.invalidParams
    let adapterProg ← argPubkey 116
    let record : Context :=
      { status := 0, seq := 0, owner := owner, halfSpreadBps := halfSpread, impactBps := impact,
        maxFillQty := maxFill, paused := paused, allowedCount := allowedCount, unused1 := 0, unused2 := 0,
        unused3 := 0, market0 := market0, market1 := market1, market2 := market2, market3 := market3,
        market4 := market4, market5 := market5, market6 := market6, market7 := market7, maxAge := maxAge,
        maxConfBps := maxConf, staleCentiBps := rate, adapterProg := adapterProg }
    return ⟨record, ← argPubkey 148, ← argPubkey 180, ← argPubkey 212, ← argPubkey 244, ← argPubkey 276,
      ← argPubkey 308, ← argPubkey 340, ← argPubkey 372⟩
  compute := fun r _ => Pure.pure r
  -- the 16 words of the quotes, no noted price, the adapters, then the settings with the marker
  fields := fun _ _ _ r => Writes.putZeroWords 16 16 <| Writes.putZeroWords 584 24 <|
    Writes.putPubkey 328 r.a0 <| Writes.putPubkey 360 r.a1 <| Writes.putPubkey 392 r.a2 <|
    Writes.putPubkey 424 r.a3 <| Writes.putPubkey 456 r.a4 <| Writes.putPubkey 488 r.a5 <|
    Writes.putPubkey 520 r.a6 <| Writes.putPubkey 552 r.a7 <| Context.init r.record
  event := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩

/-! ### Op 1 `UpdatePropAmm`: `context` (writable), `owner` (signer) -/

@[inline] def contextSpec {n : Nat} : AccountSpec (Fin (n + 1)) := Context.accountOf contextSize { writable := true }

structure Update where
  (paused allowedCount unused1 unused2 : UInt8)
  unused3 : UInt32
  (halfSpread impact maxFill maxAge maxConf rate : UInt64)

@[inline] def updateHandler : Handler 1 (Fin 2) 52 Update Update where
  targets := fun _ => 0
  specs := [(1, { signer := true }), (0, contextSpec)]
  read := do
    Query.check (← Query.same (.account 1) (Context.q.owner 0)) PErr.ownerMismatch
    let paused ← Query.argByteAt 1
    Query.check (paused <= 1) PErr.invalidParams
    let halfSpread ← Query.arg 4
    let impact ← Query.arg 12
    let maxFill ← Query.arg 20
    let maxAge ← Query.arg 28
    let maxConf ← Query.arg 36
    let rate ← Query.arg 44
    Query.check (halfSpread <= BPS_DEN && impact <= BPS_DEN && maxFill > 0) PErr.invalidParams
    Query.check (maxAge > 0 && maxConf <= BPS_DEN) PErr.invalidParams
    Query.check (spreadFits halfSpread (largestMove maxFill impact) maxAge rate) PErr.invalidParams
    return ⟨paused, ← Context.q.allowedCount 0, ← Context.q.unused1 0, ← Context.q.unused2 0, ← Context.q.unused3 0,
      halfSpread, impact, maxFill, maxAge, maxConf, rate⟩
  compute := fun r _ => Pure.pure r
  fields := fun _ _ _ r =>
    Context.set [.halfSpreadBps r.halfSpread, .impactBps r.impact, .maxFillQty r.maxFill,
      .word25 r.paused r.allowedCount r.unused1 r.unused2 r.unused3, .maxAge r.maxAge, .maxConfBps r.maxConf,
      .staleCentiBps r.rate]
  event := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩

/-! ### Op 2 `PropAmmQuote`: `context` (writable), `maker`, the instructions account, no signer

The data is a `MatcherRequest`. Core also passes the maker's portfolio and the instructions account; this matcher
reads neither. -/

structure Quoting where
  (number count slot time : UInt64)

@[inline] def Quoting.now (q : Quoting) : Now := ⟨q.slot, q.time⟩

@[inline] def quoteHandler (at_ : Now) : Handler 1 (Fin 3) 64 Quoting Quoting where
  targets := fun _ => 0
  specs := [(0, contextSpec), (1, {}), (2, {})]
  read := do
    Query.check ((← Context.q.paused 0) == 0) paused
    let count := (← Query.argByteAt 1).toUInt64
    Query.check (1 <= count && count <= 8 && MatcherHead.size + count * MatcherAt.size <= (← Query.ixLen))
      Err.invalidInstructionData
    let halfSpread ← Context.q.halfSpreadBps 0
    let maxFill ← Context.q.maxFillQty 0
    Query.check (halfSpread <= BPS_DEN && maxFill > 0) PErr.invalidParams
    return ⟨← Query.arg 8, count, at_.slot, at_.time⟩
  compute := fun r _ => Pure.pure r
  -- the number that the answer carries; the loop then answers the asks
  fields := fun _ _ _ r => Context.set [.header 0, .seq r.number]
  event := fun _ now _ => ⟨2, now, 0, 0, 0⟩

/-- The context is account `context`; step `j` answers ask `j`. -/
@[inline, dsl_unroll] def quoteLoop {n : Nat} {α : Type} (context : Fin n) (count : α → UInt64) (now : α → Now) :
    Loop n α where
  table := context
  count := count
  step a ix j t := (quoteE ix t (now a) (count a) j).map fun q =>
    DslLifecycle.applyWordsBytes t (quoteWords (.ofNat j) q)
  body a table ix j := quoteOne table ix j (now a).slot (now a).time
  valid a x := UInt64.ofNat (x.acct context).data.size = 776 ∧ (count a).toNat ≤ 8 ∧
    16 + 48 * (count a).toNat ≤ x.ix.size ∧ count a = (byteArrayRead x.ix 1).toUInt64

/-- The handler with its loop over the asks, at this unix time. -/
@[inline, dsl_unroll] def quoteSteps (unix : UInt64) : UInt64 → Handler 1 (Fin 3) 64 Quoting Quoting :=
  withLoop (fun slot => quoteHandler ⟨slot, unix⟩) (quoteLoop 0 Quoting.count Quoting.now)

/-! ### Op 3 `Note`: `context` (writable), `adapter`, no signer -/

/-- The account of a plain adapter; which program must own it is in the context. -/
@[inline] def adapterSpec : AccountSpec (Fin 2) :=
  { minSize := Percolator.Oracle.Rec.Adapter.size, exactSize := some Percolator.Oracle.Rec.Adapter.size,
    tag := some (0, Percolator.Oracle.Rec.Adapter.marker) }

structure Noting where
  (index price published clock : UInt64)

open Percolator.Oracle Percolator.OracleAdapter in
@[inline] def noteHandler (at_ : Now) : Handler 1 (Fin 2) 2 Noting Noting where
  targets := fun _ => 0
  specs := [(0, contextSpec), (1, adapterSpec)]
  read := do
    let i := (← Query.argByteAt 1).toUInt64
    let count := (← Context.q.allowedCount 0).toUInt64
    Query.check (i < count && count <= 8) PErr.invalidParams
    Query.check (← Query.same (.account 1) (.field 0 (328 + i * 32))) PErr.marketMismatch
    Query.check (← Query.same (.owner 1) (.field 0 Percolator.PropAmm.Context.adapterProgOff)) Err.illegalOwner
    Query.requireLamports 1
    Query.check ((← Query.word 1 Rec.Adapter.marketIdOff) == (← Query.word 0 (208 + i * 8))) PErr.marketMismatch
    let flags ← Query.byte 1 Rec.Adapter.flagsOff
    let alpha ← Query.word 1 Rec.Adapter.ewmaAlphaBpsOff
    Query.check ((flags &&& (FLAG_HAS_QUOTE ||| FLAG_HYBRID_AH)) == 0 && alpha == 0) PErr.invalidParams
    let live ← Query.word 1 Rec.Adapter.baseLiveOff
    let price ← Query.word 1 Rec.Adapter.basePriceOff
    Query.check (live != 0 && 0 < price && price <= MAX_PRICE) PErr.oracleStale
    let maxConf ← Context.q.maxConfBps 0
    Query.check (maxConf <= BPS_DEN) PErr.invalidParams
    Query.check ((← Query.word 1 Rec.Adapter.baseConfOff) <= price * maxConf / BPS_DEN) PErr.oracleStale
    let pyth := usesUnixTime (← Query.byte 1 Rec.Adapter.feedTypeOff)
    let published ← Query.word 1 Rec.Adapter.baseTimeOff
    Query.check (freshAt pyth at_ published (← Context.q.maxAge 0)) PErr.oracleStale
    let noted ← Query.word 0 (584 + i * 8)
    let before ← Query.word 0 (648 + i * 8)
    Query.check (noted == 0 || before <= published) PErr.oracleStale
    return ⟨i, price, published, if pyth then 1 else 0⟩
  compute := fun r _ => Pure.pure r
  fields := fun _ _ _ r =>
    Writes.put (584 + r.index * 8) r.price <| Writes.put (648 + r.index * 8) r.published <|
    Writes.put (712 + r.index * 8) r.clock Writes.nil
  event := fun _ now r => ⟨3, r.index, r.price, now, 0⟩

end Percolator.PropAmm
