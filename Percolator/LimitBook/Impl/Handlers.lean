import LeanSVM.Program
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.StepHandler
import Percolator.LimitBook.Impl.Errors
import Percolator.LimitBook.Impl.Quote
import Percolator.LimitBook.QuoteStep
import Percolator.Records

/-!
# The six instructions of the limit order book
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslBranch
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslIxSysvar LeanSVM.Verify.StepHandler Percolator

/-- The account must sign. -/
@[inline] def signerSpec {ι : Type} : AccountSpec ι := { signer := true }

/-! ### Op 0 `InitBook`: `book` (writable, signer), `owner` (signer), `percolator`, `dex` -/

@[inline] def freshSpec : AccountSpec (Fin 4) :=
  { writable := true, signer := true, owner := .program, minSize := bookSize, exactSize := some bookSize,
    tag := some (0, 0), errTag := Err.accountAlreadyInitialized }

@[inline] def dexSpec : AccountSpec (Fin 4) :=
  { owner := .account 2, minSize := Rec.Dex.size, exactSize := some Rec.Dex.size,
    tag := some (0, Rec.Dex.marker), errOwner := LErr.badMarket,
    errSize := LErr.badMarket,
    errTag := LErr.badMarket }

@[inline] def initHandler : Handler 1 (Fin 4) 0 (Pubkey × Pubkey × Pubkey) (Pubkey × Pubkey × Pubkey) where
  targets := fun _ => 0
  specs := [(0, freshSpec), (1, signerSpec), (3, dexSpec)]
  read := do return (← readKey 1, ← readKey 2, ← readKey 3)
  compute := fun r _ => Pure.pure r
  -- the 16 words of the quotes, the 80 words of the orders, then the head with the marker
  fields := fun _ _ _ (owner, prog, dex) =>
    Writes.putZeroWords 16 16 <| Writes.putZeroWords 256 80 <|
      Head.init { status := 0, seq := 0, owner := owner, percolatorProg := prog, dex := dex, unused1 := 0,
                  unused2 := 0 }
  event := fun _ slot _ => ⟨0, slot, 0, 0, 0⟩

/-! ### Ops 3 `CancelOrder` and 4 `CancelAll`: `book` (writable), `owner` (signer) -/

@[inline] def bookSpec : AccountSpec (Fin 2) := Head.accountOf bookSize { writable := true }

/-- The book belongs to the signer. -/
@[inline] def byOwner {l : Nat} : Query (Fin 2) l Unit := do
  Query.check (← Query.same (.account 1) (Head.q.owner 0)) PErr.ownerMismatch

/-- Store an empty order at byte `base`. -/
@[inline] def clearAt (base : UInt64) (next : LeanSVM.Writes := LeanSVM.Writes.nil) : LeanSVM.Writes :=
  Order.setAt base [.word0 0 0 0 0 0 0 0 0, .market 0, .limit 0, .trigger 0, .remaining 0, .expiry 0, .param 0,
    .lastFill 0, .unused1 0, .unused2 0] next

/-- The partner of a linked order, which loses its link. -/
structure Partner where
  hit : Bool
  base : UInt64
  (active kind buys flags reserved1 reserved2 reserved3 : UInt8)

@[inline] def noPartner : Partner := ⟨false, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The order that order `slot` links to, if it links back. -/
@[inline] def partner {l : Nat} (slot : UInt64) : Query (Fin 2) l Partner := do
  let active ← Order.qAt.active 0 (orderAt slot)
  Query.branch (active != 0) (do
    let j := (← Order.qAt.link 0 (orderAt slot)).toUInt64
    Query.branch (j < 8 && j != slot) (do
      let base := orderAt j
      let a ← Order.qAt.active 0 base
      let back ← Order.qAt.link 0 base
      Query.branch (a != 0 && back.toUInt64 == slot) (do
        return ⟨true, base, a, ← Order.qAt.kind 0 base, ← Order.qAt.buys 0 base, ← Order.qAt.flags 0 base,
          ← Order.qAt.reserved1 0 base, ← Order.qAt.reserved2 0 base, ← Order.qAt.reserved3 0 base⟩)
        (Pure.pure noPartner))
      (Pure.pure noPartner))
    (Pure.pure noPartner)

@[inline] def cancelHandler : Handler 1 (Fin 2) 2 (UInt64 × Partner) (UInt64 × Partner) where
  targets := fun _ => 0
  specs := [(1, signerSpec), (0, bookSpec)]
  read := do
    byOwner
    let slot := (← Query.argByteAt 1).toUInt64
    Query.check (slot < 8) LErr.badSlot
    return (slot, ← partner slot)
  compute := fun r _ => Pure.pure r
  fields := fun _ _ _ (slot, p) =>
    appendWrites
      (whenWrites p.hit
        (Order.setAt p.base [.word0 p.active p.kind p.buys p.flags 0xFF p.reserved1 p.reserved2 p.reserved3]))
      (clearAt (orderAt slot))
  event := fun _ now _ => ⟨3, now, 0, 0, 0⟩

@[inline] def cancelAllHandler : Handler 1 (Fin 2) 0 Unit Unit where
  targets := fun _ => 0
  specs := [(1, signerSpec), (0, bookSpec)]
  read := byOwner
  compute := fun r _ => Pure.pure r
  -- the eight orders are the 80 words from byte 256 on
  fields := fun _ _ _ _ => Writes.putZeroWords 256 80 Writes.nil
  event := fun _ now _ => ⟨4, now, 0, 0, 0⟩

/-! ### Op 1 `PlaceOrder`: `book` (writable), `owner` (signer) -/

/-- What `PlaceOrder` asks for, with the yes-or-no byte and the flag bits already cut to what is stored. -/
structure Ask where
  slot : UInt64
  (kind buys flags link slot8 : UInt8)
  (market limit trigger qty expiry param : UInt64)

@[inline] def ask {l : Nat} : Query (Fin 2) l Ask := do
  let slot ← Query.argByteAt 1
  let kind ← Query.argByteAt 2
  let buys ← Query.argByteAt 3
  let flags ← Query.argByteAt 4
  let link ← Query.argByteAt 5
  let market ← Query.argAt 6
  let limit ← Query.argAt 14
  let trigger ← Query.argAt 22
  let qty ← Query.argAt 30
  let expiry ← Query.argAt 38
  let param ← Query.argAt 46
  return ⟨slot.toUInt64, kind, if buys != 0 then 1 else 0, flags &&& USER_FLAGS, link, slot, market, limit,
    trigger, qty,
    expiry, param⟩

/-- The numbers that each kind of order needs. -/
@[inline] def goodParams {l : Nat} (a : Ask) : Query (Fin 2) l Unit := do
  Query.check (a.slot < 8) LErr.badSlot
  Query.check (a.kind <= TWAP) LErr.badOrderType
  Query.check (a.market > 0 && a.qty > 0 && a.limit <= MAX_PRICE) PErr.invalidParams
  Query.branch (a.kind == LIMIT)
    (Query.check (a.limit > 0) PErr.invalidParams)
    (Query.branch (a.kind == STOP || a.kind == TAKE)
      (Query.check (a.trigger > 0 && a.trigger <= MAX_PRICE && a.param <= BPS_DEN) PErr.invalidParams)
      (Query.branch (a.kind == TRAILING)
        (Query.check (a.trigger > 0 && a.trigger <= MAX_PRICE && a.param > 0 && a.param <= 5000)
          PErr.invalidParams)
        (Query.branch (a.kind == TWAP)
          (Query.check (a.trigger > 0) PErr.invalidParams)
          (Pure.pure ()))))

/-- A link must name another slot with an order for the same market that is free or already linked to this slot. -/
@[inline] def goodLink {l : Nat} (a : Ask) : Query (Fin 2) l Unit :=
  Query.branch (a.link != NONE) (do
    let j := a.link.toUInt64
    Query.check (j < 8 && j != a.slot) LErr.badSlot
    let active ← Order.qAt.active 0 (orderAt j)
    let market ← Order.qAt.market 0 (orderAt j)
    Query.check (active != 0 && market == a.market) LErr.badSlot
    let back ← Order.qAt.link 0 (orderAt j)
    Query.check (back == NONE || back.toUInt64 == a.slot) LErr.badSlot)
    (Pure.pure ())

/-- The order that the new one is linked with. Without a link this reads the order's own slot and writes nothing:
a struct that comes out of a branch with a check in it does not certify (`lean-svm#218`). -/
@[inline] def linkTo {l : Nat} (a : Ask) : Query (Fin 2) l Partner := do
  goodLink a
  let base := orderAt (if a.link != NONE then a.link.toUInt64 else a.slot)
  return ⟨a.link != NONE, base, ← Order.qAt.active 0 base, ← Order.qAt.kind 0 base, ← Order.qAt.buys 0 base,
    ← Order.qAt.flags 0 base, ← Order.qAt.reserved1 0 base, ← Order.qAt.reserved2 0 base,
    ← Order.qAt.reserved3 0 base⟩

structure Placing where
  ask : Ask
  old : Partner
  new : Partner

/-- Store the first eight bytes of the order `p`, with `link`. -/
@[inline] def relink (p : Partner) (link : UInt8) : LeanSVM.Writes :=
  Order.setAt p.base [.word0 p.active p.kind p.buys p.flags link p.reserved1 p.reserved2 p.reserved3]

/-- Store the order that `a` asks for at byte `base`. -/
@[inline] def storeAt (base : UInt64) (a : Ask) (next : LeanSVM.Writes) : LeanSVM.Writes :=
  Order.setAt base [.word0 1 a.kind a.buys a.flags a.link 0 0 0, .market a.market, .limit a.limit,
    .trigger a.trigger, .remaining a.qty, .expiry a.expiry, .param a.param, .lastFill 0, .unused1 0, .unused2 0] next

@[inline] def placeHandler : Handler 1 (Fin 2) 54 Placing Placing where
  targets := fun _ => 0
  specs := [(1, signerSpec), (0, bookSpec)]
  read := do
    byOwner
    let a ← ask
    goodParams a
    let new ← linkTo a
    return ⟨a, ← partner a.slot, new⟩
  compute := fun r _ => Pure.pure r
  -- the old partner lets go, the order is stored, the new partner takes hold
  fields := fun _ _ _ r =>
    appendWrites (whenWrites r.old.hit (relink r.old NONE))
      (storeAt (orderAt r.ask.slot) r.ask (whenWrites r.new.hit (relink r.new r.ask.slot8)))
  event := fun _ now _ => ⟨1, now, 0, 0, 0⟩

/-! ### Op 2 `Quote`: `book` (writable), the maker's `portfolio`, the instructions account

The request is `MatcherRequest.bytes`. -/

/-- `Sysvar1nstructions1111111111111111111111111`. -/
def instructionsKey : Pubkey := ⟨0x66d17b1817d5a706, 0xc0c2fd5504d4da35, 0xa57556218fc624c1, 0x000000085fcbbadb⟩

@[inline] def portfolioSpec : AccountSpec (Fin 3) :=
  { minSize := Rec.Portfolio.accountSize, exactSize := some Rec.Portfolio.accountSize,
    tag := some (0, Rec.Portfolio.marker), errSize := Err.invalidAccountData,
    errTag := PErr.invalidMagic }

/-- The running top-level instruction is `TradeWithMatcher` of the book's Percolator program, and names the book's
DEX, this portfolio as the maker's and this book. -/
@[inline] def fromPercolator {l : Nat} : Query (Fin 3) l Unit := do
  Query.check ((← readKey 2) == instructionsKey) LErr.badSysvar
  let size ← Query.size 2
  Query.check (6 <= size) LErr.badSysvar
  let count := (← queryU16 2 0).toUInt64
  let current := (← queryU16 2 (size - 2)).toUInt64
  Query.check (current < count && 2 + current * 2 + 2 <= size) LErr.badSysvar
  let start := (← queryU16 2 (2 + current * 2)).toUInt64
  Query.check (start + 2 <= size) LErr.badSysvar
  let n := (← queryU16 2 start).toUInt64
  Query.check (8 <= n && n <= 64 && start + 37 + n * 33 <= size) LErr.wrongCaller
  Query.check (← Query.same (.field 2 (start + 3)) (Head.q.dex 0)) LErr.wrongCaller
  Query.check (← Query.same (.field 2 (start + 102)) (.account 1)) LErr.wrongCaller
  Query.check (← Query.same (.field 2 (start + 168)) (.account 0)) LErr.wrongCaller
  Query.check (← Query.same (.field 2 (start + 2 + n * 33)) (Head.q.percolatorProg 0))
    LErr.wrongCaller
  let length := (← queryU16 2 (start + 34 + n * 33)).toUInt64
  Query.check (1 <= length) LErr.wrongCaller
  Query.check ((← Query.byte 2 (start + 36 + n * 33)) == Percolator.IxOp.tradeWithMatcher)
    LErr.wrongCaller

/-- What `Quote` keeps: the slot, unix time, the request's number and the number of rows. The clock is in what `read`
returns, because the loop gets only that. -/
structure Batch where
  (slot time seq count : UInt64)

@[inline] def quoteHandler (slot time : UInt64) : Handler 1 (Fin 3) 64 Batch Batch where
  targets := fun _ => 0
  specs := [(0, Head.accountOf bookSize { writable := true }), (1, portfolioSpec)]
  read := do
    let count := (← Query.argByteAt MatcherHead.count).toUInt64
    let seq ← Query.argAt MatcherHead.number
    Query.check (1 <= count && count <= 8 && MatcherHead.size + count * MatcherAt.size <= (← Query.ixLen))
      Err.invalidInstructionData
    Query.requireLamports 1 LErr.wrongCaller
    Query.check (← Query.same (.owner 1) (Head.q.percolatorProg 0)) LErr.wrongCaller
    Query.check (← Query.same (.field 1 Rec.Portfolio.dexOff) (Head.q.dex 0)) PErr.dexMismatch
    Query.check (← Query.same (.field 1 Rec.Portfolio.ownerOff) (Head.q.owner 0)) PErr.ownerMismatch
    Query.check (← Query.same (.field 1 Rec.Portfolio.matcherCtxOff) (.account 0))
      LErr.wrongCaller
    fromPercolator
    return ⟨slot, time, seq, count⟩
  compute := fun r _ => Pure.pure r
  -- the header; the loop then answers the rows
  fields := fun _ _ _ r => Head.set [.header 0, .seq r.seq]
  event := fun _ now _ => ⟨2, now, 0, 0, 0⟩

/-- The book is account `book`; step `j` answers row `j`. -/
@[inline, dsl_unroll] def quoteLoop {n : Nat} {α : Type} (book : Fin n) (slot time count : α → UInt64) : Loop n α where
  table := book
  count := count
  step a ix j t := answerQ (slot a) (time a) (MatcherRequest.row ix j) (16 + 16 * UInt64.ofNat j) t
  body a table ix j := answerRow table ix (slot a) (time a) j
  valid a x := UInt64.ofNat (x.acct book).data.size = 896 ∧ (count a).toNat ≤ 8 ∧ 16 + 48 * (count a).toNat ≤ x.ix.size

/-- The handler with its loop over the rows, at this unix time. -/
@[inline, dsl_unroll] def quoteSteps (unix : UInt64) : UInt64 → Handler 1 (Fin 3) 64 Batch Batch :=
  withLoop (fun slot => quoteHandler slot unix) (quoteLoop 0 Batch.slot Batch.time Batch.count)

/-! ### Op 5 `CrankTrailing`: `book` (writable), `market` -/

@[inline] def marketSpec : AccountSpec (Fin 2) :=
  { minSize := Rec.Market.size, exactSize := some Rec.Market.size,
    tag := some (0, Rec.Market.marker), errSize := LErr.badMarket,
    errTag := LErr.badMarket }

structure Seen where
  base : UInt64
  buys : UInt8
  (trigger mark priced stale : UInt64)

@[inline] def crankHandler : Handler 1 (Fin 2) 2 Seen (UInt64 × UInt64) where
  targets := fun _ => 0
  specs := [(0, bookSpec), (1, marketSpec)]
  read := do
    Query.requireLamports 1 LErr.badMarket
    Query.check (← Query.same (.owner 1) (Head.q.percolatorProg 0)) LErr.badMarket
    Query.check (← Query.same (.field 1 Rec.Market.dexOff) (Head.q.dex 0)) LErr.badMarket
    Query.check ((← Query.byte 1 Rec.Market.statusOff) == Percolator.STATUS_ACTIVE) PErr.invalidStatus
    let slot := (← Query.argByteAt 1).toUInt64
    Query.check (slot < 8) LErr.badSlot
    let base := orderAt slot
    let active ← Order.qAt.active 0 base
    let kind ← Order.qAt.kind 0 base
    Query.check (active != 0 && kind == TRAILING) LErr.badOrderType
    let market ← Order.qAt.market 0 base
    Query.check (market == (← Query.word 1 Rec.Market.marketIdOff)) LErr.badMarket
    let flags ← Order.qAt.flags 0 base
    Query.check ((flags &&& FIRED) == 0) LErr.badOrderType
    return ⟨base, ← Order.qAt.buys 0 base, ← Order.qAt.trigger 0 base, ← Query.word 1 Rec.Market.markPriceOff,
      ← Query.word 1 Rec.Market.lastOracleSlotOff, ← Query.word 1 Rec.Market.maxStalenessOff⟩
  -- a buy follows the lowest price seen, a sell the highest
  compute := fun r now => do
    Scalar.require (r.priced <= now && now - r.priced <= r.stale && r.mark != 0) PErr.oracleStale
    let followed :=
      if r.buys != 0 then (if r.trigger <= r.mark then r.trigger else r.mark)
      else (if r.trigger <= r.mark then r.mark else r.trigger)
    return (r.base, followed)
  fields := fun _ _ _ (base, followed) => Order.setAt base [.trigger followed]
  event := fun _ now _ => ⟨5, now, 0, 0, 0⟩

end Percolator.LimitBook
