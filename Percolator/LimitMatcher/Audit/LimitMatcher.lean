import Percolator.LimitMatcher.Impl.LimitMatcher
import Percolator.Layout
import LeanSVM.Svm.Decl

/-!
# Percolator.LimitMatcher.Audit.LimitMatcher

What the personal limit-order matcher (`limit_matcher.so`) promises its users, stated over the
deployed `Percolator.LimitMatcher.dispatch` run as one transaction (`executeChainTxn`), plus one
concrete witness per promise.

User story: Alice binds one 896-byte book (`ctx`) to her Percolator portfolio and rests up to 8
orders in it. Only Alice edits the book; a fill only happens inside Percolator's
`TradeWithMatcher` (Op 23) for Alice's own portfolio bound to this book; the trailing-stop crank
only reads a fresh, active Percolator market of the pinned DEX; and no matcher instruction ever
changes an account owned by another program (zero custody).

## Named trust assumptions
- **Clock:** the runtime's Clock sysvar supplies the transaction slot `c.slot` (Op 5).
- **Instructions sysvar:** the runtime fills the account at `Sysvar1nstructions1111…` with the
  real top-level instruction list (Op 2).
- **Counterparty:** which orders fill, at what price, is the owner's resting order against the
  taker's offer; Percolator Core (not this program) moves funds.
The matcher makes no CPI, so no promise depends on another program's behaviour.
-/
namespace Percolator.LimitMatcher.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.LimitMatcher

/-! ### Running the deployed program -/

/-- `true` iff the deployed dispatch succeeds on the serialized transaction `(c, ms, sg, ix)`. -/
abbrev lmOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (LimitMatcher.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

/-- The chain after the transaction (unchanged if it fails). -/
abbrev runLm (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid LimitMatcher.dispatch ms sg ix

/-! ### The book, decoded -/

/-- Header of a `LimitBookCtx` (896 bytes). -/
structure BookView where
  magic          : UInt32
  owner          : Pubkey
  percolatorProg : Pubkey
  dex            : Pubkey
  paused         : UInt8
  deriving DecidableEq, Repr

def readBook (b : ByteArray) : BookView where
  magic          := byteArrayReadU32 b BookOff.magic.toNat
  owner          := byteArrayReadPubkey b BookOff.owner.toNat
  percolatorProg := byteArrayReadPubkey b BookOff.percolatorProg.toNat
  dex            := byteArrayReadPubkey b BookOff.dex.toNat
  paused         := byteArrayRead b BookOff.paused.toNat

/-- One 80-byte order slot `i` of a book. -/
structure OrderView where
  active    : UInt8
  orderType : UInt8
  flags     : UInt8
  marketId  : UInt64
  deriving DecidableEq, Repr

def readOrder (b : ByteArray) (i : Nat) : OrderView :=
  let o := BookOff.ordersBase.toNat + i * BookOff.orderStride.toNat
  { active    := byteArrayRead b (o + OrdOff.active.toNat)
    orderType := byteArrayRead b (o + OrdOff.orderType.toNat)
    flags     := byteArrayRead b (o + OrdOff.flags.toNat)
    marketId  := byteArrayReadU64 b (o + OrdOff.marketId.toNat) }

/-- `k` is a live book of this program: owned by `pid`, exactly 896 bytes, `MRET` header. -/
def LiveBook (c : Chain) (pid k : Pubkey) : Prop :=
  (c.acctOrEmpty k).owner = pid ∧ (c.acctOrEmpty k).data.size = BookOff.size.toNat ∧
    (readBook (c.acctOrEmpty k).data).magic = MAGIC_MRET

/-- The `Sysvar1nstructions1111111111111111111111111` account id. -/
def sysvarInstructionsId : Pubkey := ⟨SYSVAR_IX_W0, SYSVAR_IX_W1, SYSVAR_IX_W2, SYSVAR_IX_W3⟩

/-- The currently executing top-level instruction, as recorded in the instructions sysvar data `d`
    (Agave layout: `u16` count, `u16` offsets, per instruction `u16` account count, 33-byte
    account entries, 32-byte program id, `u16` data length, data; current index in the last 2 bytes). -/
structure TopIx where
  program : Pubkey
  op      : UInt8
  acct0   : Pubkey
  acct3   : Pubkey
  acct5   : Pubkey
  deriving DecidableEq, Repr

def currentTopIx (d : ByteArray) : TopIx :=
  let cur := (byteArrayReadU16 d (d.size - 2)).toNat
  let p := (byteArrayReadU16 d (2 + cur * 2)).toNat
  let n := (byteArrayReadU16 d p).toNat
  { program := byteArrayReadPubkey d (p + 2 + n * 33)
    op      := byteArrayRead d (p + 36 + n * 33)
    acct0   := byteArrayReadPubkey d (p + 3)
    acct3   := byteArrayReadPubkey d (p + 102)
    acct5   := byteArrayReadPubkey d (p + 168) }

/-! ### Promise 1: only the book's owner edits it (Ops 1 `PlaceOrder`, 3 `CancelOrder`, 4 `CancelAll`) -/

/-- Any successful place / cancel / cancel-all was signed by the owner recorded in the book, on a
    live book of this program. -/
def BookEditsOwnerOnly : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → 0 < ix.size →
    (byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4) →
    lmOk c pid ms sg ix = true →
    ∃ ctx owner rest,
      ms = ctx :: owner :: rest ∧
      owner.key ∈ sg ∧ LiveBook c pid ctx.key ∧
      (readBook (c.acctOrEmpty ctx.key).data).owner = owner.key

/-! ### Promise 2: nobody else can (Ops 1 / 3 / 4) -/

/-- A place / cancel / cancel-all not signed by the second account, or naming a book recorded for
    another owner, fails and changes nothing. -/
def BookEditsRejectNonOwner : Prop :=
  ∀ c pid ctx owner rest sg ix,
    let ms := ctx :: owner :: rest
    LocalTxSetup c ms sg ix pid → 0 < ix.size →
    (byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4) →
    (owner.key ∉ sg ∨ (readBook (c.acctOrEmpty ctx.key).data).owner ≠ owner.key) →
    lmOk c pid ms sg ix = false ∧ (runLm c pid ms sg ix).accts = c.accts

/-! ### Promise 3: a book is created once, by its own key and owner, for a real DEX (Op 0 `InitBook`) -/

/-- Any successful `InitBook` was co-signed by the book account and the owner, on a fresh
    (`magic = 0`) 896-byte account of this program, and pins a genuine Percolator `Dex` (owned by
    the named Percolator program, exact size, `PDEX` magic). -/
def InitBookFreshAndSigned : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 0 →
    lmOk c pid ms sg ix = true →
    ∃ ctx owner percProg dex rest,
      ms = ctx :: owner :: percProg :: dex :: rest ∧
      ctx.key ∈ sg ∧ owner.key ∈ sg ∧
      (c.acctOrEmpty ctx.key).owner = pid ∧
      (c.acctOrEmpty ctx.key).data.size = BookOff.size.toNat ∧
      (readBook (c.acctOrEmpty ctx.key).data).magic = 0 ∧
      (c.acctOrEmpty dex.key).owner = percProg.key ∧
      (c.acctOrEmpty dex.key).data.size = DexOff.size.toNat ∧
      byteArrayReadU32 (c.acctOrEmpty dex.key).data DexOff.magic.toNat = MAGIC_DEX

/-! ### Promise 4: an existing book cannot be re-initialised or hijacked (Op 0) -/

/-- An `InitBook` the book account or the owner did not sign, or on an already-initialised book,
    fails and changes nothing. -/
def InitBookRejectsHijack : Prop :=
  ∀ c pid ctx owner rest sg ix,
    let ms := ctx :: owner :: rest
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 0 →
    (ctx.key ∉ sg ∨ owner.key ∉ sg ∨ (readBook (c.acctOrEmpty ctx.key).data).magic ≠ 0) →
    lmOk c pid ms sg ix = false ∧ (runLm c pid ms sg ix).accts = c.accts

/-! ### Promise 5: fills only for the owner's own portfolio, inside Percolator (Op 2 `FillOrders`) -/

/-- Any successful `FillOrders` ran inside a Percolator `TradeWithMatcher`: the instructions
    sysvar's current top-level instruction is the book's pinned Percolator program, opcode 23, with
    accounts 0 / 3 / 5 = the book's DEX / this portfolio / this book. It ran on a live, unpaused
    book, for a Percolator portfolio (owned by the book's pinned Percolator program, exact size,
    `PFLO` magic) on the book's pinned DEX, owned by the book's owner, and bound to this book as
    its matcher. -/
def FillOrdersOwnPortfolioOnly : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 2 →
    lmOk c pid ms sg ix = true →
    ∃ ctx sysvarIx lpPfl rest,
      ms = ctx :: sysvarIx :: lpPfl :: rest ∧
      let bk := readBook (c.acctOrEmpty ctx.key).data
      let pf := (c.acctOrEmpty lpPfl.key).data
      LiveBook c pid ctx.key ∧ bk.paused = 0 ∧
      sysvarIx.key = sysvarInstructionsId ∧
      (c.acctOrEmpty lpPfl.key).owner = bk.percolatorProg ∧
      pf.size = PflOff.size.toNat ∧
      byteArrayReadU32 pf PflOff.magic.toNat = MAGIC_PORTFOLIO ∧
      byteArrayReadPubkey pf PflOff.dex.toNat = bk.dex ∧
      byteArrayReadPubkey pf PflOff.owner.toNat = bk.owner ∧
      byteArrayReadPubkey pf PflOff.matcherCtx.toNat = ctx.key ∧
      let t := currentTopIx (c.acctOrEmpty sysvarIx.key).data
      t.program = bk.percolatorProg ∧ t.op = IxOp.tradeWithMatcher ∧
      t.acct0 = bk.dex ∧ t.acct3 = lpPfl.key ∧ t.acct5 = ctx.key

/-! ### Promise 6: a direct or foreign-portfolio fill fails (Op 2) -/

/-- A `FillOrders` with a portfolio owned by someone other than the book's owner, or not bound to
    this book, or on a paused book, or without the real instructions sysvar, fails and changes
    nothing. -/
def FillOrdersRejectsForeign : Prop :=
  ∀ c pid ctx sysvarIx lpPfl rest sg ix,
    let ms := ctx :: sysvarIx :: lpPfl :: rest
    let bk := readBook (c.acctOrEmpty ctx.key).data
    let pf := (c.acctOrEmpty lpPfl.key).data
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 2 →
    (byteArrayReadPubkey pf PflOff.owner.toNat ≠ bk.owner ∨
     byteArrayReadPubkey pf PflOff.matcherCtx.toNat ≠ ctx.key ∨
     bk.paused ≠ 0 ∨ sysvarIx.key ≠ sysvarInstructionsId) →
    lmOk c pid ms sg ix = false ∧ (runLm c pid ms sg ix).accts = c.accts

/-! ### Promise 7: the trailing-stop crank reads only a fresh, active market of the pinned DEX (Op 5) -/

/-- Any successful `CrankTrailing` read a live book and a Percolator market (owned by the book's
    pinned Percolator program, exact size, `MKTP` magic) of the book's DEX, `ACTIVE`, whose last
    oracle slot is at most `maxStaleness` slots old; the slot it ratchets is an active, untriggered
    trailing stop on that market. -/
def CrankTrailingFreshActiveOnly : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 5 →
    lmOk c pid ms sg ix = true →
    ∃ ctx mkt rest,
      ms = ctx :: mkt :: rest ∧
      let bk := readBook (c.acctOrEmpty ctx.key).data
      let md := (c.acctOrEmpty mkt.key).data
      let od := readOrder (c.acctOrEmpty ctx.key).data (byteArrayRead ix 1).toNat
      LiveBook c pid ctx.key ∧
      (c.acctOrEmpty mkt.key).owner = bk.percolatorProg ∧
      md.size = MktOff.size.toNat ∧
      byteArrayReadU32 md MktOff.magic.toNat = MAGIC_MARKET ∧
      byteArrayReadPubkey md MktOff.dex.toNat = bk.dex ∧
      byteArrayRead md MktOff.status.toNat = STATUS_ACTIVE ∧
      (byteArrayReadU64 md MktOff.lastOracleSlot.toNat).toNat ≤ c.slot.toNat ∧
      c.slot.toNat ≤ (byteArrayReadU64 md MktOff.lastOracleSlot.toNat).toNat +
        (byteArrayReadU64 md MktOff.maxStaleness.toNat).toNat ∧
      2 ≤ ix.size ∧ (byteArrayRead ix 1).toNat < 8 ∧
      od.active ≠ 0 ∧ od.orderType = OrdType.trailingStop ∧ od.flags &&& OrdFlag.triggered = 0 ∧
      od.marketId = byteArrayReadU64 md MktOff.marketId.toNat

/-! ### Promise 8: a stale or inactive mark never moves a watermark (Op 5) -/

/-- A `CrankTrailing` against a market that is not `ACTIVE`, or whose oracle is older than its
    `maxStaleness`, fails and changes nothing. -/
def CrankTrailingRejectsStale : Prop :=
  ∀ c pid ctx mkt rest sg ix,
    let ms := ctx :: mkt :: rest
    let md := (c.acctOrEmpty mkt.key).data
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 5 →
    (byteArrayRead md MktOff.status.toNat ≠ STATUS_ACTIVE ∨
     c.slot.toNat < (byteArrayReadU64 md MktOff.lastOracleSlot.toNat).toNat ∨
     (byteArrayReadU64 md MktOff.lastOracleSlot.toNat).toNat +
        (byteArrayReadU64 md MktOff.maxStaleness.toNat).toNat < c.slot.toNat) →
    lmOk c pid ms sg ix = false ∧ (runLm c pid ms sg ix).accts = c.accts

/-! ### Promise 9: zero custody — no matcher transaction touches another program's account -/

/-- Any matcher transaction, successful or not, leaves every funded account owned by another
    program exactly as it was (lamports, owner, data). In particular it never moves anyone's
    tokens, portfolio or market state. -/
def NeverTouchesForeignAccounts : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid →
    ∀ k a, c.accts k = some a → a.owner ≠ pid → a.lamports ≠ 0 →
      (runLm c pid ms sg ix).accts k = some a

/-! ### Promise 10: unknown instructions fail -/

/-- Empty instruction data and every opcode `≥ 6` fail and change nothing. -/
def RejectsUnknownOpcode : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid →
    (ix.size = 0 ∨ 6 ≤ (byteArrayRead ix 0).toNat) →
    lmOk c pid ms sg ix = false ∧ (runLm c pid ms sg ix).accts = c.accts

/-! ### Non-vacuity: each promise's premise is met by a concrete transaction -/

/-- A real `PlaceOrder`, `CancelOrder` and `CancelAll` by the owner each succeed. -/
def BookEditsOwnerOnlyNV : Prop :=
  ∃ c pid ms sg ixP ixC ixA,
    LocalTxSetup c ms sg ixP pid ∧ LocalTxSetup c ms sg ixC pid ∧ LocalTxSetup c ms sg ixA pid ∧
    byteArrayRead ixP 0 = 1 ∧ byteArrayRead ixC 0 = 3 ∧ byteArrayRead ixA 0 = 4 ∧
    lmOk c pid ms sg ixP = true ∧ lmOk c pid ms sg ixC = true ∧ lmOk c pid ms sg ixA = true

/-- The same place fails unsigned and succeeds signed by the recorded owner. -/
def BookEditsRejectNonOwnerNV : Prop :=
  ∃ c pid ctx owner rest ix,
    let ms := ctx :: owner :: rest
    LocalTxSetup c ms [] ix pid ∧ LocalTxSetup c ms [owner.key] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧
    (readBook (c.acctOrEmpty ctx.key).data).owner = owner.key ∧
    lmOk c pid ms [] ix = false ∧ lmOk c pid ms [owner.key] ix = true

/-- A real `InitBook` succeeds. -/
def InitBookFreshAndSignedNV : Prop :=
  ∃ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧
    lmOk c pid ms sg ix = true

/-- The same `InitBook` fails without the book account's signature and succeeds with it. -/
def InitBookRejectsHijackNV : Prop :=
  ∃ c pid ctx owner rest ix,
    let ms := ctx :: owner :: rest
    LocalTxSetup c ms [owner.key] ix pid ∧ LocalTxSetup c ms [ctx.key, owner.key] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧
    lmOk c pid ms [owner.key] ix = false ∧ lmOk c pid ms [ctx.key, owner.key] ix = true

/-- A real `FillOrders` called from a Percolator `TradeWithMatcher` fills a resting order. -/
def FillOrdersOwnPortfolioOnlyNV : Prop :=
  ∃ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧
    lmOk c pid ms sg ix = true

/-- The same fill fails with a portfolio owned by someone else and succeeds with the owner's. -/
def FillOrdersRejectsForeignNV : Prop :=
  ∃ cBad cGood pid ctx sysvarIx lpPfl rest sg ix,
    let ms := ctx :: sysvarIx :: lpPfl :: rest
    LocalTxSetup cBad ms sg ix pid ∧ LocalTxSetup cGood ms sg ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧
    byteArrayReadPubkey (cBad.acctOrEmpty lpPfl.key).data PflOff.owner.toNat ≠
      (readBook (cBad.acctOrEmpty ctx.key).data).owner ∧
    lmOk cBad pid ms sg ix = false ∧ lmOk cGood pid ms sg ix = true

/-- A real `CrankTrailing` succeeds. -/
def CrankTrailingFreshActiveOnlyNV : Prop :=
  ∃ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 5 ∧
    lmOk c pid ms sg ix = true

/-- The same crank fails one slot past the staleness window and succeeds inside it. -/
def CrankTrailingRejectsStaleNV : Prop :=
  ∃ c pid ctx mkt rest sg ix,
    let ms := ctx :: mkt :: rest
    let md := (c.acctOrEmpty mkt.key).data
    let c' := { c with slot := c.slot - 1 }
    LocalTxSetup c ms sg ix pid ∧ LocalTxSetup c' ms sg ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 5 ∧
    (byteArrayReadU64 md MktOff.lastOracleSlot.toNat).toNat +
      (byteArrayReadU64 md MktOff.maxStaleness.toNat).toNat < c.slot.toNat ∧
    lmOk c pid ms sg ix = false ∧ lmOk c' pid ms sg ix = true

/-- A successful real transaction keeps a funded foreign account (the owner's wallet) unchanged. -/
def NeverTouchesForeignAccountsNV : Prop :=
  ∃ c pid ms sg ix k a,
    LocalTxSetup c ms sg ix pid ∧ c.accts k = some a ∧ a.owner ≠ pid ∧ a.lamports ≠ 0 ∧
    k ∈ ms.map TxAccMeta.key ∧ lmOk c pid ms sg ix = true ∧
    (runLm c pid ms sg ix).accts k = some a

/-- Opcode 6 fails where opcode 4 (`CancelAll`) on the same accounts succeeds. -/
def RejectsUnknownOpcodeNV : Prop :=
  ∃ c pid ms sg,
    LocalTxSetup c ms sg ⟨#[6]⟩ pid ∧ LocalTxSetup c ms sg ⟨#[4]⟩ pid ∧
    lmOk c pid ms sg ⟨#[6]⟩ = false ∧ lmOk c pid ms sg ⟨#[4]⟩ = true

/-! ### All promises -/

def AllPromises : Prop :=
  BookEditsOwnerOnly ∧ BookEditsOwnerOnlyNV ∧
  BookEditsRejectNonOwner ∧ BookEditsRejectNonOwnerNV ∧
  InitBookFreshAndSigned ∧ InitBookFreshAndSignedNV ∧
  InitBookRejectsHijack ∧ InitBookRejectsHijackNV ∧
  FillOrdersOwnPortfolioOnly ∧ FillOrdersOwnPortfolioOnlyNV ∧
  FillOrdersRejectsForeign ∧ FillOrdersRejectsForeignNV ∧
  CrankTrailingFreshActiveOnly ∧ CrankTrailingFreshActiveOnlyNV ∧
  CrankTrailingRejectsStale ∧ CrankTrailingRejectsStaleNV ∧
  NeverTouchesForeignAccounts ∧ NeverTouchesForeignAccountsNV ∧
  RejectsUnknownOpcode ∧ RejectsUnknownOpcodeNV

end Percolator.LimitMatcher.Audit
