import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.PromiseCreate
import Percolator.Core.Audit.InitDex
import Percolator.BufferPools.Audit.BufferPoolsRequest

/-!
# Cross-margin buffer Op 0 and Op 7 `InitPool`

Anybody can make a pool for a market: a cross-margin buffer pool (op 0) or a bankruptcy buffer pool (op 7). The market
says which: its authority for that money is the address of the pool. The address contains the market and the two waiting
times, so whoever set the authority fixed them, and nobody can make the pool with other ones.
Accounts: pool (writable), payer (writable, signs), market, dex, mint, core program, System program.
Data: `[op, cooldown : u64, delay : u64]`.

The pool starts with no shares. The first deposit locks 1000 of them for ever, so that nobody can make the next deposit
worthless (`Deposit.OnlyRoundingIsLost`, in `BufferPoolsDeposit`).

**WARNING.** The pool accepts any program as Core: the one that owns the market and the dex that you name. The pool
keeps its address. Before you deposit, read `percolatorProg` in the pool and check that it is the Core you mean.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Audit
open LeanSVM LeanSVM.Verify Percolator.BufferPoolsModule
open Percolator.BufferPoolsModule.Rec (Pool)

svm_call InitPoolCall (kind : PoolKind) accounts BufferPoolsModule.InitPool entry BufferPoolsModule.dispatch
  opcode kind.initOp
  records pool : Pool, mkt : Percolator.Rec.Market, dex : Percolator.Rec.Dex

namespace InitPoolCall
variable {kind : PoolKind} (d : InitPoolCall kind)

def cooldown : UInt64 := byteArrayReadU64 d.ix 1
def delay : UInt64 := byteArrayReadU64 d.ix 9

/-- What the address of the pool is made of: "insp" or "bufp", the market and the two waiting times. -/
def seeds : List UInt8 :=
  u32ToLeBytes (match kind with | .crossMarginBuffer => 0x70736E69 | .bankruptcyBuffer => 0x70667562) ++
    pubkeyToBytes d.mkt.key ++
    u64ToLeBytes d.cooldown ++ u64ToLeBytes d.delay

/-- The market's authority for the money of this kind of pool. -/
def authority : Pubkey :=
  match kind with
  | .crossMarginBuffer => d.mkt.before.crossMarginBufferAuth
  | .bankruptcyBuffer => d.mkt.before.bankruptcyBufferAuth

/-- What is true of every call on Solana and that no caller chooses: the rent rate is a usual one, and neither who pays
    nor the address of the pool is a deployed program. -/
def OnChain : Prop := UsualRent d.c.rent ∧ d.payer.old.executable = false ∧ d.pool.old.executable = false

/-- The longest cooldown and the longest delay are 1,512,000 slots, about 7 days. -/
def Allowed : Prop :=
  d.metas.length = 7 ∧ d.Distinct ∧ d.ix.size = 17 ∧
  -- the market and its dex are records of the Core that the call names, of their exact sizes
  IsRecord d.mkt.old d.core.key Percolator.Rec.Market.size Percolator.Rec.Market.marker ∧
  IsRecord d.dex.old d.core.key Percolator.Rec.Dex.size Percolator.Rec.Dex.marker ∧
  -- the market names this pool
  d.mkt.before.dex = d.dex.key ∧ d.authority = d.pool.key ∧
  d.dex.before.quoteMint = d.mint.key ∧
  -- the mint is money, as in `InitDex`: a classic SPL Token mint, initialised, and not the mint of wrapped SOL
  Percolator.Core.Audit.InitDex.Money d.mint.old d.mint.key ∧
  d.cooldown.toNat ≤ 1_512_000 ∧ d.delay.toNat ≤ 1_512_000 ∧
  -- there is no pool yet at this address, and SOL sent there before does not stand in the way
  AtCanonical d.seeds d.pid d.pool.key ∧ d.pool.writable ∧ Unused d.pool ∧
  CanPay d.payer (missing d.c.rent d.pool Pool.size) ∧
  d.sys.key = systemProgId
end InitPoolCall

/-- 1. Exactly these calls succeed. So the pool that the market names can be made, by anybody, and a payer that holds
    data, such as a receipt or a pool, never pays (`takesNothingFromData` in `Proofs/InitPoolPromises.lean`). -/
def InitPoolCall.OnlyAndAlwaysIfAllowed : Prop :=
  (∀ kind : PoolKind, Attempt.Exactly BufferPoolsModule.dispatch kind.initOp 7) ∧
  ∀ (kind : PoolKind) (d : InitPoolCall kind), (d.ok → d.Allowed) ∧ (d.OnChain → d.Allowed → d.ok)

/-- 2. The new pool: 168 bytes, every field. It has no shares. -/
def InitPoolCall.ExactlyThisPool : Prop := ∀ (kind : PoolKind) (d : InitPoolCall kind), d.ok →
  Pool.size = 168 ∧ IsRecord d.pool.new d.pid Pool.size Pool.marker ∧
  ∃ bump, CanonicalBump d.seeds d.pid d.pool.key bump ∧
    d.pool.after = { Pool.readBytes ByteArray.empty with
      bump, poolKind := match kind with | .crossMarginBuffer => 0 | .bankruptcyBuffer => 1
      cooldownSlots := d.cooldown, totalShares := 0, percolatorProg := d.core.key, dex := d.dex.key
      market := d.mkt.key, quoteMint := d.mint.key, withdrawDelaySlots := d.delay, marketId := d.mkt.before.marketId }

/-- 3. The payer pays what was missing for the pool's rent, and nothing else changes: only the pool and the payer. -/
def InitPoolCall.PayerPaysTheRent : Prop := ∀ (kind : PoolKind) (d : InitPoolCall kind), d.ok →
  d.OnlyChanges [d.payer.key, d.pool.key] ∧
  New d.c.rent d.pid Pool.size d.pool ∧ Paid d.payer (missing d.c.rent d.pool Pool.size)

/-- 4. There are examples that work, for both kinds: with nothing at the address, and with SOL sent there before. -/
def InitPoolCall.SomeCallSucceeds : Prop := ∀ kind,
  (∃ d : InitPoolCall kind, d.OnChain ∧ d.ok ∧ d.pool.old.lamports = 0) ∧
  ∃ d : InitPoolCall kind, d.OnChain ∧ d.ok ∧ d.pool.old.lamports ≠ 0

def InitPoolCall.Promises : Prop := OnlyAndAlwaysIfAllowed ∧ ExactlyThisPool ∧ PayerPaysTheRent ∧ SomeCallSucceeds
end Percolator.BufferPools.Audit
