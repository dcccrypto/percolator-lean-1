import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DslPubkeyQuery
import Percolator.Records
import Percolator.BufferPools.Impl.Records

/-!
# Percolator.BufferPools.Impl.InitPool

`InitPool`, op 0 for a cross-margin buffer pool and op 7 for a bankruptcy buffer pool, as one declared handler. The
address of a pool is the canonical one of its kind, its market and its two waiting times. The bump that the search finds
is stored.
-/
set_option autoImplicit false

namespace Percolator.BufferPoolsModule

open LeanSVM LeanSVM.Input Percolator
open LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open Percolator.BufferPoolsModule.Rec

/-- The two kinds of pool. Each has its own instructions `InitPool` and `Withdraw`, and its own addresses. -/
inductive PoolKind | crossMarginBuffer | bankruptcyBuffer
namespace PoolKind
@[inline] def byte : PoolKind → UInt8 | crossMarginBuffer => 0 | bankruptcyBuffer => 1
/-- The first seed of the address: "insp" or "bufp". -/
@[inline] def tag : PoolKind → UInt32 | crossMarginBuffer => 0x70736E69 | bankruptcyBuffer => 0x70667562
@[inline] def initOp : PoolKind → UInt8 | crossMarginBuffer => 0 | bankruptcyBuffer => 7
@[inline] def withdrawOp : PoolKind → UInt8 | crossMarginBuffer => 2 | bankruptcyBuffer => 8
/-- Where the market names the account that may take this kind of money out. -/
@[inline] def authOff : PoolKind → UInt64
  | crossMarginBuffer => Percolator.Rec.Market.crossMarginBufferAuthOff
  | bankruptcyBuffer => Percolator.Rec.Market.bankruptcyBufferAuthOff
end PoolKind

accounts InitPool := pool, payer, mkt, dex, mint, core, sys

/-- What a new pool stores. -/
structure InitView where
  ixLen : UInt64
  cooldown : UInt64
  delay : UInt64
  marketId : UInt64
  core : Pubkey
  dex : Pubkey
  market : Pubkey
  mint : Pubkey

/-- The pool that the payer pays for, at the one address of its kind, market and waiting times. -/
@[inline] def newPool (kind : PoolKind) : CreateCall (Fin InitPool.count) InitView Unit where
  address := { tag := kind.tag, seed1 := .account InitPool.mkt, seed2 := .u64Ix 1, seed3 := .u64Ix 9,
               account := InitPool.pool }
  payer := InitPool.payer
  system := InitPool.sys
  size := Pool.size
  contents := fun v _ _ bump => Pool.init
    { bump, poolKind := kind.byte, reserved := 0, cooldownSlots := v.cooldown, totalShares := 0,
      percolatorProg := v.core, dex := v.dex, market := v.market, quoteMint := v.mint,
      withdrawDelaySlots := v.delay, marketId := v.marketId }

open InitPool in
/-- The checks of `InitPool`: Core's market and DEX, and the market names this pool.
    Accounts: `pool (W), payer (W, S), mkt, dex, mint, core, sys`. Ix data: `[op, cooldown:u64, delay:u64]`,
    exactly 17 bytes. -/
@[inline] def initPool (kind : PoolKind) (_ : UInt64) : Handler 0 (Fin InitPool.count) 17 InitView Unit where
  targets := nofun
  specs := [(pool, { writable := true }), (payer, { signer := true, writable := true }),
    (mkt, { owner := .account core, minSize := Percolator.Rec.Market.size,
            exactSize := some Percolator.Rec.Market.size, tag := some (0, Percolator.Rec.Market.marker),
            errTag := PErr.invalidMagic }),
    (dex, { owner := .account core, minSize := Percolator.Rec.Dex.size, exactSize := some Percolator.Rec.Dex.size,
            tag := some (0, Percolator.Rec.Dex.marker), errTag := PErr.invalidMagic }),
    (mint, { minSize := 82, exactSize := some 82 })]
  errAlias := PErr.aliasedAccounts
  read := do
    check (← same (Percolator.Rec.Market.q.dex mkt) (.account dex)) IErr.dexMismatch
    check (← same (.field mkt kind.authOff) (.account pool)) IErr.authMismatch
    check (← same (.field dex Percolator.Rec.Dex.quoteMintOff) (.account mint)) IErr.mintMismatch
    -- the mint is money, as in `InitDex`: in particular not the mint of wrapped SOL
    check (← keyEqConst (.owner mint) poolTokenProg) PErr.invalidTokenProg
    requireLamports mint PErr.invalidTokenProg
    check ((← byte mint 45) == 1) PErr.invalidTokenProg
    check (!(← keyEqConst (.account mint) nativeMintPubkey)) PErr.invalidTokenProg
    let cooldown ← arg 1
    check (cooldown <= MAX_COOLDOWN_SLOTS) PErr.invalidParams
    let delay ← arg 9
    check (delay <= MAX_WITHDRAW_DELAY_SLOTS) PErr.invalidParams
    let ixLen ← Query.ixLen
    return { ixLen, cooldown, delay, marketId := ← Percolator.Rec.Market.q.marketId mkt, core := ← readKey core,
             dex := ← readKey dex, market := ← readKey mkt, mint := ← readKey mint }
  compute := fun v _ => Scalar.require (v.ixLen == 17) Err.invalidInstructionData
  fields := nofun
  event := fun v _ _ => ⟨EVT_POOL_INIT, v.cooldown, v.delay, kind.byte.toUInt64, 0⟩

end Percolator.BufferPoolsModule
