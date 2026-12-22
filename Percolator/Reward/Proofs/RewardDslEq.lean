import Percolator.RewardModule
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Reward.Proofs.RewardDslEq

`RewardModule` handlers are built from the DSL parts in `Percolator.Reward.Impl.RewardDsl`.
Each theorem here states one handler as straight-line `SolanaM`, so that proofs can step through
it. The left side is the code `RewardModule.dispatch` runs.
-/
namespace Percolator.RewardModule

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslEvent LeanSVM.Verify.DslPostStage
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslGenericEntry
open Percolator

/-- `nextCursor` only reads, so a duplicate check may run after it instead of before. -/
theorem requireNonDup_nextCursor_comm {β : Type} (a b : AccountView) (e : UInt64) (f : Ptr → SolanaM β) :
    (AccountView.requireNonDup a e >>= fun _ => AccountView.nextCursor b >>= f) =
      (AccountView.nextCursor b >>= fun p => AccountView.requireNonDup a e >>= fun _ => f p) := by
  have hNext : ∃ g : SvmState → Ptr, AccountView.nextCursor b = fun s => SvmStep.ok (g s) s := by
    refine ⟨fun s => if s.readU8 b == ABI.nonDupMarker then
      b + ((s.readU64 (b + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask) else b + 8, ?_⟩
    funext s
    unfold AccountView.nextCursor
    simp only [Bind.bind, SolanaM.bind, rawLoadU8, Pure.pure]
    split <;> rfl
  obtain ⟨g, hg⟩ := hNext
  rw [hg]
  funext s
  unfold AccountView.requireNonDup
  cases h : s.readU8 a == ABI.nonDupMarker <;>
    simp only [Bind.bind, SolanaM.bind, rawLoadU8, SolanaM.require, h, Bool.false_eq_true, ite_false, ite_true] <;> rfl

/-- A cursor that nothing uses can be dropped. -/
theorem nextCursor_discard {β : Type} (b : AccountView) (m : SolanaM β) :
    (AccountView.nextCursor b >>= fun _ => m) = m := by
  funext s
  unfold AccountView.nextCursor
  cases h : s.readU8 b == ABI.nonDupMarker <;>
    simp only [Bind.bind, SolanaM.bind, rawLoadU8, rawLoadU64, Pure.pure, SolanaM.pure, h, Bool.false_eq_true,
      ite_false, ite_true]

/-- Op 0 account loading, for any continuation: `initAccounts` equals the straight-line cursor walk. -/
theorem initAccounts_bind_eq {β : Type} (input : Ptr)
    (k : UInt64 → LeanSVM.ByteSlice → Ptr → AccountView → AccountView → AccountView → AccountView →
      AccountView → AccountView → AccountView → AccountView → AccountView → AccountView → AccountView →
      SolanaM β) :
    (do
      let (n, _c0, ix, progId) ← parseIxOnly input
      SolanaM.require (n >= 12 && ix.len >= 28) Err.invalidInstructionData
      let (cfg, _, percProg, dex, mkt, rewAuthPda, quoteMint) ← initAccounts input
      let quoteVault ← AccountView.nextCursor quoteMint
      let quoteTokProg ← AccountView.nextCursor quoteVault
      let targetMint ← AccountView.nextCursor quoteTokProg
      let targetEscrow ← AccountView.nextCursor targetMint
      let targetTokProg ← AccountView.nextCursor targetEscrow
      requireNonDup quoteVault
      requireNonDup targetEscrow
      k n ix progId cfg percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg targetMint targetEscrow
        targetTokProg) =
    (do
      let (n, c0, ix, progId) ← parseIxOnly input
      SolanaM.require (n >= 12 && ix.len >= 28) Err.invalidInstructionData
      let mktAdmin ← AccountView.nextCursor c0
      let percProg ← AccountView.nextCursor mktAdmin
      let dex ← AccountView.nextCursor percProg
      let mkt ← AccountView.nextCursor dex
      let rewAuthPda ← AccountView.nextCursor mkt
      let quoteMint ← AccountView.nextCursor rewAuthPda
      let quoteVault ← AccountView.nextCursor quoteMint
      let quoteTokProg ← AccountView.nextCursor quoteVault
      let targetMint ← AccountView.nextCursor quoteTokProg
      let targetEscrow ← AccountView.nextCursor targetMint
      let targetTokProg ← AccountView.nextCursor targetEscrow
      requireNonDup c0
      requireNonDup mktAdmin
      requireNonDup percProg
      requireNonDup dex
      requireNonDup mkt
      requireNonDup rewAuthPda
      requireNonDup quoteVault
      requireNonDup targetEscrow
      k n ix progId c0 percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg targetMint targetEscrow
        targetTokProg) := by
  simp only [DslEvent.verifiedBody, initAccounts, parseIxOnly, requireNonDup, requireNonDup_nextCursor_comm,
    bind_assoc, pure_bind]

set_option linter.unusedSimpArgs false in
/-- Op 0 `cfg` guards as straight-line checks. -/
theorem initCfgQ_bind {β : Type} (cfg percProg dex mkt quoteMint : AccountView)
    (ix : LeanSVM.ByteSlice) (pid : Ptr) (f : Unit → SolanaM β) :
    (Dsl.initCfgQ.run (Query.Cursor.fixed (DslEvent.slot5 cfg percProg dex mkt quoteMint) ix pid) >>= f) = (do
      SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
      SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) pid) Err.illegalOwner
      SolanaM.require ((← AccountView.lamports cfg) != 0) Err.accountNotRentExempt
      SolanaM.require ((← AccountView.dataLen cfg) == RewOff.size) Err.invalidAccountData
      SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0) Err.accountAlreadyInitialized
      f ()) := by
  simp only [Dsl.initCfgQ, run_bind, run_pure, check, same, Key.ptr, size, Query.lamports, writable, signer, tag,
    word, byte,
    bind_assoc, pure_bind,
    DslEvent.slot5_0, DslEvent.slot5_1, DslEvent.slot5_2, DslEvent.slot5_3, DslEvent.slot5_4]

set_option linter.unusedSimpArgs false in
/-- Op 0 `percolator` record guards as straight-line checks. -/
theorem initMarketQ_bind {β : Type} (cfg percProg dex mkt quoteMint : AccountView)
    (ix : LeanSVM.ByteSlice) (pid : Ptr) (f : Unit → SolanaM β) :
    (Dsl.initMarketQ.run
        (Query.Cursor.fixed (DslEvent.slot5 cfg percProg dex mkt quoteMint) ix pid) >>= f) = (do
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg))
        Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
      SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg))
        Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
      SolanaM.require ((← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
      SolanaM.require (← pubkeyEq (AccountView.keyPtr dex) (AccountView.dataPtr mkt + MktOff.dex))
        RErr.dexMismatch
      SolanaM.require
        (← pubkeyEq (AccountView.keyPtr quoteMint) (AccountView.dataPtr dex + DexOff.quoteMint))
        RErr.mintMismatch
      f ()) := by
  simp only [Dsl.initMarketQ, run_bind, run_pure, check, same, Key.ptr, size, Query.lamports, writable, signer, tag,
    word, byte,
    bind_assoc, pure_bind,
    DslEvent.slot5_0, DslEvent.slot5_1, DslEvent.slot5_2, DslEvent.slot5_3, DslEvent.slot5_4]

/-- `initRun` is `initPrefix` followed by the three batch-parameter writes. -/
theorem initRun_eq_stage (n : UInt64) (cfg percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg
    targetMint targetEscrow targetTokProg : AccountView) (cur : Query.Cursor Dsl.InitSlot) :
    initRun n cfg percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg targetMint targetEscrow
        targetTokProg cur =
      (initPrefix n cfg percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg targetMint targetEscrow
          targetTokProg cur >>= fun d => do
        storeU64 (AccountView.dataPtr (cur.slot 0)) RewOff.epochSlots d.epochSlots
        storeU64 (AccountView.dataPtr (cur.slot 0)) RewOff.minBatchQuote d.minBatchQuote
        storeU64 (AccountView.dataPtr (cur.slot 0)) RewOff.reserveRateE6 d.initReserveRateE6) := by
  have hReq : SolanaM.require true Err.invalidInstructionData = Pure.pure () := rfl
  unfold initRun
  simp only [DslEvent.verifiedBody, UInt64.zero_le, ge_iff_le, decide_true, hReq, pure_bind]
  rfl

set_option linter.unusedSimpArgs false in
/-- Op 0 (`InitReward`) as straight-line `SolanaM`. -/
theorem handleInitReward_eq (input : Ptr) : handleInitReward input = (do
    let (n, cfg, ix, progId) ← parseIxOnly input
    SolanaM.require (n >= 12 && ix.len >= 28) Err.invalidInstructionData
    let mktAdmin      ← AccountView.nextCursor cfg
    let percProg      ← AccountView.nextCursor mktAdmin
    let dex           ← AccountView.nextCursor percProg
    let mkt           ← AccountView.nextCursor dex
    let rewAuthPda    ← AccountView.nextCursor mkt
    let quoteMint     ← AccountView.nextCursor rewAuthPda
    let quoteVault    ← AccountView.nextCursor quoteMint
    let quoteTokProg  ← AccountView.nextCursor quoteVault
    let targetMint    ← AccountView.nextCursor quoteTokProg
    let targetEscrow  ← AccountView.nextCursor targetMint
    let targetTokProg ← AccountView.nextCursor targetEscrow

    requireNonDup cfg
    requireNonDup mktAdmin
    requireNonDup percProg
    requireNonDup dex
    requireNonDup mkt
    requireNonDup rewAuthPda
    requireNonDup quoteVault
    requireNonDup targetEscrow
    SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.lamports cfg) != 0) Err.accountNotRentExempt
    SolanaM.require ((← AccountView.dataLen cfg) == RewOff.size) Err.invalidAccountData
    SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0) Err.accountAlreadyInitialized

    -- Resolve possible Solana ABI duplicate accounts when `targetTokProg == quoteTokProg` (idx 8)
    -- or `targetMint == quoteMint` (idx 6) — Solana deduplicates identical pubkeys to 8-byte markers!
    let tMintDup ← rawLoadU8 targetMint
    let effTargetMint := if tMintDup == ABI.nonDupMarker then targetMint else quoteMint
    if tMintDup != ABI.nonDupMarker then
      SolanaM.require (tMintDup == 6) PErr.aliasedAccounts
    let tProgDup ← rawLoadU8 targetTokProg
    let effTargetTokProg := if tProgDup == ABI.nonDupMarker then targetTokProg else quoteTokProg
    if tProgDup != ABI.nonDupMarker then
      SolanaM.require (tProgDup == 8) PErr.aliasedAccounts

    -- Pin canonical SPL Token / Token-2022 for quoteMint & targetMint (blocks fake/noop programs!)
    SolanaM.require ((← rawLoadU8 quoteTokProg) == ABI.nonDupMarker) PErr.aliasedAccounts
    SolanaM.require ((← rawLoadU8 quoteMint)    == ABI.nonDupMarker) PErr.aliasedAccounts
    LeanSVM.Token2022.checkTokenOr2022ProgWithErr quoteTokProg PErr.invalidTokenProg
    if tProgDup == ABI.nonDupMarker then
      checkTokenOr2022Prog effTargetTokProg
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr quoteMint) (AccountView.keyPtr quoteTokProg)) RErr.mintMismatch
    SolanaM.require ((← AccountView.dataLen quoteMint) >= 82) Err.invalidAccountData
    let quoteDec ← loadU8 (AccountView.dataPtr quoteMint) 44
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr effTargetMint) (AccountView.keyPtr effTargetTokProg))
      RErr.mintMismatch
    let targetMintLen ← AccountView.dataLen effTargetMint
    SolanaM.require (targetMintLen >= 82) Err.invalidAccountData
    -- Reject dangerous Token-2022 TLV extensions (`DefaultAccountState=6`, `PermanentDelegate=12`, `TransferHook=14`)!
    if targetMintLen > 82 then
      SolanaM.require (targetMintLen >= 166) Err.invalidAccountData
      let tmData := AccountView.dataPtr effTargetMint
      SolanaM.require ((← loadU8 tmData 165) == 1) RErr.mintMismatch
      checkToken2022MintTlv tmData targetMintLen
    let targetDec ← loadU8 (AccountView.dataPtr effTargetMint) 44

    -- Validate genuine `percolator` Dex & Market owned by `percProg`,
    -- and pinned `mkt.rewardRecipient == rewAuthPda` (markets are adminless: `marketAdmin == 0`)!
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
    SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
    SolanaM.require ((← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
    let dData := AccountView.dataPtr dex
    let mData := AccountView.dataPtr mkt
    SolanaM.require (← pubkeyEq (AccountView.keyPtr dex) (mData + MktOff.dex)) RErr.dexMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteMint) (dData + DexOff.quoteMint)) RErr.mintMismatch
    let allowFreeze ← loadU8 dData DexOff.allowFreeze
    LeanSVM.Token2022.requireCollateralMint quoteMint quoteTokProg quoteDec (allowFreeze == 1)
      RErr.mintMismatch Err.invalidAccountData Err.uninitializedAccount RErr.mintMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr rewAuthPda) (mData + MktOff.rewardRecipient)) RErr.recipientBad
    let mktId ← loadU64 mData MktOff.marketId

    -- Verify dedicated empty PDA-owned quoteVault & targetEscrow (and disallow aliasing!)
    checkInitializedTokAcc quoteVault quoteTokProg quoteMint rewAuthPda
    checkInitializedTokAcc targetEscrow effTargetTokProg effTargetMint rewAuthPda
    SolanaM.require ((← loadU64 (AccountView.dataPtr quoteVault) 64) == 0) RErr.vaultMismatch
    SolanaM.require ((← loadU64 (AccountView.dataPtr targetEscrow) 64) == 0) RErr.vaultMismatch
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr quoteVault) (AccountView.keyPtr targetEscrow)))
      PErr.aliasedAccounts

    let bump              ← loadU8  ix.ptr 1
    let burnMode          ← loadU8  ix.ptr 2
    let epochSlots        ← loadU64 ix.ptr 4
    let minBatchQuote     ← loadU64 ix.ptr 12
    let initReserveRateE6 ← loadU64 ix.ptr 20
    verifyRewAuthPda cfg rewAuthPda bump progId
    SolanaM.require (burnMode <= 1) RErr.badBurnMode
    -- A mint with active freeze_authority could permanently freeze targetEscrow in either burnMode!
    SolanaM.require ((← loadU32 (AccountView.dataPtr effTargetMint) 46) == 0) RErr.mintMismatch
    -- `burnMode = 1` dead-sink transfers must not let `TransferFeeConfig` withhold fees (reclaimable),
    -- `findExtensionOffset` is `0` for a base 82-byte mint, so this is branch-free.
    let tfOff ← LeanSVM.Token2022.findExtensionOffset (AccountView.dataPtr effTargetMint) targetMintLen
      LeanSVM.Token2022.ExtensionType.TransferFeeConfig
    SolanaM.require (burnMode == 0 || tfOff == 0) RErr.mintMismatch
    if burnMode == 0 then
      -- SPL Token forbids Burn on wSOL NativeMint (must use burnMode = 1 dead-sink)
      SolanaM.require (!(← isNativeMint effTargetMint)) RErr.badBurnMode
      -- `is_native == COption::None` on the escrow: a wrapped-SOL escrow can never be burned.
      SolanaM.require ((← loadU32 (AccountView.dataPtr targetEscrow) 109) == 0) RErr.badBurnMode
    SolanaM.require (epochSlots >= MIN_EPOCH_SLOTS && epochSlots <= MAX_EPOCH_SLOTS) PErr.invalidParams
    SolanaM.require (minBatchQuote >= 1) PErr.invalidParams
    -- At `MAX_RATE_E6`, one epoch retains at most `floor((2^62-1) * 10^6 / 10^12)`.
    -- Capping `minBatchQuote` here keeps every valid rate able to fund a configured batch.
    SolanaM.require (minBatchQuote <= 4_611_686_018_427) PErr.invalidParams
    SolanaM.require (initReserveRateE6 >= MIN_RATE_E6 && initReserveRateE6 <= MAX_RATE_E6) PErr.invalidParams

    let cData := AccountView.dataPtr cfg
    zeroWords cData 0 (RewOff.size >>> 3)
    storeU32 cData RewOff.magic MAGIC_REWARD
    storeU8  cData RewOff.pdaBump bump
    storeU8  cData RewOff.burnMode burnMode
    storeU8  cData RewOff.quoteDecimals quoteDec
    storeU8  cData RewOff.targetDecimals targetDec
    pubkeyCopy (cData + RewOff.percProg)      (AccountView.keyPtr percProg)
    pubkeyCopy (cData + RewOff.dex)           (AccountView.keyPtr dex)
    pubkeyCopy (cData + RewOff.market)        (AccountView.keyPtr mkt)
    storeU64   cData RewOff.marketId          mktId
    pubkeyCopy (cData + RewOff.quoteMint)     (AccountView.keyPtr quoteMint)
    pubkeyCopy (cData + RewOff.quoteVault)    (AccountView.keyPtr quoteVault)
    pubkeyCopy (cData + RewOff.targetMint)    (AccountView.keyPtr effTargetMint)
    pubkeyCopy (cData + RewOff.targetEscrow)  (AccountView.keyPtr targetEscrow)
    pubkeyCopy (cData + RewOff.targetTokProg) (AccountView.keyPtr effTargetTokProg)

    if burnMode == 1 then
      SolanaM.require (n >= 13) Err.notEnoughAccountKeys
      let burnSinkTok ← AccountView.nextCursor targetTokProg
      requireNonDup burnSinkTok
      checkInitializedTokAcc burnSinkTok effTargetTokProg effTargetMint rewAuthPda
      SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) (AccountView.keyPtr targetEscrow)))
        PErr.aliasedAccounts
      SolanaM.require (!(← pubkeyEq (AccountView.keyPtr burnSinkTok) (AccountView.keyPtr quoteVault)))
        PErr.aliasedAccounts
      pubkeyCopy (cData + RewOff.burnSinkTok) (AccountView.keyPtr burnSinkTok)

    storeU64 cData RewOff.epochSlots epochSlots
    storeU64 cData RewOff.minBatchQuote minBatchQuote
    storeU64 cData RewOff.reserveRateE6 initReserveRateE6) := by
  unfold handleInitReward
  have hIte : ∀ {α β : Type} (c : Prop) [Decidable c] (t e : SolanaM α) (f : α → SolanaM β),
      (ite c t e >>= f) = ite c (t >>= f) (e >>= f) := by
    intros
    split
    · rfl
    · rfl
  refine (initAccounts_bind_eq input fun n ix progId cfg percProg dex mkt rewAuthPda quoteMint quoteVault
    quoteTokProg targetMint targetEscrow targetTokProg =>
      initRun n cfg percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg targetMint targetEscrow
        targetTokProg (Query.Cursor.fixed (DslEvent.slot5 cfg percProg dex mkt quoteMint) ix progId)).trans ?_
  iterate 28 (try refine congrArg (Bind.bind _) (funext fun _ => ?_))
  simp only [initRun_eq_stage, DslEvent.slot5_0]
  unfold initPrefix
  have hInitArgs : ∀ (cur : Query.Cursor Dsl.InitSlot),
      Dsl.initIxArgsQ.run cur = (do
        let bump ← loadU8 cur.ix.ptr 1
        let burnMode ← loadU8 cur.ix.ptr 2
        let epochSlots ← loadU64 cur.ix.ptr 4
        let minBatchQuote ← loadU64 cur.ix.ptr 12
        let initReserveRateE6 ← loadU64 cur.ix.ptr 20
        Pure.pure ⟨bump, burnMode, epochSlots, minBatchQuote, initReserveRateE6⟩) := fun _ => rfl
  have hInitChk : ∀ (a : Dsl.InitIxArgs),
      (Dsl.initParamChecksScalar a).run = (do
        SolanaM.require (a.epochSlots >= MIN_EPOCH_SLOTS && a.epochSlots <= MAX_EPOCH_SLOTS) PErr.invalidParams
        SolanaM.require (a.minBatchQuote >= 1) PErr.invalidParams
        SolanaM.require (a.minBatchQuote <= 4_611_686_018_427) PErr.invalidParams
        SolanaM.require (a.initReserveRateE6 >= MIN_RATE_E6 && a.initReserveRateE6 <= MAX_RATE_E6)
          PErr.invalidParams) := fun _ => rfl
  simp only [hInitArgs, hInitChk, DslEvent.verifiedBody]
  repeat' (first
    | with_reducible refine (initCfgQ_bind ..).trans ?_
    | with_reducible refine (initMarketQ_bind ..).trans ?_
    | with_reducible refine (solanaM_bind_assoc _ _ _).trans ?_
    | with_reducible refine (solanaM_pure_bind _ _).trans ?_
    | with_reducible refine (hIte _ _ _ _).trans ?_
    | with_reducible refine congrArg (Bind.bind _) (funext fun _ => ?_)
    | with_reducible refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
    | with_reducible rfl)

set_option linter.unusedSimpArgs false in
/-- The Op 1 tail as straight-line `SolanaM`: the code `startEpochPullAndTail` runs. -/
theorem startEpochTail_eq (cfg epochAcc : AccountView) (mktTerminal : Bool) (pulled : UInt64) :
    startEpochTail cfg epochAcc mktTerminal pulled = (do
    let cData := AccountView.dataPtr cfg
    let roll ← loadU64 cData RewOff.rolloverQuote
    let totalPot ← checkedAdd64 roll pulled
    let minBatch ← loadU64 cData RewOff.minBatchQuote
    let resRate ← loadU64 cData RewOff.reserveRateE6
    -- Decide funding from the full pot before rate-based truncation. A terminal market
    -- (`!mktIsLive || STATUS_RESOLVED`) is always permitted to drain any positive pot (`totalPot > 0`)
    -- so final `rewardAccrued` and post-close `rolloverQuote` are never permanently stranded.
    SolanaM.require (totalPot >= minBatch || (mktTerminal && totalPot > 0)) RErr.belowMinBatch
    -- Over-cap pots NEVER lock: only the portion that keeps `virtBids <= MAX_VIRT_BIDS` goes into
    -- this epoch, and the excess rolls over (`epochPot + excessRoll = totalPot`, exact conservation).
    -- On terminal dust (`totalPot < minBatch || totalPot == 1`), `virtBids = 0` clears 100% of
    -- `totalPot` (`quotePaid = qPot`, `rollover = 0`) on the first bid without leaving 1-atom dust.
    let maxPot ← maxEpochPotU64 resRate
    let isTerminalDust := mktTerminal && (totalPot < minBatch || totalPot == 1)
    let epochPot : UInt64 := if isTerminalDust || totalPot <= maxPot then totalPot else maxPot
    let excessRoll : UInt64 := totalPot - epochPot
    let virtBids ← if isTerminalDust then pure 0 else computeVirtBidsU64 epochPot resRate
    let epSlots ← loadU64 cData RewOff.epochSlots
    let curSlot ← getSlot
    let endSlot ← checkedAdd64 curSlot epSlots
    let newId ← checkedAdd64 (← loadU64 cData RewOff.activeEpochId) 1

    -- Initialize `EpochState` cleanly (zero-init first!)
    let eData := AccountView.dataPtr epochAcc
    zeroWords eData 0 (EpochOff.size >>> 3)
    storeU32 eData EpochOff.magic MAGIC_EPOCH
    storeU8  eData EpochOff.settled 0
    pubkeyCopy (eData + EpochOff.cfg) (AccountView.keyPtr cfg)
    storeU64 eData EpochOff.epochId newId
    storeU64 eData EpochOff.quotePot epochPot
    storeU64 eData EpochOff.virtBids virtBids
    storeU64 eData EpochOff.startSlot curSlot
    storeU64 eData EpochOff.endSlot endSlot

    -- Update `RewardCfg` active epoch pointer & conservation buckets
    pubkeyCopy (cData + RewOff.activeEpochAcc) (AccountView.keyPtr epochAcc)
    storeU64 cData RewOff.activeEpochId newId
    storeU64 cData RewOff.activeQuote epochPot
    storeU64 cData RewOff.rolloverQuote excessRoll
    log64 EVT_EPOCH_START newId epochPot virtBids endSlot) := by
  unfold startEpochTail startEpochInit
  have hIte : ∀ {α β : Type} (c : Prop) [Decidable c] (t e : SolanaM α) (f : α → SolanaM β),
      (ite c t e >>= f) = ite c (t >>= f) (e >>= f) := by
    intros
    split
    · rfl
    · rfl
  have hReq : SolanaM.require true Err.invalidInstructionData = Pure.pure () := rfl
  simp only [DslEvent.verifiedBody, Dsl.startCommit, Dsl.startPotQ, Dsl.startEpochFieldsWrites,
    run_bind, run_pure, check, word, Query.add, Scalar.query, Scalar.add,
    noClock, emitTargets, LeanSVM.Writes.emit, LeanSVM.Writes.put, LeanSVM.Writes.nil,
    DeclEvent.emit, DeclEvent.of, Event.emit, Fin.val_zero, hReq, bind_assoc, pure_bind, hIte,
    UInt64.zero_le, ge_iff_le, decide_true]

set_option linter.unusedSimpArgs false in
/-- Op 1 (`StartEpoch`) as straight-line `SolanaM`. -/
theorem handleStartEpoch_eq (input : Ptr) : handleStartEpoch input = (do
    let (n, cfg, _, progId) ← parseIxOnly input
    SolanaM.require (n >= 10) Err.notEnoughAccountKeys
    let epochAcc     ← AccountView.nextCursor cfg
    let dex          ← AccountView.nextCursor epochAcc
    let mkt          ← AccountView.nextCursor dex
    let rewAuthPda   ← AccountView.nextCursor mkt
    let quoteMint    ← AccountView.nextCursor rewAuthPda
    let dexVault     ← AccountView.nextCursor quoteMint
    let quoteVault   ← AccountView.nextCursor dexVault
    let quoteTokProg ← AccountView.nextCursor quoteVault
    let percProg     ← AccountView.nextCursor quoteTokProg

    requireNonDup cfg
    requireNonDup epochAcc
    requireNonDup dex
    requireNonDup mkt
    requireNonDup rewAuthPda
    requireNonDup quoteMint
    requireNonDup dexVault
    requireNonDup quoteVault
    requireNonDup quoteTokProg
    requireNonDup percProg
    SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable epochAcc) Err.invalidAccountData
    checkRewardCfg cfg progId
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr epochAcc) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.lamports epochAcc) != 0) Err.accountNotRentExempt
    SolanaM.require ((← AccountView.dataLen epochAcc) == EpochOff.size) Err.invalidAccountData
    SolanaM.require ((← loadU32 (AccountView.dataPtr epochAcc) 0) == 0) Err.accountAlreadyInitialized

    let cData := AccountView.dataPtr cfg
    SolanaM.require ((← loadU64 cData RewOff.activeQuote) == 0) RErr.epochActive
    SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg)   (cData + RewOff.percProg))   RErr.progMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)        (cData + RewOff.dex))        RErr.dexMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt)        (cData + RewOff.market))     RErr.mktMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteMint)  (cData + RewOff.quoteMint))  RErr.mintMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteVault) (cData + RewOff.quoteVault)) RErr.vaultMismatch
    LeanSVM.Token2022.checkTokenOr2022ProgWithErr quoteTokProg PErr.invalidTokenProg
    requireKeyEq (AccountView.ownerPtr quoteMint) (AccountView.keyPtr quoteTokProg) PErr.invalidTokenProg
    requireKeyEq (AccountView.ownerPtr quoteVault) (AccountView.keyPtr quoteTokProg) PErr.invalidTokenProg
    SolanaM.require ((← AccountView.dataLen quoteVault) >= 165) RErr.vaultMismatch
    SolanaM.require (← pubkeyEq (AccountView.dataPtr quoteVault + 32) (AccountView.keyPtr rewAuthPda)) RErr.recipientBad
    startEpochPullAndTail cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg) := by
  unfold handleStartEpoch checkRewardCfg requireKeyEq
  simp only [DslEvent.verifiedBody, startAccounts, parseIxOnly, requireNonDup, requireNonDup_nextCursor_comm,
    nextCursor_discard, Dsl.startCursor,
    Dsl.startGuardQ, Dsl.startVaultQ, Dsl.rewardCfgQ,
    run_bind, run_pure, check, same, Key.ptr, size, Query.lamports, writable, signer, tag, word, byte, bind_assoc,
      pure_bind]

set_option linter.unusedSimpArgs false in
/-- Op 3 (`SettleEpoch`) as straight-line `SolanaM`. -/
theorem handleSettleEpoch_eq (input : Ptr) : handleSettleEpoch input = (do
    let (n, cfg, _, progId) ← parseIxOnly input
    SolanaM.require (n >= 6) Err.notEnoughAccountKeys
    let epochAcc      ← AccountView.nextCursor cfg
    let rewAuthPda    ← AccountView.nextCursor epochAcc
    let targetEscrow  ← AccountView.nextCursor rewAuthPda
    let targetMint    ← AccountView.nextCursor targetEscrow
    let targetTokProg ← AccountView.nextCursor targetMint

    requireNonDup cfg
    requireNonDup epochAcc
    requireNonDup rewAuthPda
    requireNonDup targetEscrow
    requireNonDup targetMint
    requireNonDup targetTokProg
    SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable epochAcc) Err.invalidAccountData
    checkRewardCfg cfg progId
    checkEpochAcc epochAcc cfg progId

    let cData := AccountView.dataPtr cfg
    let eData := AccountView.dataPtr epochAcc
    SolanaM.require ((← loadU64 cData RewOff.activeQuote) > 0) RErr.epochClosed
    SolanaM.require (← pubkeyEq (AccountView.keyPtr epochAcc) (cData + RewOff.activeEpochAcc)) RErr.epochMismatch
    SolanaM.require ((← loadU8 eData EpochOff.settled) == 0) RErr.epochClosed
    let curSlot ← getSlot
    let endSlot ← loadU64 eData EpochOff.endSlot
    SolanaM.require (curSlot >= endSlot) RErr.epochNotEnded

    SolanaM.require (← pubkeyEq (AccountView.keyPtr targetEscrow) (cData + RewOff.targetEscrow)) RErr.vaultMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr targetMint) (cData + RewOff.targetMint)) RErr.mintMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr targetTokProg) (cData + RewOff.targetTokProg))
      Err.incorrectProgramId

    let qPot     ← loadU64 eData EpochOff.quotePot
    let virtBids ← loadU64 eData EpochOff.virtBids
    let totBids  ← loadU64 eData EpochOff.totalBids
    let epId     ← loadU64 eData EpochOff.epochId
    let bump     ← loadU8  cData RewOff.pdaBump
    let burnMode ← loadU8  cData RewOff.burnMode

    -- Compute exact `xy = k` uniform batch clearing (`quotePaid + rollover == qPot`)
    let mut quotePaid : UInt64 := 0
    if totBids > 0 then
      let denom ← checkedAdd64 totBids virtBids
      quotePaid ← mulDiv64 qPot totBids denom
      -- Burn ALL `totBids` in ONE single O(1) CPI!
      if burnMode == 0 then
        tokenBurnSigned targetTokProg targetEscrow targetMint rewAuthPda totBids (AccountView.keyPtr cfg) bump
      else
        SolanaM.require (n >= 7) Err.notEnoughAccountKeys
        let burnSinkTok ← AccountView.nextCursor targetTokProg
        requireNonDup burnSinkTok
        SolanaM.require (← pubkeyEq (AccountView.keyPtr burnSinkTok) (cData + RewOff.burnSinkTok)) RErr.sinkMismatch
        SolanaM.require (!(← pubkeyEq (AccountView.keyPtr targetEscrow) (AccountView.keyPtr burnSinkTok)))
          PErr.aliasedAccounts
        let tDec ← loadU8 cData RewOff.targetDecimals
        tokenTransferCheckedSigned targetTokProg targetEscrow targetMint burnSinkTok rewAuthPda totBids tDec
          TAG_REW_AUTH (AccountView.keyPtr cfg) bump

    let rollover ← checkedSub64 qPot quotePaid Err.arithmeticOverflow
    let prevRate ← loadU64 cData RewOff.reserveRateE6
    let nextRate ← nextReserveRateU64 prevRate qPot totBids virtBids

    -- Commit settled epoch + global 3-bucket escrow conservation + monotonic totals
    storeU8  eData EpochOff.settled 1
    storeU64 eData EpochOff.quotePaid quotePaid
    storeU64 cData RewOff.activeQuote 0
    let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) rollover
    let newPend ← checkedAdd64 (← loadU64 cData RewOff.pendingClaims) quotePaid
    -- Lifetime analytics counters saturate: they must never brick `SettleEpoch`.
    let newTotQ := satAdd64 (← loadU64 cData RewOff.totalQuoteSpent) quotePaid
    let newTotB := satAdd64 (← loadU64 cData RewOff.totalTargetBurned) totBids
    storeU64 cData RewOff.rolloverQuote newRoll
    storeU64 cData RewOff.pendingClaims newPend
    storeU64 cData RewOff.totalQuoteSpent newTotQ
    storeU64 cData RewOff.totalTargetBurned newTotB
    storeU64 cData RewOff.reserveRateE6 nextRate
    log64 EVT_SETTLE_EPOCH epId quotePaid totBids nextRate) := by
  unfold handleSettleEpoch settleRun settlePrefix checkRewardCfg checkEpochAcc
  have hIte : ∀ {α β : Type} (c : Prop) [Decidable c] (t e : SolanaM α) (f : α → SolanaM β),
      (ite c t e >>= f) = ite c (t >>= f) (e >>= f) := by
    intros
    split
    · rfl
    · rfl
  have hReq : SolanaM.require true Err.invalidInstructionData = Pure.pure () := rfl
  have hPaidRun : ∀ (qPot totBids virtBids : UInt64),
      (Dsl.settleQuotePaidScalar qPot totBids virtBids).run = (do
        let denom ← checkedAdd64 totBids virtBids
        mulDiv64 qPot totBids denom) := fun _ _ _ => rfl
  simp only [DslEvent.verifiedBody, settleAccounts, parseIxOnly, requireNonDup, requireNonDup_nextCursor_comm,
    nextCursor_discard, hPaidRun, Dsl.settleSinkQ, Dsl.settlePostQ, vec3,
    Dsl.settleOpenQ, DslEvent.slot5_0, DslEvent.slot5_1, DslEvent.slot5_2, DslEvent.slot5_3,
    DslEvent.slot5_4, Dsl.settleArgsQ, Dsl.rewardCfgQ,
    Dsl.epochAccQ, run_bind, run_pure, check, same, Key.ptr, size, Query.lamports, writable, signer, tag, word, byte,
    Scalar.query, Scalar.sub, Query.sub, noClock,
    emitTargets, LeanSVM.Writes.emit, LeanSVM.Writes.put, LeanSVM.Writes.nil, DeclEvent.emit, DeclEvent.of,
    Event.emit, Fin.val_zero, hReq, bind_assoc, pure_bind, hIte, UInt64.zero_le, ge_iff_le, decide_true]

private theorem writeU8_comm_ne (s : SvmState) (a b : UInt64) (v w : UInt8) (h : a ≠ b) :
    (s.writeU8 a v).writeU8 b w = (s.writeU8 b w).writeU8 a v := by
  simp only [SvmState.writeU8, SvmState.mk.injEq, and_true]
  funext x
  by_cases hxa : x = a
  · rw [hxa]
    have hxb : (a == b) = false := beq_eq_false_iff_ne.mpr h
    simp [hxb]
  · by_cases hxb : x = b
    · rw [hxb]
      have hba : (b == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp [hba]
    · simp [beq_eq_false_iff_ne.mpr hxa, beq_eq_false_iff_ne.mpr hxb]

private theorem writeU8_overwrite (s : SvmState) (a : UInt64) (v w : UInt8) :
    (s.writeU8 a v).writeU8 a w = s.writeU8 a w := by
  simp only [SvmState.writeU8, SvmState.mk.injEq, and_true]
  funext x
  by_cases hxa : x = a
  · rw [hxa]
    simp
  · simp [beq_eq_false_iff_ne.mpr hxa]

private theorem u64_add_ne_of_lt (p : UInt64) (i j : UInt64) (h : i ≠ j) : p + i ≠ p + j := by
  intro heq
  apply h
  have h1 := congrArg (fun x => x - p) heq
  have h2 : ∀ a : UInt64, p + a - p = a := fun a => by
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [h2 i, h2 j] at h1
  exact h1

private theorem u64_add_assoc_3 (p d : UInt64) : p + d + 2 + 1 = p + d + 3 := by
  apply UInt64.toBitVec_inj.mp
  exact BitVec.add_assoc _ _ _

private theorem writeU32_comm_off (s : SvmState) (p d1 d2 : UInt64) (v1 v2 : UInt32)
    (h : ∀ i j : Nat, i < 4 → j < 4 → d1 + UInt64.ofNat i ≠ d2 + UInt64.ofNat j) :
    (s.writeU32 (p + d1) v1).writeU32 (p + d2) v2 =
      (s.writeU32 (p + d2) v2).writeU32 (p + d1) v1 := by
  simp only [SvmState.writeU32, SvmState.writeU16]
  have hne : ∀ i j : UInt64, i.toNat < 4 → j.toNat < 4 → p + d1 + i ≠ p + d2 + j := by
    intro i j hi hj
    have ha : ∀ a b : UInt64, p + a + b = p + (a + b) := fun a b => by
      apply UInt64.toBitVec_inj.mp
      exact BitVec.add_assoc _ _ _
    rw [ha, ha]
    exact u64_add_ne_of_lt p _ _ (by
      have hi' : i = UInt64.ofNat i.toNat := by simp
      have hj' : j = UInt64.ofNat j.toNat := by simp
      rw [hi', hj']
      exact h i.toNat j.toNat hi hj)
  have h00 : p + d1 ≠ p + d2 := by simpa using hne 0 0 (by decide) (by decide)
  have h01 : p + d1 ≠ p + d2 + 1 := by simpa using hne 0 1 (by decide) (by decide)
  have h02 : p + d1 ≠ p + d2 + 2 := by simpa using hne 0 2 (by decide) (by decide)
  have h03 : p + d1 ≠ p + d2 + 2 + 1 := by
    rw [u64_add_assoc_3]
    simpa using hne 0 3 (by decide) (by decide)
  have h10 : p + d1 + 1 ≠ p + d2 := by simpa using hne 1 0 (by decide) (by decide)
  have h11 : p + d1 + 1 ≠ p + d2 + 1 := hne 1 1 (by decide) (by decide)
  have h12 : p + d1 + 1 ≠ p + d2 + 2 := hne 1 2 (by decide) (by decide)
  have h13 : p + d1 + 1 ≠ p + d2 + 2 + 1 := by
    rw [u64_add_assoc_3]
    exact hne 1 3 (by decide) (by decide)
  have h20 : p + d1 + 2 ≠ p + d2 := by simpa using hne 2 0 (by decide) (by decide)
  have h21 : p + d1 + 2 ≠ p + d2 + 1 := hne 2 1 (by decide) (by decide)
  have h22 : p + d1 + 2 ≠ p + d2 + 2 := hne 2 2 (by decide) (by decide)
  have h23 : p + d1 + 2 ≠ p + d2 + 2 + 1 := by
    rw [u64_add_assoc_3]
    exact hne 2 3 (by decide) (by decide)
  have h30 : p + d1 + 2 + 1 ≠ p + d2 := by
    rw [u64_add_assoc_3]
    simpa using hne 3 0 (by decide) (by decide)
  have h31 : p + d1 + 2 + 1 ≠ p + d2 + 1 := by
    rw [u64_add_assoc_3]
    exact hne 3 1 (by decide) (by decide)
  have h32 : p + d1 + 2 + 1 ≠ p + d2 + 2 := by
    rw [u64_add_assoc_3]
    exact hne 3 2 (by decide) (by decide)
  have h33 : p + d1 + 2 + 1 ≠ p + d2 + 2 + 1 := by
    rw [u64_add_assoc_3, u64_add_assoc_3]
    exact hne 3 3 (by decide) (by decide)
  rw [writeU8_comm_ne _ _ _ _ _ h30, writeU8_comm_ne _ _ _ _ _ h20,
      writeU8_comm_ne _ _ _ _ _ h10, writeU8_comm_ne _ _ _ _ _ h00,
      writeU8_comm_ne _ _ _ _ _ h31, writeU8_comm_ne _ _ _ _ _ h21,
      writeU8_comm_ne _ _ _ _ _ h11, writeU8_comm_ne _ _ _ _ _ h01,
      writeU8_comm_ne _ _ _ _ _ h32, writeU8_comm_ne _ _ _ _ _ h22,
      writeU8_comm_ne _ _ _ _ _ h12, writeU8_comm_ne _ _ _ _ _ h02,
      writeU8_comm_ne _ _ _ _ _ h33, writeU8_comm_ne _ _ _ _ _ h23,
      writeU8_comm_ne _ _ _ _ _ h13, writeU8_comm_ne _ _ _ _ _ h03]

private theorem writeU64_comm_zero_off (s : SvmState) (p d : UInt64) (v1 v2 : UInt64)
    (hlo : 8 ≤ d.toNat) (hhi : d.toNat + 8 < 2 ^ 64) :
    (s.writeU64 p v1).writeU64 (p + d) v2 = (s.writeU64 (p + d) v2).writeU64 p v1 := by
  have hp0 : p = p + 0 := by
    apply UInt64.toBitVec_inj.mp
    exact (BitVec.add_zero _).symm
  have hp4 : p + d + 4 = p + (d + 4) := by
    apply UInt64.toBitVec_inj.mp
    exact BitVec.add_assoc _ _ _
  have hd4 : (d + 4).toNat = d.toNat + 4 := by
    rw [UInt64.toNat_add]
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have hsz : UInt64.size = 2 ^ 64 := rfl
    rw [h4]
    exact Nat.mod_eq_of_lt (by omega)
  have hdAux : ∀ (a b : UInt64), a.toNat ≤ 4 → 8 ≤ b.toNat → b.toNat + 4 < 2 ^ 64 →
      ∀ i j : Nat, i < 4 → j < 4 → a + UInt64.ofNat i ≠ b + UInt64.ofNat j := by
    intro a b ha hb1 hb2 i j hi hj heq
    have hnat := congrArg UInt64.toNat heq
    rw [UInt64.toNat_add, UInt64.toNat_add] at hnat
    have hi' : (UInt64.ofNat i).toNat = i := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    have hj' : (UInt64.ofNat j).toNat = j := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    rw [hi', hj'] at hnat
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    omega
  simp only [SvmState.writeU64]
  rw [hp4]
  have hp0' : s.writeU32 p v1.toUInt32 = s.writeU32 (p + 0) v1.toUInt32 := by rw [← hp0]
  rw [hp0']
  rw [writeU32_comm_off _ p 4 d _ _ (hdAux 4 d (by decide) hlo (by omega)),
      writeU32_comm_off _ p 0 d _ _ (hdAux 0 d (by decide) hlo (by omega)),
      writeU32_comm_off _ p 4 (d + 4) _ _ (hdAux 4 (d + 4) (by decide) (by omega) (by omega)),
      writeU32_comm_off _ p 0 (d + 4) _ _ (hdAux 0 (d + 4) (by decide) (by omega) (by omega)),
      ← hp0]

private theorem writeU64_zero_writeU32 (s : SvmState) (p : UInt64) (u : UInt32) :
    (s.writeU64 p 0).writeU32 p u = s.writeU64 p u.toUInt64 := by
  have hp0 : p = p + 0 := by
    apply UInt64.toBitVec_inj.mp
    exact (BitVec.add_zero _).symm
  have hu32 : u.toUInt64.toUInt32 = u := by
    apply UInt32.toNat_inj.mp
    simp
  have huHi : (u.toUInt64 >>> 32).toUInt32 = 0 := by
    apply UInt32.toNat_inj.mp
    have hlt : u.toNat < 2 ^ 32 := u.toNat_lt
    have hsh : (u.toUInt64 >>> 32).toNat = u.toNat / 2 ^ 32 := by
      rw [UInt64.toNat_shiftRight]
      simp [Nat.shiftRight_eq_div_pow]
    have h0 : (u.toUInt64 >>> 32).toNat = 0 := by
      rw [hsh]
      exact Nat.div_eq_of_lt hlt
    simp [h0]
  have hcomm : ∀ (t : SvmState) (v : UInt32),
      (t.writeU32 (p + 4) 0).writeU32 p v = (t.writeU32 p v).writeU32 (p + 4) 0 := by
    intro t v
    have h1 : (t.writeU32 (p + 4) 0).writeU32 p v = (t.writeU32 (p + 4) 0).writeU32 (p + 0) v := by
      rw [← hp0]
    rw [h1, writeU32_comm_off t p 4 0 0 v (by
      intro i j hi hj heq
      have hnat := congrArg UInt64.toNat heq
      rw [UInt64.toNat_add, UInt64.toNat_add] at hnat
      have hi' : (UInt64.ofNat i).toNat = i := by
        rw [UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      have hj' : (UInt64.ofNat j).toNat = j := by
        rw [UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      have h4 : (4 : UInt64).toNat = 4 := rfl
      have h0 : (0 : UInt64).toNat = 0 := rfl
      rw [hi', hj', h4, h0] at hnat
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
      omega), ← hp0]
  have hovw : ∀ (t : SvmState) (v1 v2 : UInt32),
      (t.writeU32 p v1).writeU32 p v2 = t.writeU32 p v2 := by
    intro t v1 v2
    simp only [SvmState.writeU32, SvmState.writeU16]
    have hA : p + 2 + 1 = p + 3 := by
      apply UInt64.toBitVec_inj.mp
      exact BitVec.add_assoc _ _ _
    have h01 : p ≠ p + 1 := by simp
    have h02 : p ≠ p + 2 := by simp
    have h03 : p ≠ p + 2 + 1 := by
      rw [hA]
      simp
    have h12 : p + 1 ≠ p + 2 := u64_add_ne_of_lt p 1 2 (by decide)
    have h13 : p + 1 ≠ p + 2 + 1 := by
      rw [hA]
      exact u64_add_ne_of_lt p 1 3 (by decide)
    have h23 : p + 2 ≠ p + 2 + 1 := by
      rw [hA]
      exact u64_add_ne_of_lt p 2 3 (by decide)
    rw [writeU8_comm_ne _ _ _ _ _ h03.symm, writeU8_comm_ne _ _ _ _ _ h02.symm,
        writeU8_comm_ne _ _ _ _ _ h01.symm, writeU8_overwrite,
        writeU8_comm_ne _ _ _ _ _ h13.symm, writeU8_comm_ne _ _ _ _ _ h12.symm,
        writeU8_overwrite,
        writeU8_comm_ne _ _ _ _ _ h23.symm, writeU8_overwrite, writeU8_overwrite]
  have h0lo : (0 : UInt64).toUInt32 = 0 := rfl
  have h0hi : ((0 : UInt64) >>> 32).toUInt32 = 0 := rfl
  simp only [SvmState.writeU64, hu32, huHi, h0lo, h0hi]
  rw [hcomm, hovw]

private theorem zeroWords_step (p off n : UInt64) (h : (n == 0) = false) :
    zeroWords p off n = (do
      storeU64 p off 0
      zeroWords p (off + 8) (n - 1)) := by
  rw [zeroWords.eq_def]
  simp [h]

private theorem zeroWords_zero (p off : UInt64) : zeroWords p off 0 = Pure.pure () := by
  rw [zeroWords.eq_def]
  rfl

private theorem zeroFillWrites_eq_zeroWords (p off : UInt64) (n : Nat) (h : n < 2 ^ 64)
    (done : LeanSVM.Writes) :
    (LeanSVM.Svm.DeclExt.zeroFillWrites off n done).emit p (Pure.pure ()) =
      (do zeroWords p off (UInt64.ofNat n)
          done.emit p (Pure.pure ())) := by
  induction n generalizing off with
  | zero =>
    have h0 : UInt64.ofNat 0 = 0 := rfl
    rw [h0, zeroWords_zero]
    simp only [LeanSVM.Svm.DeclExt.zeroFillWrites, pure_bind]
  | succ k ih =>
    have hne : (UInt64.ofNat (k + 1) == 0) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      have hnat := congrArg UInt64.toNat heq
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h] at hnat
      simp at hnat
    have hsub : UInt64.ofNat (k + 1) - 1 = UInt64.ofNat k := by
      apply UInt64.toNat_inj.mp
      have hk1 : (UInt64.ofNat (k + 1)).toNat = k + 1 := by
        rw [UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt h
      have hk : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hk1, hk, h1]
      omega
    rw [zeroWords_step p off (UInt64.ofNat (k + 1)) hne, hsub]
    simp only [LeanSVM.Svm.DeclExt.zeroFillWrites, LeanSVM.Writes.put, bind_assoc]
    rw [ih (off + 8) (by omega)]

private theorem zeroWords_comm_writeU64_zero (p off : UInt64) (n : Nat)
    (hlo : 8 ≤ off.toNat) (hhi : off.toNat + 8 * n < 2 ^ 64) (s : SvmState) :
    (do zeroWords p off (UInt64.ofNat n)
        storeU64 p 0 0) s =
      zeroWords p off (UInt64.ofNat n) (s.writeU64 p 0) := by
  induction n generalizing off s with
  | zero =>
    have h0 : UInt64.ofNat 0 = 0 := rfl
    rw [h0, zeroWords_zero]
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, storeU64, rawStoreU64, UInt64.add_zero]
  | succ k ih =>
    have hlt : k + 1 < 2 ^ 64 := by omega
    have hne : (UInt64.ofNat (k + 1) == 0) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      have hnat := congrArg UInt64.toNat heq
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] at hnat
      simp at hnat
    have hsub : UInt64.ofNat (k + 1) - 1 = UInt64.ofNat k := by
      apply UInt64.toNat_inj.mp
      have hk1 : (UInt64.ofNat (k + 1)).toNat = k + 1 := by
        rw [UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt hlt
      have hk : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hk1, hk, h1]
      omega
    have hoff8 : (off + 8).toNat = off.toNat + 8 := by
      rw [UInt64.toNat_add]
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [h8]
      exact Nat.mod_eq_of_lt (by omega)
    rw [zeroWords_step p off (UInt64.ofNat (k + 1)) hne, hsub]
    have hih := ih (off + 8) (by omega) (by omega) (s.writeU64 (p + off) 0)
    simp only [Bind.bind, SolanaM.bind, storeU64, rawStoreU64] at hih ⊢
    rw [hih, writeU64_comm_zero_off s p off 0 0 hlo (by omega)]

theorem claimCloseWrites_eq (p : Ptr) :
    Dsl.claimCloseWrites.emit p (Pure.pure ()) =
      (do zeroWords p 0 (BidOff.size >>> 3)
          storeU32 p BidOff.magic MAGIC_CLOSED) := by
  funext s
  have h15 : (BidOff.size >>> 3) = 15 := rfl
  rw [h15]
  unfold Dsl.claimCloseWrites
  rw [zeroFillWrites_eq_zeroWords p 8 14 (by decide)]
  rw [zeroWords_step p 0 15 (by decide)]
  have h08 : (0 : UInt64) + 8 = 8 := rfl
  have h14 : (15 : UInt64) - 1 = UInt64.ofNat 14 := rfl
  rw [h08, h14]
  simp only [LeanSVM.Writes.put, LeanSVM.Writes.nil, BidOff.magic,
    storeU64, storeU32, rawStoreU64, rawStoreU32, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
    UInt64.add_zero]
  have hcomm := zeroWords_comm_writeU64_zero p 8 14 (by decide) (by decide) s
  simp only [Bind.bind, SolanaM.bind, storeU64, rawStoreU64, UInt64.add_zero] at hcomm
  rw [← hcomm]
  cases hzw : zeroWords p 8 (UInt64.ofNat 14) s with
  | ok u t =>
    simp only [writeU64_zero_writeU32]
  | err e t => rfl

theorem claimCloseData_eq (r : AccountView) :
    claimCloseData r =
      (do zeroWords (AccountView.dataPtr r) 0 (BidOff.size >>> 3)
          storeU32 (AccountView.dataPtr r) BidOff.magic MAGIC_CLOSED) :=
  (DslEvent.verifiedBody_eq _ _).trans (claimCloseWrites_eq (AccountView.dataPtr r))

private theorem ite_bind_sol {α β : Type} (c : Prop) [Decidable c] (t e : SolanaM α)
    (f : α → SolanaM β) : (ite c t e >>= f) = ite c (t >>= f) (e >>= f) := by
  split
  · rfl
  · rfl

set_option linter.unusedSimpArgs false in
private theorem claimRun_eq
    (cfg epochAcc bidReceipt bidder rewAuthPda quoteVault bidderQuoteTok quoteMint quoteTokProg : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) :
    claimRun cfg epochAcc bidReceipt bidder rewAuthPda quoteVault bidderQuoteTok quoteMint quoteTokProg
      (Query.Cursor.fixed (DslSpecN.slot8 cfg epochAcc bidReceipt bidder quoteVault bidderQuoteTok
        quoteMint quoteTokProg) ix progId) =
    (do
      SolanaM.require (← AccountView.isSigner bidder) Err.missingRequiredSignature
      SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable epochAcc) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable bidReceipt) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable bidder) Err.invalidAccountData
      SolanaM.require (!(← pubkeyEq (AccountView.keyPtr bidReceipt) (AccountView.keyPtr bidder))) PErr.aliasedAccounts
      checkRewardCfg cfg progId
      checkEpochAcc epochAcc cfg progId
      let cData := AccountView.dataPtr cfg
      let eData := AccountView.dataPtr epochAcc
      let rData := AccountView.dataPtr bidReceipt
      SolanaM.require ((← loadU8 eData EpochOff.settled) == 1) RErr.epochNotEnded
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr bidReceipt) progId) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen bidReceipt) == BidOff.size) Err.invalidAccountData
      SolanaM.require ((← loadU32 rData BidOff.magic) == MAGIC_BID) PErr.invalidMagic
      SolanaM.require (← pubkeyEq (rData + BidOff.cfg) (AccountView.keyPtr cfg)) RErr.epochMismatch
      SolanaM.require (← pubkeyEq (rData + BidOff.epochAcc) (AccountView.keyPtr epochAcc)) RErr.epochMismatch
      SolanaM.require (← pubkeyEq (rData + BidOff.bidder) (AccountView.keyPtr bidder)) PErr.unauthorized
      let epId ← loadU64 eData EpochOff.epochId
      SolanaM.require ((← loadU64 rData BidOff.epochId) == epId) RErr.epochMismatch
      SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteVault) (cData + RewOff.quoteVault)) RErr.vaultMismatch
      SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteMint) (cData + RewOff.quoteMint)) RErr.mintMismatch
      SolanaM.require (!(← pubkeyEq (AccountView.keyPtr quoteVault) (AccountView.keyPtr bidderQuoteTok)))
        PErr.aliasedAccounts
      LeanSVM.Token2022.checkTokenOr2022ProgWithErr quoteTokProg PErr.invalidTokenProg
      requireKeyEq (AccountView.ownerPtr quoteMint) (AccountView.keyPtr quoteTokProg) PErr.invalidTokenProg
      requireKeyEq (AccountView.ownerPtr quoteVault) (AccountView.keyPtr quoteTokProg) PErr.invalidTokenProg
      let qPot     ← loadU64 eData EpochOff.quotePot
      let virtBids ← loadU64 eData EpochOff.virtBids
      let totBids  ← loadU64 eData EpochOff.totalBids
      let bidAmt   ← loadU64 rData BidOff.amount
      let mut payout : UInt64 := 0
      if bidAmt > 0 && totBids > 0 then
        let denom ← checkedAdd64 totBids virtBids
        payout ← mulDiv64 qPot bidAmt denom
      zeroWords rData 0 (BidOff.size >>> 3)
      storeU32 rData BidOff.magic MAGIC_CLOSED
      let recLam ← AccountView.lamports bidReceipt
      let bidLam ← AccountView.lamports bidder
      AccountView.setLamports bidder (← checkedAdd64 bidLam recLam)
      AccountView.setLamports bidReceipt 0
      let newClaimedBids ← checkedAdd64 (← loadU64 eData EpochOff.claimedBids) bidAmt
      SolanaM.require (newClaimedBids <= totBids) Err.arithmeticOverflow
      storeU64 eData EpochOff.claimedBids newClaimedBids
      if payout > 0 then
        let newClaimed ← checkedAdd64 (← loadU64 eData EpochOff.claimedQuote) payout
        let quotePaid  ← loadU64 eData EpochOff.quotePaid
        SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
        storeU64 eData EpochOff.claimedQuote newClaimed
        let newPend ← checkedSub64 (← loadU64 cData RewOff.pendingClaims) payout Err.arithmeticOverflow
        storeU64 cData RewOff.pendingClaims newPend
      if totBids > 0 && newClaimedBids == totBids then
        let curClaimedQ ← loadU64 eData EpochOff.claimedQuote
        let quotePaid   ← loadU64 eData EpochOff.quotePaid
        let dust        ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
        if dust > 0 then
          let newPend ← checkedSub64 (← loadU64 cData RewOff.pendingClaims) dust Err.arithmeticOverflow
          let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) dust
          storeU64 cData RewOff.pendingClaims newPend
          storeU64 cData RewOff.rolloverQuote newRoll
          storeU64 eData EpochOff.claimedQuote quotePaid
      if payout > 0 then
        let qDec ← loadU8 cData RewOff.quoteDecimals
        let bump ← loadU8 cData RewOff.pdaBump
        tokenTransferCheckedSigned quoteTokProg quoteVault quoteMint bidderQuoteTok rewAuthPda payout qDec
          TAG_REW_AUTH (AccountView.keyPtr cfg) bump
      log64 EVT_CLAIM_QUOTE epId bidAmt payout (← loadU64 eData EpochOff.claimedQuote)) := by
  unfold claimRun claimPrefix checkRewardCfg checkEpochAcc requireKeyEq
  have hReq : SolanaM.require true Err.invalidInstructionData = Pure.pure () := rfl
  have hPayoutRun : ∀ (a : Dsl.ClaimArgs),
      (Dsl.claimPayoutScalar a).run = (do
        let denom ← checkedAdd64 a.totBids a.virtBids
        mulDiv64 a.qPot a.bidAmt denom) := fun _ => rfl
  simp only [DslEvent.verifiedBody, claimCloseData_eq, hPayoutRun,
    Dsl.claimGuardQ, Dsl.claimArgsQ, Dsl.claimBidsQ,
    Dsl.claimQuoteStage, Dsl.claimPendStage, Dsl.claimDustQ, Dsl.claimDustCommit, Dsl.claimCpiMetaQ,
    Dsl.claimCommit, DslSpecN.slot8_0, DslSpecN.slot8_1, DslSpecN.slot8_2, DslSpecN.slot8_3,
    DslSpecN.slot8_4, DslSpecN.slot8_5, DslSpecN.slot8_6, DslSpecN.slot8_7, Dsl.rewardCfgQ,
    Dsl.epochAccQ, run_bind, run_pure, check, same, Key.ptr, size, Query.lamports, writable, signer, tag, word, byte,
    Scalar.query, Scalar.add, Scalar.sub, Query.add, Query.sub, noClock,
    emitTargets, LeanSVM.Writes.emit, LeanSVM.Writes.put, LeanSVM.Writes.nil, DeclEvent.emit,
    DeclEvent.of, Event.emit, Fin.val_zero, Fin.val_succ, Fin.succ_zero_eq_one,
    hReq, bind_assoc, pure_bind, UInt64.zero_le, ge_iff_le, decide_true]
  simp only [ite_bind_sol, bind_assoc, pure_bind]

set_option linter.unusedSimpArgs false in
/-- Op 4 (`ClaimQuote`) as straight-line `SolanaM`. -/
theorem handleClaimQuote_eq (input : Ptr) : handleClaimQuote input = (do
    let (n, cfg, _, progId) ← parseIxOnly input
    SolanaM.require (n >= 9) Err.notEnoughAccountKeys
    let epochAcc       ← AccountView.nextCursor cfg
    let bidReceipt     ← AccountView.nextCursor epochAcc
    let bidder         ← AccountView.nextCursor bidReceipt
    let rewAuthPda     ← AccountView.nextCursor bidder
    let quoteVault     ← AccountView.nextCursor rewAuthPda
    let bidderQuoteTok ← AccountView.nextCursor quoteVault
    let quoteMint      ← AccountView.nextCursor bidderQuoteTok
    let quoteTokProg   ← AccountView.nextCursor quoteMint

    requireNonDup cfg
    requireNonDup epochAcc
    requireNonDup bidReceipt
    requireNonDup bidder
    requireNonDup rewAuthPda
    requireNonDup quoteVault
    requireNonDup bidderQuoteTok
    requireNonDup quoteMint
    requireNonDup quoteTokProg
    SolanaM.require (← AccountView.isSigner bidder) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable epochAcc) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable bidReceipt) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable bidder) Err.invalidAccountData
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr bidReceipt) (AccountView.keyPtr bidder))) PErr.aliasedAccounts
    checkRewardCfg cfg progId
    checkEpochAcc epochAcc cfg progId

    let cData := AccountView.dataPtr cfg
    let eData := AccountView.dataPtr epochAcc
    let rData := AccountView.dataPtr bidReceipt
    SolanaM.require ((← loadU8 eData EpochOff.settled) == 1) RErr.epochNotEnded

    SolanaM.require (← pubkeyEq (AccountView.ownerPtr bidReceipt) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen bidReceipt) == BidOff.size) Err.invalidAccountData
    SolanaM.require ((← loadU32 rData BidOff.magic) == MAGIC_BID) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (rData + BidOff.cfg) (AccountView.keyPtr cfg)) RErr.epochMismatch
    SolanaM.require (← pubkeyEq (rData + BidOff.epochAcc) (AccountView.keyPtr epochAcc)) RErr.epochMismatch
    SolanaM.require (← pubkeyEq (rData + BidOff.bidder) (AccountView.keyPtr bidder)) PErr.unauthorized
    let epId ← loadU64 eData EpochOff.epochId
    SolanaM.require ((← loadU64 rData BidOff.epochId) == epId) RErr.epochMismatch

    SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteVault) (cData + RewOff.quoteVault)) RErr.vaultMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr quoteMint) (cData + RewOff.quoteMint)) RErr.mintMismatch
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr quoteVault) (AccountView.keyPtr bidderQuoteTok)))
      PErr.aliasedAccounts
    LeanSVM.Token2022.checkTokenOr2022ProgWithErr quoteTokProg PErr.invalidTokenProg
    requireKeyEq (AccountView.ownerPtr quoteMint) (AccountView.keyPtr quoteTokProg) PErr.invalidTokenProg
    requireKeyEq (AccountView.ownerPtr quoteVault) (AccountView.keyPtr quoteTokProg) PErr.invalidTokenProg

    let qPot     ← loadU64 eData EpochOff.quotePot
    let virtBids ← loadU64 eData EpochOff.virtBids
    let totBids  ← loadU64 eData EpochOff.totalBids
    let bidAmt   ← loadU64 rData BidOff.amount

    -- Compute exact uniform `xy = k` payout: `floor(Q_e * b_i / (B_e + B_virt))`
    let mut payout : UInt64 := 0
    if bidAmt > 0 && totBids > 0 then
      let denom ← checkedAdd64 totBids virtBids
      payout ← mulDiv64 qPot bidAmt denom

    -- Checks-Effects-Interactions: permanently close `bidReceipt` (`zeroWords` + `MAGIC_CLOSED`),
    -- refund 100% of rent lamports to `bidder`, update `claimedBids` / `claimedQuote` /
    -- `pendingClaims`, and sweep any final-receipt rounding dust to `rolloverQuote` BEFORE SPL CPI!
    zeroWords rData 0 (BidOff.size >>> 3)
    storeU32 rData BidOff.magic MAGIC_CLOSED
    let recLam ← AccountView.lamports bidReceipt
    let bidLam ← AccountView.lamports bidder
    AccountView.setLamports bidder (← checkedAdd64 bidLam recLam)
    AccountView.setLamports bidReceipt 0
    let newClaimedBids ← checkedAdd64 (← loadU64 eData EpochOff.claimedBids) bidAmt
    SolanaM.require (newClaimedBids <= totBids) Err.arithmeticOverflow
    storeU64 eData EpochOff.claimedBids newClaimedBids
    if payout > 0 then
      let newClaimed ← checkedAdd64 (← loadU64 eData EpochOff.claimedQuote) payout
      let quotePaid  ← loadU64 eData EpochOff.quotePaid
      SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
      storeU64 eData EpochOff.claimedQuote newClaimed
      let newPend ← checkedSub64 (← loadU64 cData RewOff.pendingClaims) payout Err.arithmeticOverflow
      storeU64 cData RewOff.pendingClaims newPend
    if totBids > 0 && newClaimedBids == totBids then
      let curClaimedQ ← loadU64 eData EpochOff.claimedQuote
      let quotePaid   ← loadU64 eData EpochOff.quotePaid
      let dust        ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
      if dust > 0 then
        let newPend ← checkedSub64 (← loadU64 cData RewOff.pendingClaims) dust Err.arithmeticOverflow
        let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) dust
        storeU64 cData RewOff.pendingClaims newPend
        storeU64 cData RewOff.rolloverQuote newRoll
        storeU64 eData EpochOff.claimedQuote quotePaid
    if payout > 0 then
      let qDec ← loadU8 cData RewOff.quoteDecimals
      let bump ← loadU8 cData RewOff.pdaBump
      tokenTransferCheckedSigned quoteTokProg quoteVault quoteMint bidderQuoteTok rewAuthPda payout qDec
        TAG_REW_AUTH (AccountView.keyPtr cfg) bump

    log64 EVT_CLAIM_QUOTE epId bidAmt payout (← loadU64 eData EpochOff.claimedQuote)) := by
  unfold handleClaimQuote
  simp only [claimRun_eq, DslEvent.verifiedBody, claimAccounts, parseIxOnly, requireNonDup,
    requireNonDup_nextCursor_comm, nextCursor_discard, bind_assoc, pure_bind]

set_option linter.unusedSimpArgs false in
/-- Op 2 (`SubmitBid`) as straight-line `SolanaM`. -/
theorem handleSubmitBid_eq (input : Ptr) : handleSubmitBid input = (do
    let (n, cfg, ix, progId) ← parseIxOnly input
    SolanaM.require (n >= 8 && ix.len >= 9) Err.invalidInstructionData
    let epochAcc        ← AccountView.nextCursor cfg
    let bidReceipt      ← AccountView.nextCursor epochAcc
    let bidder          ← AccountView.nextCursor bidReceipt
    let bidderTargetTok ← AccountView.nextCursor bidder
    let targetEscrow    ← AccountView.nextCursor bidderTargetTok
    let targetMint      ← AccountView.nextCursor targetEscrow
    let targetTokProg   ← AccountView.nextCursor targetMint

    requireNonDup cfg
    requireNonDup epochAcc
    requireNonDup bidReceipt
    requireNonDup bidder
    requireNonDup bidderTargetTok
    requireNonDup targetEscrow
    requireNonDup targetMint
    requireNonDup targetTokProg
    SolanaM.require (← AccountView.isSigner bidder) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable epochAcc) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable bidReceipt) Err.invalidAccountData
    checkRewardCfg cfg progId
    checkEpochAcc epochAcc cfg progId

    let cData := AccountView.dataPtr cfg
    let eData := AccountView.dataPtr epochAcc
    SolanaM.require ((← loadU64 cData RewOff.activeQuote) > 0) RErr.epochClosed
    SolanaM.require (← pubkeyEq (AccountView.keyPtr epochAcc) (cData + RewOff.activeEpochAcc)) RErr.epochMismatch
    SolanaM.require ((← loadU8 eData EpochOff.settled) == 0) RErr.epochClosed
    let curSlot ← getSlot
    let endSlot ← loadU64 eData EpochOff.endSlot
    SolanaM.require (curSlot < endSlot) RErr.epochClosed

    SolanaM.require (← pubkeyEq (AccountView.keyPtr targetEscrow) (cData + RewOff.targetEscrow)) RErr.vaultMismatch
    SolanaM.require ((← AccountView.dataLen targetEscrow) >= 165) RErr.vaultMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr targetMint) (cData + RewOff.targetMint)) RErr.mintMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr targetTokProg) (cData + RewOff.targetTokProg))
      Err.incorrectProgramId
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr bidderTargetTok) (AccountView.keyPtr targetEscrow)))
      PErr.aliasedAccounts

    let amount ← loadU64 ix.ptr 1
    SolanaM.require (amount > 0) PErr.invalidParams

    -- Validate or fresh-initialize `BidReceipt` (zero-init on first use!)
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr bidReceipt) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.lamports bidReceipt) != 0) Err.accountNotRentExempt
    SolanaM.require ((← AccountView.dataLen bidReceipt) == BidOff.size) Err.invalidAccountData
    let rData := AccountView.dataPtr bidReceipt
    let epId ← loadU64 eData EpochOff.epochId
    let rMagic ← loadU32 rData BidOff.magic
    if rMagic == 0 then
      SolanaM.require (← AccountView.isSigner bidReceipt) Err.missingRequiredSignature
      zeroWords rData 0 (BidOff.size >>> 3)
      storeU32 rData BidOff.magic MAGIC_BID
      pubkeyCopy (rData + BidOff.cfg) (AccountView.keyPtr cfg)
      pubkeyCopy (rData + BidOff.epochAcc) (AccountView.keyPtr epochAcc)
      pubkeyCopy (rData + BidOff.bidder) (AccountView.keyPtr bidder)
      storeU64 rData BidOff.epochId epId
    else
      SolanaM.require (rMagic == MAGIC_BID) PErr.invalidMagic
      SolanaM.require (← pubkeyEq (rData + BidOff.cfg) (AccountView.keyPtr cfg)) RErr.epochMismatch
      SolanaM.require (← pubkeyEq (rData + BidOff.epochAcc) (AccountView.keyPtr epochAcc)) RErr.epochMismatch
      SolanaM.require (← pubkeyEq (rData + BidOff.bidder) (AccountView.keyPtr bidder)) PErr.unauthorized
      SolanaM.require ((← loadU64 rData BidOff.epochId) == epId) RErr.epochMismatch

    -- Transfer irrevocable target tokens into `targetEscrow` and credit EXACT received delta (Gap R6!)
    let preBal ← loadU64 (AccountView.dataPtr targetEscrow) 64
    let tDec ← loadU8 cData RewOff.targetDecimals
    tokenTransferChecked targetTokProg bidderTargetTok targetMint targetEscrow bidder amount tDec
    let postBal ← loadU64 (AccountView.dataPtr targetEscrow) 64
    let received ← checkedSub64 postBal preBal Err.arithmeticOverflow
    SolanaM.require (received > 0) PErr.invalidParams

    -- Check `totalBids + received + virtBids` never overflows `UInt64`!
    let newTotBids ← checkedAdd64 (← loadU64 eData EpochOff.totalBids) received
    let virtBids ← loadU64 eData EpochOff.virtBids
    let _ ← checkedAdd64 newTotBids virtBids
    let newRecAmt ← checkedAdd64 (← loadU64 rData BidOff.amount) received

    storeU64 eData EpochOff.totalBids newTotBids
    storeU64 rData BidOff.amount newRecAmt
    log64 EVT_SUBMIT_BID epId received newRecAmt newTotBids) := by
  unfold handleSubmitBid submitBidRun submitBidPrefix checkRewardCfg checkEpochAcc
  have hReq : SolanaM.require true Err.invalidInstructionData = Pure.pure () := rfl
  have hIte : ∀ {α β : Type} (c : Prop) [Decidable c] (t e : SolanaM α) (f : α → SolanaM β),
      (ite c t e >>= f) = ite c (t >>= f) (e >>= f) := by
    intros
    split
    · rfl
    · rfl
  simp only [DslEvent.verifiedBody, bidAccounts, parseIxOnly, requireNonDup, requireNonDup_nextCursor_comm,
    nextCursor_discard,
    Dsl.bidOpenQ, DslSpecN.slot8_0, DslSpecN.slot8_1, DslSpecN.slot8_2, DslSpecN.slot8_3,
    DslSpecN.slot8_4, DslSpecN.slot8_5, DslSpecN.slot8_6, DslSpecN.slot8_7, Dsl.bidArgsQ, Dsl.bidReceiptQ,
    Dsl.bidReceiptSignerQ, Dsl.bidPreTransferQ,
    Dsl.rewardCfgQ, Dsl.epochAccQ, run_bind, run_pure, check, same, Key.ptr, size, Query.lamports, writable, signer,
      tag, word,
    byte, arg, noClock, emitTargets, LeanSVM.Writes.emit, LeanSVM.Writes.put, LeanSVM.Writes.nil, DeclEvent.emit,
    DeclEvent.of, Event.emit, Fin.val_zero, Fin.val_succ, Fin.succ_zero_eq_one, Fin.val_one,
    hReq, bind_assoc, pure_bind, hIte,
    UInt64.zero_le, ge_iff_le, decide_true]

/-- The code Op 2 runs is the declarative `Dsl.submitBidCommit` stage. -/
theorem submitBidRun_eq_stage
    (cfg epochAcc bidReceipt bidder bidderTargetTok targetEscrow targetMint targetTokProg : AccountView)
    (cur : Query.Cursor Dsl.BidSlot) :
    submitBidRun cfg epochAcc bidReceipt bidder bidderTargetTok targetEscrow targetMint targetTokProg cur =
      (Dsl.submitBidCommit (submitBidPrefix cfg epochAcc bidReceipt bidder bidderTargetTok targetEscrow
        targetMint targetTokProg)).run noClock cur :=
  DslEvent.verifiedBody_eq _ _

/-- The code Op 3 runs is the declarative `Dsl.settleCommit` stage. -/
theorem settleRun_eq_stage
    (n : UInt64) (cfg epochAcc rewAuthPda targetEscrow targetMint targetTokProg : AccountView)
    (cur : Query.Cursor Dsl.SettleSlot) :
    settleRun n cfg epochAcc rewAuthPda targetEscrow targetMint targetTokProg cur =
      (Dsl.settleCommit
        (settlePrefix n cfg epochAcc rewAuthPda targetEscrow targetMint targetTokProg)).run noClock cur :=
  DslEvent.verifiedBody_eq _ _

/-- The code Op 4 runs is the declarative `Dsl.claimCommit` stage. -/
theorem claimRun_eq_stage
    (cfg epochAcc bidReceipt bidder rewAuthPda quoteVault bidderQuoteTok quoteMint quoteTokProg : AccountView)
    (cur : Query.Cursor Dsl.ClaimSlot) :
    claimRun cfg epochAcc bidReceipt bidder rewAuthPda quoteVault bidderQuoteTok quoteMint quoteTokProg cur =
      (Dsl.claimCommit
        (claimPrefix cfg epochAcc bidReceipt bidder rewAuthPda quoteVault bidderQuoteTok quoteMint
          quoteTokProg)).run noClock cur :=
  DslEvent.verifiedBody_eq _ _

end Percolator.RewardModule

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.RewardModule."
