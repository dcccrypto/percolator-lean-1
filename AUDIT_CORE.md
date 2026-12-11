# Human Auditor's Guide to the Typed Core (`percolator-lean` v2)

> **Purpose:** This guide maps every struct, byte offset, internal kernel, and instruction handler of the **3,158-line core on-chain program** ([`Percolator/Layout.lean`](Percolator/Layout.lean) `465` + the typed core in [`Percolator/Core/`](Percolator/Core/) `2,693`) to its machine-checked specification, invariant theorems, and LiteSVM runtime tests.
>
> **No proof bodies need to be read by a human auditor.** The Lean 4 kernel (`leanprover/lean4:v4.36.0`) together with [`Percolator/Verify/TypedHygieneCheck.lean`](Percolator/Verify/TypedHygieneCheck.lean) verifies every proof body on `lake build`, rejects `sorry`, rejects non-standard axioms outside `[propext, Classical.choice, Quot.sound]`, and rejects unconstrained existentials. For what each theorem assumes and what is **not** proven, read [`PROOFS.md`](PROOFS.md) and [`INVARIANTS.md`](INVARIANTS.md).

---

## 1. What a Human Auditor Actually Has to Read

Assuming trust in the Lean 4 kernel, the pinned `lean-svm` world model (`b37b7af563d1efc91f8be8211b62e85dcc080964`), and the `--certify` compiler pipeline, the audit surface is the on-chain source plus the statements (not proofs) of the headline theorems:

| Layer | Files / Scope | Raw LoC | Human Audit Role |
|---|---|---:|---|
| **A. Core On-Chain Program** | [`Layout.lean`](Percolator/Layout.lean) (`466`) + [`Core/Kernels.lean`](Percolator/Core/Kernels.lean) (`1,208`) + [`Core/SimpleOps.lean`](Percolator/Core/SimpleOps.lean) (`481`) + [`Core/VaultOps.lean`](Percolator/Core/VaultOps.lean) (`274`) + [`Core/TradeAndLiqOps.lean`](Percolator/Core/TradeAndLiqOps.lean) (`792`) + [`Core/Dispatch.lean`](Percolator/Core/Dispatch.lean) (`68`, `dispatch` and `entrypoint`) | **`3,289`** | **Primary audit target**: exact byte layouts, constants, accounting, and all 23 instruction handlers. |
| **B. Trust base & hygiene** | [`TypedHygieneCheck.lean`](Percolator/Verify/TypedHygieneCheck.lean) (`137`), [`TypedWorld`](Percolator/Verify/TypedChainComposition.lean#L326) (assumption structure) | `~170` | Which namespaces are audited for axioms/existentials, and the `TypedWorld` hypotheses (off-curve vault PDA, signer authenticity). |
| **C. Headline statements** | [`TypedComposition.lean`](Percolator/Verify/TypedComposition.lean) (`120`), [`TypedFrozenAndGenesis.lean`](Percolator/Verify/TypedFrozenAndGenesis.lean), [`TypedProofBAndD.lean`](Percolator/Verify/TypedProofBAndD.lean), and the index [`TypedAuditIndex.lean`](Percolator/Verify/TypedAuditIndex.lean) (`290`, statement-preserving aliases for layout, kernels, dispatcher, chain invariants, companion fixes) | statements only | **What is proved**: 5-bucket conservation, no unauthorized outflow, frozen market rules, cross-market isolation. |
| **D. Kernel / handler specs** | `Percolator/Verify/Typed*Specs.lean`, `TypedKernelInv{Mkt,Pfl}.lean`, `Typed{Simple,Vault,TradeWire1,TradeWire2,TradeWire3}*.lean`, `Pure*.lean` (pure models) | — | Per-kernel and per-handler specifications (tables in §3–§4). |
| **E. Machine-checked proof bodies** | 44 `Typed*` + 4 `Pure*` modules under `Percolator/Verify/` (`~75,500` lines total) | — | Checked mechanically by Lean 4 + `TypedHygieneCheck`; zero trust required. |
| **F. 8 companion programs** | `Percolator/{Matcher,OracleAdapter,RewardModule,InsuranceModule,PercolatorVault,LimitMatcher,OracleAmmMatcher,EwmaOracle}.lean` | `6,635` | Out of the core's trust base (the core holds no companion key); specs in `TypedCompanionSuite`, `TypedCompanionFixes`, `TypedCompanionStrengthened`, and the per-module `Typed*Specs` files. |
| **G. `lean-svm` runtime & Agave model** | pinned `lean-svm` `b37b7af563d1efc91f8be8211b62e85dcc080964` | — | Agave/sBPF world model; trusted. |

---

## 2. `Layout.lean` Struct-by-Struct Map


All four on-chain account structures are zero-copy fixed-size byte buffers declared with `svm_struct` in [`Layout.lean`](Percolator/Layout.lean), validated at compile time by [`layout_sizes_valid`](Percolator/Layout.lean#L401) (`by decide`), and tied to the typed offsets by the `*_offsets_rfl` theorems.

> **Precision Note:** Each `Portfolio` (`976` B) consists of a `144`-byte header plus `8` (`MAX_LEGS`) × `104`-byte `Leg` slots (`PflOff.legStride = 104`, `144 + 8 × 104 = 976`, `LegOff.lockedMm (96) + 8 = 104`).

### 2.1 `Dex` (`DexOff`, `136` B, magic `"PDEX"` `0x58454450`, version `2`)
* [`Layout.lean#L112-L127`](Percolator/Layout.lean#L112-L127) (`svm_struct Dex`) · ABI parity: [`dex_offsets_rfl`](Percolator/Layout.lean#L338) (`rfl`, audit alias `dex_abi` in [`TypedAuditIndex.lean#L30`](Percolator/Verify/TypedAuditIndex.lean#L30))
* Invariants: 5-bucket `C + I + R + F + B = V ≤ vaultTok.splAmount` is carried by [`TypedChainGlobalInvAt`](Percolator/Verify/TypedChainComposition.lean#L282) and proved chain-wide by [`TypedComposition.vault_never_insolvent`](Percolator/Verify/TypedComposition.lean#L68); birth-frozen `quoteMint` / `vaultPda` are covered by [`AuthFrozen`](Percolator/Verify/TypedChainComposition.lean#L297).

| Offset | Size | Field | Description |
|---:|---:|---|---|
| `0` | `4` | `magic` | `"PDEX"` (`0x58454450`) |
| `4` | `1` | `version` | `2` |
| `5` | `1` | `vaultBump` | PDA bump for `vaultPda` (`TAG_DEX_VAULT = "dvlt"`) |
| `6` | `1` | `decimals` | SPL quote mint decimals |
| `7` | `1` | `allowFreeze` | `0` forbid freeze authority; `1` allow |
| `8` | `32` | `quoteMint` | Birth-frozen quote SPL mint |
| `40` | `32` | `vaultPda` | Birth-frozen vault token account owner PDA |
| `72` | `8` | `nextMarketId` | Monotonic market ID counter |
| `80` | `8` | `nextPortfolioId` | Monotonic portfolio ID counter |
| `88` | `8` | `vaultBalance` | `V` — tracked vault balance |
| `96` | `8` | `totalCapital` | `C_tot` — sum of portfolio `capital + totalLockedMm` |
| `104` | `8` | `totalInsurance` | `I_tot` — sum of market `insurance` |
| `112` | `8` | `totalResidual` | `R_tot` — sum of market `realizedPool` |
| `120` | `8` | `totalRewards` | `F_tot` — sum of market `rewardAccrued` |
| `128` | `8` | `totalBuffer` | `B_tot` — sum of market `buffer` (`C+I+R+F+B = V`) |

### 2.2 `Market` (`MktOff`, `464` B, magic `"MKTP"` `0x50544B4D`)
* [`Layout.lean#L131-L175`](Percolator/Layout.lean#L131-L175) (`svm_struct Market`) · ABI parity: [`market_offsets_rfl`](Percolator/Layout.lean#L350) (`rfl`, alias `market_abi`)
* Invariants: [`MktGlobalInv`](Percolator/Verify/TypedChainComposition.lean#L253) (ADL indices `≤ ADL_ONE`, `maxFrontBps ≤ 10_000`, PotMutex `realizedPool = 0 ∨ insFronted = 0`, front-counter identity); birth-frozen rule fields via [`mktFrozenFields`](Percolator/Verify/TypedChainComposition.lean#L279) / [`AuthFrozen`](Percolator/Verify/TypedChainComposition.lean#L297) and [`TypedFrozenAndGenesis.market_rules_frozen_trace_unconditional`](Percolator/Verify/TypedFrozenAndGenesis.lean#L117); per-kernel frames in [`TypedKernelInvMkt`](Percolator/Verify/TypedKernelInvMkt.lean).

| Offset | Size | Field | Description |
|---:|---:|---|---|
| `0` | `4` | `magic` | `"MKTP"` (`0x50544B4D`) |
| `4` | `1` | `status` | `0=ACTIVE`, `1=WINDDOWN`, `2=RESOLVED`, `3=TOMBSTONED` *(byte 5 reserved 0)* |
| `6` | `2` | `maxFrontBps` | Birth-frozen cap (`0..10000`) on `I_m` fronting |
| `8` | `8` | `marketId` | Unique market ID (`< nextMarketId`) |
| `16` | `32` | `dex` | Owning `Dex` pubkey |
| `48` | `32` | `oracleAuth` | Authorized oracle signer/program |
| `80` | `8` | `markPrice` | Latest mark price (`E6`) |
| `88` | `8` | `lastOracleSlot` | Last oracle update slot |
| `96` | `8` | `windDownSlot` | Slot wind-down started |
| `104` | `8` | `exitWindow` | Exit window duration in slots (`[10, 216_000]`) |
| `112` | `8` | `maxStaleness` | Max oracle age (`≤ 9_000` slots) *(bytes 120..127 reserved 0)* |
| `128` | `8` | `imBps` | Initial margin (bps) |
| `136` | `8` | `mmBps` | Maintenance margin (bps) |
| `144` | `8` | `liqFeeBps` | Liquidation fee cap (bps) |
| `152` | `8` | `tradeFeeBps` | Trade fee (bps, 100% routed to `rewardAccrued`) |
| `160` | `8` | `maxMoveBps` | Per-oracle-update price clamp (bps) |
| `168` | `8` | `maxOi` | Open interest cap (`≤ MAX_OI`) |
| `176` | `8` | `realizedPool` | `R_m` — isolated market loser backing |
| `184` | `8` | `insurance` | `I_m` — isolated market insurance |
| `192` | `8` | `totalPosPnl` | `P^+_m` — total unclaimed positive PnL |
| `200` | `8` | `totalInsShares` | Reserved zero (LP shares live in `InsuranceModule`) |
| `208` | `8` | `oiLong` | Effective long OI |
| `216` | `8` | `oiShort` | Effective short OI |
| `224` | `8` | `rawBasisLong` | Raw long basis sum across legs |
| `232` | `8` | `rawBasisShort` | Raw short basis sum across legs |
| `240` | `8` | `adlLong` | Derived long ADL factor (scale `10^9`) |
| `248` | `8` | `adlShort` | Derived short ADL factor (scale `10^9`) |
| `256` | `8` | `kLong` | Cumulative long PnL/funding index (biased `K_ZERO = 2^62`) |
| `264` | `8` | `kShort` | Cumulative short PnL/funding index (biased `K_ZERO = 2^62`) |
| `272` | `8` | `resolvedNum` | Terminal pro-rata payout numerator |
| `280` | `8` | `resolvedDen` | Terminal pro-rata payout denominator |
| `288` | `8` | `activeLegs` | Count of active open legs on this market |
| `296` | `8` | `minMm` | Mandatory nonzero MM floor |
| `304` | `8` | `rewardAccrued` | `F_m` — accrued trade fees (`rewardRecipient`-only) |
| `312` | `32` | `rewardRecipient` | Birth-frozen reward authority |
| `344` | `8` | `fundingCfg` | Packed immutable funding config (`baseInt\|deadband\|max8h\|decay`) |
| `352` | `8` | `premiumEwma` | Perp-vs-spot premium EWMA (biased `PREM_ZERO = 2^62`) |
| `360` | `8` | `insFronted` | Active USDC fronted from `I_m` (repaid senior to `R_m`) |
| `368` | `32` | `insuranceAuth` | Birth-frozen `I_m` withdraw authority (`0` = donate-only) |
| `400` | `8` | `buffer` | `B_m` — isolated bad-debt buffer cash |
| `408` | `32` | `bufferAuth` | Birth-frozen buffer withdraw authority (`0` = donate-only) |
| `440` | `8` | `cumFronted` | Monotonic counter of USDC fronted from `I_m` |
| `448` | `8` | `cumRepaid` | Monotonic counter of USDC repaid to `insFronted` |
| `456` | `8` | `cumBadDebtPaid` | Monotonic counter of bad debt paid from `buffer` |

### 2.3 `Portfolio` Header (`PflOff`, `144` B header + `8 × 104` B legs = `976` B, `"PFLO"` `0x4F4C4650`)
* [`Layout.lean#L178-L188`](Percolator/Layout.lean#L178-L188) (`svm_struct PortfolioHeader`), [`portfolioLayout`](Percolator/Layout.lean#L207) · ABI parity: [`portfolio_offsets_rfl`](Percolator/Layout.lean#L378) (`rfl`, alias `portfolio_abi`), [`portfolioLayout_totalSize`](Percolator/Layout.lean#L397)
* Invariants: [`PflMmExact`](Percolator/Verify/TypedChainComposition.lean#L247) (`totalLockedMm`, `totalMm`, `totalIm` equal the per-leg sums) and the `lockedMm` frame [`syncLegMargins_preserves_lockedMm`](Percolator/Verify/TypedKernelInvPfl.lean#L33).

| Offset | Size | Field | Description |
|---:|---:|---|---|
| `0` | `4` | `magic` | `"PFLO"` (`0x4F4C4650`) |
| `4` | `1` | `legCount` | Active leg count (`0..8`) *(bytes 5..7 reserved 0)* |
| `8` | `8` | `portfolioId` | Monotonic portfolio ID |
| `16` | `8` | `totalLockedMm` | Sum of active legs' isolated `lockedMm` |
| `24` | `32` | `dex` | Owning `Dex` pubkey |
| `56` | `32` | `owner` | Owner pubkey |
| `88` | `8` | `capital` | Free shared cross-margin collateral |
| `96` | `8` | `totalMm` | Sum of active legs' `cachedMm` |
| `104` | `8` | `totalIm` | Sum of active legs' `cachedIm` |
| `112` | `32` | `matcherCtx` | Optional CPI-out matcher context (`0` = disabled) |

### 2.4 `Leg` (`LegOff`, `104` B = `PflOff.legStride`, 8 slots at `144 + i * 104`)
* [`Layout.lean#L191-L204`](Percolator/Layout.lean#L191-L204) (`svm_struct Leg`) · sizes: [`layout_sizes_valid`](Percolator/Layout.lean#L401) (`by decide`, alias `layout_bounds` in [`TypedAuditIndex.lean#L38`](Percolator/Verify/TypedAuditIndex.lean#L38))
* Invariants: per-leg `lockedMm` firewall and leg-slot frames in [`TypedKernelInvPfl`](Percolator/Verify/TypedKernelInvPfl.lean) (`creditLegRaw_preserves_inv` [`#L416`](Percolator/Verify/TypedKernelInvPfl.lean#L416), `debitLegRaw_preserves_inv` [`#L450`](Percolator/Verify/TypedKernelInvPfl.lean#L450)).

| Offset | Size | Field | Description |
|---:|---:|---|---|
| `0` | `1` | `active` | `0=empty`, `1=active` |
| `1` | `1` | `side` | `0=flat`, `1=long`, `2=short` |
| `2` | `1` | `bankruptMark` | `1` iff stamped by permissionless bankrupt probe |
| `3` | `1` | `postOracle` | `1` iff `syncLegMargins` ran at `mkt.lastOracleSlot == curSlot` *(bytes 4..7 reserved 0)* |
| `8` | `8` | `marketId` | Market ID |
| `16` | `32` | `market` | Market pubkey |
| `48` | `8` | `rawBasis` | Pre-ADL raw basis quantity |
| `56` | `8` | `entryK` | Last settled cumulative `k` |
| `64` | `8` | `posPnl` | Unclaimed positive PnL claimable on `R_m` |
| `72` | `8` | `cachedMm` | Latest MM requirement for this leg |
| `80` | `8` | `cachedIm` | Latest IM requirement for this leg |
| `88` | `8` | `lastRefreshSlot` | Same-slot refresh witness |
| `96` | `8` | `lockedMm` | Isolated per-leg MM firewall |


---

## 3. Typed Core Internal Kernel Table

Every internal helper of the typed core maps to compiled-execution specifications or invariant frames in `Percolator/Verify/`. The Core column links the first symbol of each group (start line in the current worktree).

| Core symbol(s) | Core location | Compiled specs / invariant frames |
|---|---|---|
| `pubkeyIsZero`, `checkTokenProg`, `checkSysProg`, `checkDexVaultAndMint`, `loadOptU8`, `loadOptU64`, `checkFundingCfg`, `getClockSlot`, `zeroWordsLoop`, `checkOracleFresh` | [`Kernels.lean#L48`](Percolator/Core/Kernels.lean#L48) | [`TypedGeneralLiveness.lean#L24`](Percolator/Verify/TypedGeneralLiveness.lean#L24), [`TypedLiqMode1.lean#L494`](Percolator/Verify/TypedLiqMode1.lean#L494), [`TypedKernelSpecs.lean#L1199`](Percolator/Verify/TypedKernelSpecs.lean#L1199), [`TypedTradeWire3.lean#L233`](Percolator/Verify/TypedTradeWire3.lean#L233) |
| `sweepResolvedDust` | [`Kernels.lean#L120`](Percolator/Core/Kernels.lean#L120) | [`TypedKernelInvMkt.lean#L624`](Percolator/Verify/TypedKernelInvMkt.lean#L624) |
| `legPtrAt`, `findLegLoop`, `findEmptySlotLoop` | [`Kernels.lean#L164`](Percolator/Core/Kernels.lean#L164) | [`TypedKernelSpecs.lean#L244`](Percolator/Verify/TypedKernelSpecs.lean#L244), [`TypedKernelSpecs.lean#L1047`](Percolator/Verify/TypedKernelSpecs.lean#L1047), [`TypedKernelSpecs.lean#L1094`](Percolator/Verify/TypedKernelSpecs.lean#L1094) |
| `mulDiv64CeilSat`, `mulDiv64Sat`, `satAddGain`, `creditSatGain` | [`Kernels.lean#L226`](Percolator/Core/Kernels.lean#L226) | [`TypedKernelSpecs.lean#L513`](Percolator/Verify/TypedKernelSpecs.lean#L513), [`TypedKernelSpecs.lean#L484`](Percolator/Verify/TypedKernelSpecs.lean#L484), [`TypedKernelSpecs.lean#L2623`](Percolator/Verify/TypedKernelSpecs.lean#L2623), [`TypedKernelSpecs.lean#L2638`](Percolator/Verify/TypedKernelSpecs.lean#L2638) |
| `effQtyCeil`, `legCloseCap`, `adlDustMargin` | [`Kernels.lean#L238`](Percolator/Core/Kernels.lean#L238) | [`TypedKernelSpecs.lean#L905`](Percolator/Verify/TypedKernelSpecs.lean#L905), [`TypedKernelSpecs.lean#L930`](Percolator/Verify/TypedKernelSpecs.lean#L930), [`TypedKernelSpecs.lean#L653`](Percolator/Verify/TypedKernelSpecs.lean#L653) |
| `computeMarginReq`, `computeMarginWithFloor`, `computeMarginWithAdlFloor` | [`Kernels.lean#L273`](Percolator/Core/Kernels.lean#L273) | [`TypedKernelSpecs.lean#L598`](Percolator/Verify/TypedKernelSpecs.lean#L598), [`TypedKernelSpecs.lean#L622`](Percolator/Verify/TypedKernelSpecs.lean#L622), [`TypedKernelSpecs.lean#L683`](Percolator/Verify/TypedKernelSpecs.lean#L683) |
| `verifyLegFreshAgainstMkt`, `findMktInArrLoop`, `findMktInTrailLoop`, `verifyLegMktFresh`, `checkAllLegsFreshLoop`, `requirePortfolioIm` | [`Kernels.lean#L296`](Percolator/Core/Kernels.lean#L296) | [`TypedKernelSpecs.lean#L1461`](Percolator/Verify/TypedKernelSpecs.lean#L1461), [`TypedTradeAndLiqSpecs.lean#L153`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L153), [`TypedTradeAndLiqSpecs.lean#L174`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L174), [`TypedTradeAndLiqSpecs.lean#L202`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L202), [`TypedKernelSpecs.lean#L1334`](Percolator/Verify/TypedKernelSpecs.lean#L1334), [`TypedLiqMode1.lean#L379`](Percolator/Verify/TypedLiqMode1.lean#L379) |
| `findOrAllocLegSlot`, `freeLegIfEmpty`, `checkAllLegsFlatLoop` | [`Kernels.lean#L417`](Percolator/Core/Kernels.lean#L417) | [`TypedLiqId.lean#L218`](Percolator/Verify/TypedLiqId.lean#L218), [`TypedKernelSpecs.lean#L1243`](Percolator/Verify/TypedKernelSpecs.lean#L1243), [`TypedKernelSpecs.lean#L1127`](Percolator/Verify/TypedKernelSpecs.lean#L1127) |
| `deriveAdlU64`, `proportionalRawRedU64`, `postAdlRawAddU64`, `proportionalOiForRawU64`, `legEffectiveQty` | [`Kernels.lean#L477`](Percolator/Core/Kernels.lean#L477) | [`TypedKernelSpecs.lean#L713`](Percolator/Verify/TypedKernelSpecs.lean#L713), [`TypedKernelSpecs.lean#L739`](Percolator/Verify/TypedKernelSpecs.lean#L739), [`TypedKernelSpecs.lean#L825`](Percolator/Verify/TypedKernelSpecs.lean#L825), [`TypedKernelSpecs.lean#L782`](Percolator/Verify/TypedKernelSpecs.lean#L782), [`TypedKernelSpecs.lean#L964`](Percolator/Verify/TypedKernelSpecs.lean#L964) |
| `closeSingleLegSide` | [`Kernels.lean#L487`](Percolator/Core/Kernels.lean#L487) | [`TypedKernelInvMkt.lean#L299`](Percolator/Verify/TypedKernelInvMkt.lean#L299), [`TypedKernelInvMkt.lean#L396`](Percolator/Verify/TypedKernelInvMkt.lean#L396) |
| `syncLegMargins` | [`Kernels.lean#L551`](Percolator/Core/Kernels.lean#L551) | [`TypedKernelSpecs.lean#L2074`](Percolator/Verify/TypedKernelSpecs.lean#L2074), [`TypedKernelInvPfl.lean#L62`](Percolator/Verify/TypedKernelInvPfl.lean#L62) |
| `creditMarketFromLoser` | [`Kernels.lean#L603`](Percolator/Core/Kernels.lean#L603) | [`TypedKernelSpecs.lean#L320`](Percolator/Verify/TypedKernelSpecs.lean#L320), [`TypedKernelInvMkt.lean#L67`](Percolator/Verify/TypedKernelInvMkt.lean#L67) |
| `realizeFrontedPnl`, `realizeWinnerPnl` | [`Kernels.lean#L617`](Percolator/Core/Kernels.lean#L617) | [`TypedCommitAndSplBridge.lean#L166`](Percolator/Verify/TypedCommitAndSplBridge.lean#L166), [`TypedKernelInvMkt.lean#L139`](Percolator/Verify/TypedKernelInvMkt.lean#L139), [`TypedKernelSpecs.lean#L1782`](Percolator/Verify/TypedKernelSpecs.lean#L1782), [`TypedKernelInvMkt.lean#L187`](Percolator/Verify/TypedKernelInvMkt.lean#L187) |
| `writeOffShortfall` | [`Kernels.lean#L686`](Percolator/Core/Kernels.lean#L686) | [`TypedKernelSpecs.lean#L1889`](Percolator/Verify/TypedKernelSpecs.lean#L1889) |
| `settleFirewallLoss` | [`Kernels.lean#L724`](Percolator/Core/Kernels.lean#L724) | [`TypedKernelSpecs.lean#L2509`](Percolator/Verify/TypedKernelSpecs.lean#L2509) |
| `settleAndRefreshLeg` | [`Kernels.lean#L757`](Percolator/Core/Kernels.lean#L757) | [`TypedKernelSpecs.lean#L2808`](Percolator/Verify/TypedKernelSpecs.lean#L2808), [`TypedKernelInvMkt.lean#L909`](Percolator/Verify/TypedKernelInvMkt.lean#L909) |
| `applyExecSpread`, `creditTradeFee`, `creditLegRaw`, `debitLegRaw`, `sideCapAndRedU64` | [`Kernels.lean#L794`](Percolator/Core/Kernels.lean#L794) | [`TypedTradeWire3.lean#L529`](Percolator/Verify/TypedTradeWire3.lean#L529), [`TypedTradeWire3.lean#L800`](Percolator/Verify/TypedTradeWire3.lean#L800), [`TypedKernelInvPfl.lean#L416`](Percolator/Verify/TypedKernelInvPfl.lean#L416), [`TypedKernelInvPfl.lean#L450`](Percolator/Verify/TypedKernelInvPfl.lean#L450), [`TypedCensorshipBounds.lean#L689`](Percolator/Verify/TypedCensorshipBounds.lean#L689) |
| `bilateralReduceCore` | [`Kernels.lean#L864`](Percolator/Core/Kernels.lean#L864) | [`TypedKernelInvPfl.lean#L830`](Percolator/Verify/TypedKernelInvPfl.lean#L830) |
| `tradeCore` (`@[noinline]`), `legCloseCapU64`, `tradeNettedCore` (`@[noinline]`) | [`Kernels.lean#L903`](Percolator/Core/Kernels.lean#L903) | [`TypedTradeWire3.lean#L928`](Percolator/Verify/TypedTradeWire3.lean#L928), [`TypedTradeWire3.lean#L225`](Percolator/Verify/TypedTradeWire3.lean#L225), [`TypedTradeWire3.lean#L989`](Percolator/Verify/TypedTradeWire3.lean#L989) |
| `applySidePay` | [`SimpleOps.lean#L152`](Percolator/Core/SimpleOps.lean#L152) | [`TypedAdlSafety.lean#L262`](Percolator/Verify/TypedAdlSafety.lean#L262) |
| `validateMatcherHeader`, `validateMatcherLeg`, `cpiCallMatcher` | [`TradeAndLiqOps.lean#L517`](Percolator/Core/TradeAndLiqOps.lean#L517) | [`TypedTradeWire3.lean#L2049`](Percolator/Verify/TypedTradeWire3.lean#L2049) |
| `refreshLegsLoop` | [`TradeAndLiqOps.lean#L128`](Percolator/Core/TradeAndLiqOps.lean#L128) | [`TypedRefreshLegsWire.lean#L213`](Percolator/Verify/TypedRefreshLegsWire.lean#L213) |
| `checkDistinctMarketIdLoop`, `prepMatcherOffersLoop`, `settleMatcherOffersLoop` | [`TradeAndLiqOps.lean#L565`](Percolator/Core/TradeAndLiqOps.lean#L565) | [`TypedTradeWire3.lean#L1388`](Percolator/Verify/TypedTradeWire3.lean#L1388), [`TypedTradeAndLiqSpecs.lean#L519`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L519), [`TypedTradeWire3.lean#L1596`](Percolator/Verify/TypedTradeWire3.lean#L1596) |

---

## 4. All 23 Live Opcodes + Dead Opcodes 1-to-1 Audit Matrix

[`Core.dispatch`](Percolator/Core/Dispatch.lean#L12) routes byte `ix[0]` to the 24 live handlers and rejects dead opcodes (`1, 3, 15, 18, 20, ≥29`) with `PErr.invalidInstruction` (`123`); [`Core.entrypoint`](Percolator/Core/Dispatch.lean#L67) wraps it with `SolanaM.runEntry`.

- **Dispatcher structure**: [`dispatch_cases`](Percolator/Verify/TypedChainComposition.lean#L182) splits a successful run into the 23 opcode/handler pairs; [`dispatch_eq_route`](Percolator/Verify/TypedChainComposition.lean#L123), [`dispatch_invalid_opcodes_err`](Percolator/Verify/TypedChainComposition.lean#L133), [`dispatch_empty_ix_err`](Percolator/Verify/TypedChainComposition.lean#L149).
- **Per-handler preservation** (`handle*_pres`, `HandlerPres w op`): discharged unconditionally for all 23 ops and assembled by [`TypedComposition.waveHandlers`](Percolator/Verify/TypedComposition.lean#L47) (zero extra hypotheses).
- **Whole-dispatch invariants** for Agave traces with vault seed coverage include DEX counter conservation,
  vault backing, outflow opcode membership, and the telescoping ledger.
  [`TypedComposition`](Percolator/Verify/TypedComposition.lean)
- **Finite account sums** additionally tie live portfolio and market credits to the DEX counters.
  Preservation of these sums across all successful Core opcodes is open.
  [`TypedChainSums`](Percolator/Verify/TypedChainSums.lean)
- **Not proven** (see [`PROOFS.md`](PROOFS.md)): `MarketPnlSolvent` after every opcode (counterexamples in [`TypedPnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean)).

| Op | Handler | Core handler | Preservation (`handle*_pres`) | Compiled handler spec |
|---:|---|---|---|---|
| **0** | `handleInitDex` | [`SimpleOps.lean#L21`](Percolator/Core/SimpleOps.lean#L21) | [`TypedSimpleWire.lean#L3152`](Percolator/Verify/TypedSimpleWire.lean#L3152) | [`TypedSimpleSpecs.lean#L1064`](Percolator/Verify/TypedSimpleSpecs.lean#L1064) |
| **2** | `handleCreateMarket` | [`SimpleOps.lean#L68`](Percolator/Core/SimpleOps.lean#L68) | [`TypedSimpleWire.lean#L2914`](Percolator/Verify/TypedSimpleWire.lean#L2914) | [`TypedSimpleSpecs.lean#L1182`](Percolator/Verify/TypedSimpleSpecs.lean#L1182) |
| **4** | `handleUpdateOracle` | [`SimpleOps.lean#L180`](Percolator/Core/SimpleOps.lean#L180) | [`TypedSimpleWire.lean#L1530`](Percolator/Verify/TypedSimpleWire.lean#L1530) | [`TypedSimpleSpecs.lean#L573`](Percolator/Verify/TypedSimpleSpecs.lean#L573) |
| **5** | `handleInitPortfolio` | [`SimpleOps.lean#L376`](Percolator/Core/SimpleOps.lean#L376) | [`TypedSimpleWire.lean#L883`](Percolator/Verify/TypedSimpleWire.lean#L883) | [`TypedSimpleSpecs.lean#L216`](Percolator/Verify/TypedSimpleSpecs.lean#L216) |
| **6** | `handleDepositCollateral` | [`VaultOps.lean#L36`](Percolator/Core/VaultOps.lean#L36) | [`TypedVaultWire.lean#L898`](Percolator/Verify/TypedVaultWire.lean#L898) | [`TypedVaultSpecs.lean#L2507`](Percolator/Verify/TypedVaultSpecs.lean#L2507) |
| **7** | `handleWithdrawCollateral` | [`VaultOps.lean#L59`](Percolator/Core/VaultOps.lean#L59) | [`TypedVaultWire.lean#L949`](Percolator/Verify/TypedVaultWire.lean#L949) | [`TypedVaultSpecs.lean#L2811`](Percolator/Verify/TypedVaultSpecs.lean#L2811) |
| **8** | `handleDepositInsurance` | [`VaultOps.lean#L108`](Percolator/Core/VaultOps.lean#L108) | [`TypedVaultWire.lean#L534`](Percolator/Verify/TypedVaultWire.lean#L534) | [`TypedVaultSpecs.lean#L1903`](Percolator/Verify/TypedVaultSpecs.lean#L1903) |
| **9** | `handleWithdrawInsurance` | [`VaultOps.lean#L140`](Percolator/Core/VaultOps.lean#L140) | [`TypedVaultWire.lean#L545`](Percolator/Verify/TypedVaultWire.lean#L545) | [`TypedVaultSpecs.lean#L2074`](Percolator/Verify/TypedVaultSpecs.lean#L2074) |
| **10** | `handleRefreshLeg` | [`TradeAndLiqOps.lean#L76`](Percolator/Core/TradeAndLiqOps.lean#L76) | [`TypedTradeWire1.lean#L1289`](Percolator/Verify/TypedTradeWire1.lean#L1289) | [`TypedTradeAndLiqSpecs.lean#L350`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L350) |
| **11** | `handleTrade` | [`TradeAndLiqOps.lean#L170`](Percolator/Core/TradeAndLiqOps.lean#L170) | [`TypedTradeWire3.lean#L1999`](Percolator/Verify/TypedTradeWire3.lean#L1999) | [`TypedTradeAndLiqSpecs.lean#L201`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L201) |
| **12** | `handleLiquidate` | [`TradeAndLiqOps.lean#L233`](Percolator/Core/TradeAndLiqOps.lean#L233) | [`TypedTradeWire2.lean#L658`](Percolator/Verify/TypedTradeWire2.lean#L658) | [`TypedTradeAndLiqSpecs.lean#L251`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L251) |
| **13** | `handleClearDeadLeg` | [`TradeAndLiqOps.lean#L429`](Percolator/Core/TradeAndLiqOps.lean#L429) | [`TypedTradeWire1.lean#L1432`](Percolator/Verify/TypedTradeWire1.lean#L1432) | [`TypedTradeAndLiqSpecs.lean#L463`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L463) |
| **14** | `handleStartWindDown` | [`SimpleOps.lean#L387`](Percolator/Core/SimpleOps.lean#L387) | [`TypedSimpleWire.lean#L777`](Percolator/Verify/TypedSimpleWire.lean#L777) | [`TypedSimpleSpecs.lean#L105`](Percolator/Verify/TypedSimpleSpecs.lean#L105) |
| **16** | `handleResolveMarket` | [`SimpleOps.lean#L402`](Percolator/Core/SimpleOps.lean#L402) | [`TypedSimpleWire.lean#L2357`](Percolator/Verify/TypedSimpleWire.lean#L2357) | [`TypedSimpleSpecs.lean#L471`](Percolator/Verify/TypedSimpleSpecs.lean#L471) |
| **17** | `handleClaimResolved` | [`TradeAndLiqOps.lean#L478`](Percolator/Core/TradeAndLiqOps.lean#L478) | [`TypedTradeWire1.lean#L1218`](Percolator/Verify/TypedTradeWire1.lean#L1218) | [`TypedTradeAndLiqSpecs.lean#L306`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L306) |
| **19** | `handleCloseAccount` | [`SimpleOps.lean#L429`](Percolator/Core/SimpleOps.lean#L429) | [`TypedSimpleWire.lean#L1916`](Percolator/Verify/TypedSimpleWire.lean#L1916) | [`TypedSimpleSpecs.lean#L828`](Percolator/Verify/TypedSimpleSpecs.lean#L828) |
| **21** | `handleClaimReward` | [`VaultOps.lean#L243`](Percolator/Core/VaultOps.lean#L243) | [`TypedVaultWire.lean#L809`](Percolator/Verify/TypedVaultWire.lean#L809) | [`TypedVaultSpecs.lean#L2262`](Percolator/Verify/TypedVaultSpecs.lean#L2262) |
| **22** | `handleSetPortfolioMatcher` | [`SimpleOps.lean#L468`](Percolator/Core/SimpleOps.lean#L468) | [`TypedSimpleWire.lean#L1001`](Percolator/Verify/TypedSimpleWire.lean#L1001) | [`TypedSimpleSpecs.lean#L303`](Percolator/Verify/TypedSimpleSpecs.lean#L303) |
| **23** | `handleTradeWithMatcher` | [`TradeAndLiqOps.lean#L707`](Percolator/Core/TradeAndLiqOps.lean#L707) | [`TypedTradeWire3.lean#L2049`](Percolator/Verify/TypedTradeWire3.lean#L2049) | [`TypedTradeAndLiqSpecs.lean#L542`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L542) |
| **24** | `handleDepositBuffer` | [`VaultOps.lean#L175`](Percolator/Core/VaultOps.lean#L175) | [`TypedVaultWire.lean#L787`](Percolator/Verify/TypedVaultWire.lean#L787) | [`TypedVaultSpecs.lean#L2130`](Percolator/Verify/TypedVaultSpecs.lean#L2130) |
| **25** | `handleWithdrawBuffer` | [`VaultOps.lean#L208`](Percolator/Core/VaultOps.lean#L208) | [`TypedVaultWire.lean#L798`](Percolator/Verify/TypedVaultWire.lean#L798) | [`TypedVaultSpecs.lean#L2184`](Percolator/Verify/TypedVaultSpecs.lean#L2184) |
| **26** | `handleRefreshLegs` | [`TradeAndLiqOps.lean#L156`](Percolator/Core/TradeAndLiqOps.lean#L156) | [`TypedRefreshLegsWire.lean#L471`](Percolator/Verify/TypedRefreshLegsWire.lean#L471) | [`TypedRefreshLegsWire.refreshLegsLoop_spec`](Percolator/Verify/TypedRefreshLegsWire.lean#L213) |
| **27** | `handleUpdateOracles` (`updateOracleOne`, `updateOraclesLoop`) | [`SimpleOps.lean#L365`](Percolator/Core/SimpleOps.lean#L365) | [`TypedUpdateOraclesWire.handleUpdateOracles_pres`](Percolator/Verify/TypedUpdateOraclesWire.lean) | [`TypedUpdateOraclesWire.updateOraclesLoop_spec`](Percolator/Verify/TypedUpdateOraclesWire.lean), [`TypedCoreExactRules.updateOracleOne_funding_and_snap`](Percolator/Verify/TypedCoreExactRules.lean), [`TypedUpdateOraclesWire.handleUpdateOracles_markets_reach_step`](Percolator/Verify/TypedUpdateOraclesWire.lean); handler level, per market: `STATUS_ACTIVE`, signer plus stored `oracleAuth`, plus clamp [`TypedUpdateOraclesWire.handleUpdateOracles_auth_and_clamp`](Percolator/Verify/TypedUpdateOraclesWire.lean) (per pair: [`TypedUpdateOraclesWire.updateOracleOne_auth`](Percolator/Verify/TypedUpdateOraclesWire.lean)), funding cap (including the birth-frozen `maxFund8hBps`/80h funding-rate cap, same clause as Op 4), empty-market snap and exact `k` update [`TypedUpdateOraclesWire.handleUpdateOracles_funding_and_snap`](Percolator/Verify/TypedUpdateOraclesWire.lean), Op 4 equivalence [`TypedUpdateOraclesWire.updateOracleOne_matches_op4`](Percolator/Verify/TypedUpdateOraclesWire.lean) (via [`TypedUpdateOraclesWire.oracleRules_iff_oneRules`](Percolator/Verify/TypedUpdateOraclesWire.lean), [`TypedUpdateOraclesWire.oneRules_post_unique`](Percolator/Verify/TypedUpdateOraclesWire.lean)); whole-instruction equivalence with `k` sequential Op 4s is not a single theorem: it follows from the per-market uniqueness `oneRules_post_unique` plus the market-only write frame (`MemStackOr` over the market data spans) in `updateOraclesLoop_spec`. |
| **28** | `handleTradeFresh` (`refreshTrailMaskLoop`, `requireMaskedLegsLoop`) | [`TradeAndLiqOps.lean#L292`](Percolator/Core/TradeAndLiqOps.lean#L292) | [`TypedTradeFreshWire.handleTradeFresh_pres`](Percolator/Verify/TypedTradeFreshWire.lean#L902) | [`TypedTradeFreshWire.refreshTrailLoop_spec`](Percolator/Verify/TypedTradeFreshWire.lean#L114), [`TypedTradeFreshWire.requireMaskedLegsLoop_sound`](Percolator/Verify/TypedTradeFreshWire.lean#L368), [`TypedTradeFreshWire.refreshTrailMaskLoop_bits_sound`](Percolator/Verify/TypedTradeFreshWire.lean#L461), [`TypedTradeFreshWire.handleTradeFresh_every_other_leg_refreshed`](Percolator/Verify/TypedTradeFreshWire.lean#L820): on success every active non-flat leg of either portfolio outside the traded market had `settleAndRefreshLeg` run on it in this instruction from the trailing market account whose key equals the leg's stored market; the trade tail reuses `Op 11`'s `TradeStep` (`tradeTail_spec`). Whole-instruction equivalence with `[Op 26, Op 26, Op 11]` is test-checked byte-for-byte (Suite 21), not proved. |
| **Dead** (`1,3,15,18,20,≥28`) | `SolanaM.fail PErr.invalidInstruction` (`123`) | [`Dispatch.lean#L62`](Percolator/Core/Dispatch.lean#L62) | [`TypedChainComposition.lean#L133`](Percolator/Verify/TypedChainComposition.lean#L133) (`dispatch_invalid_opcodes_err`) | [`TypedChainComposition.lean#L182`](Percolator/Verify/TypedChainComposition.lean#L182) (`dispatch_cases`) |

Wind-down and liveness theorems for Ops 13/14/16/17/7 are in [`TypedWindDownAndLiveness`](Percolator/Verify/TypedWindDownAndLiveness.lean), [`TypedWindDownTrace`](Percolator/Verify/TypedWindDownTrace.lean), [`TypedOutageExit`](Percolator/Verify/TypedOutageExit.lean), [`TypedMultiMarketOutageExit`](Percolator/Verify/TypedMultiMarketOutageExit.lean), and [`TypedGeneralLiveness`](Percolator/Verify/TypedGeneralLiveness.lean); liquidation in `TypedLiq*`; census/ADL bounds in [`TypedCensorshipBounds`](Percolator/Verify/TypedCensorshipBounds.lean) and [`TypedAdlSafety`](Percolator/Verify/TypedAdlSafety.lean).

**Exact-rule theorems (`TypedCoreExactRules`, Tier D on the compiled handlers):** Op 2 birth rules [`TypedCoreExactRules.handleCreateMarket_birth_rules`](Percolator/Verify/TypedCoreExactRules.lean#L280); Op 4 funding cap, empty-market snap and `k` update [`TypedCoreExactRules.handleUpdateOracle_funding_and_snap`](Percolator/Verify/TypedCoreExactRules.lean#L489) proves the combined `|Δprice| + fundE6` clamp and, for `¬empty ∧ fundingCfg ≠ 0`, the birth-frozen `maxFund8hBps` rate with elapsed slots capped at 720,000 (80h): `funding.toNat ≤ pre.markPrice.toNat * (((pre.fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * min (s.slot - pre.lastOracleSlot).toNat 720000) / (10^6 * 72000)`. Core performs one `mulDiv64` floor over `oldPrice · (maxFund8hBps · 100) · dtCap / (10^6 · 72000)`, then takes the minimum with the remaining move budget, so the single-fraction bound follows. Funding is forced to 0 only when `fundingCfg = 0` or all four of `oiLong, oiShort, rawBasisLong, rawBasisShort` are 0; Op 12 trigger and exact fee [`TypedCoreExactRules.handleLiquidate_trigger_and_exact_fee`](Percolator/Verify/TypedCoreExactRules.lean#L831), healthy-victim rejection [`TypedCoreExactRules.handleLiquidate_rejects_healthy_victim`](Percolator/Verify/TypedCoreExactRules.lean#L900), sibling freshness [`TypedCoreExactRules.op12_anti_selective_sibling_fresh`](Percolator/Verify/TypedCoreExactRules.lean#L1094); mode-0 #46 `ADL_MIN` / wind-down [`TypedCoreExactRules.handleLiquidate_active_preserves_adl_min_or_winddown`](Percolator/Verify/TypedCoreExactRules.lean#L1059); `applySidePay` roundtrip/reduced bounds [`TypedCoreExactRules.compiled_applySidePay_unreduced_roundtrip`](Percolator/Verify/TypedCoreExactRules.lean#L139), [`TypedCoreExactRules.compiled_applySidePay_unreduced_roundtrip_short`](Percolator/Verify/TypedCoreExactRules.lean#L168), [`TypedCoreExactRules.compiled_applySidePay_reduced_bound`](Percolator/Verify/TypedCoreExactRules.lean#L154), [`TypedCoreExactRules.compiled_applySidePay_reduced_bound_short`](Percolator/Verify/TypedCoreExactRules.lean#L183); Op 11 open-arm spread band [`TypedCoreExactRules.handleTrade_open_arm_spread_band`](Percolator/Verify/TypedCoreExactRules.lean#L1348) (via [`TypedCoreExactRules.tradeCore_mode0_spread_band`](Percolator/Verify/TypedCoreExactRules.lean#L1323), [`TypedCoreExactRules.applyExecSpread_clamp_band`](Percolator/Verify/TypedCoreExactRules.lean#L1244)), fee formula [`TypedCoreExactRules.computeMarginReq_exact`](Percolator/Verify/TypedCoreExactRules.lean#L1233); Op 23 [`TypedCoreExactRules.handleTradeWithMatcher_binds_limit_and_buy`](Percolator/Verify/TypedCoreExactRules.lean#L1199). Honest scope: the spread band is proved for the mode-0 open arm only; the mode-1 / Op 23 spread band and the end-to-end trade-fee charge remain kernel/test coverage.

**LiteSVM column:** runtime coverage lives in [`svm-runner/src/main.rs`](svm-runner/src/main.rs) (18 suites) and [`svm-runner/src/boring_tests.rs`](svm-runner/src/boring_tests.rs) (67 `#[test]` functions, counted from source, not re-run for this document).

---

## 5. Independent Verification Checklist

An external auditor can reproduce the proofs, the certified ELFs and the tests with these commands:

1. **Verify all Lean 4 proofs and the hygiene audit** (axioms limited to `[propext, Classical.choice, Quot.sound]`, no `sorry`, no unconstrained existentials, audited by `TypedHygieneCheck`):
   ```bash
   lake build
   ```

2. **Compile and `--certify` the typed core** (the core entry module is `Percolator.Core.Dispatch`, entrypoint `Percolator.Core.entrypoint`; the 8 companions and fixtures are built the same way in [`scripts/build-and-test.sh`](scripts/build-and-test.sh)):
   ```bash
   lake build lean-svm:lean-svm && \
     LEAN_PATH=".lake/packages/lean-svm/.lake/build/lib/lean:.lake/build/lib/lean" \
     .lake/packages/lean-svm/.lake/build/bin/lean-svm build Percolator.Core.Dispatch Percolator.Core.entrypoint -o build/percolator.so --certify && \
     sha256sum build/percolator.so
   ```
   Binary sizes and digests are not recorded here: they change with every source edit, so recompute them from your own build.

3. **Run the full pipeline** (proofs, 11 `--certify` targets = 9 production ELFs + 2 fixtures, 18 LiteSVM suites, `cargo test --release`):
   ```bash
   ./scripts/build-and-test.sh
   ```
