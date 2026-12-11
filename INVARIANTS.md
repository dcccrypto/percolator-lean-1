# `percolator-lean` Invariants, Threat Model & Proof Catalog

This file lists what the exchange is supposed to guarantee, who can attack it, and — for each invariant — **which theorem backs it, at which proof tier, and what is not covered**. It describes the current `main`. Metrics, tier definitions, the module map and the full list of known gaps are in [`PROOFS.md`](PROOFS.md); the product-facing summary is [`README.md`](README.md).

**Tiers** **A** chain invariant over compiled `Core.dispatch` with vault seed coverage, **B** constructive witness
on compiled dispatch, **C** conditional theorem or arithmetic bound, **D** compiled handler or companion spec,
and **E** pure model. [Tier definitions](PROOFS.md)

The typed Core spans 2,693 lines, with another 465 in `Layout.lean`. The eight companions span 6,635 lines.
The proof stack has 45 `Typed*` files (44 audited plus `TypedHygieneCheck`) and four `Pure*` files.
`TypedHygieneCheck` audits 48 non-empty namespaces for the allowed axioms
`[propext, Classical.choice, Quot.sound]` and uses a syntactic heuristic for unused existentials.
Lean `v4.36.0` checks proofs against the program on the pinned `lean-svm` revision `9d624a28`.

---

## 1. Threat model and trust boundary

### 1.1 Adversary capabilities assumed

| Adversary | Can | Cannot (and why) |
|---|---|---|
| **Any signer or program** | Submit any of 24 live opcodes and modeled external steps. | [Tier A claims][custody] |
| **Market creator / oracle authority** | Walk the price at up to `maxMoveBps` per slot (half on back-to-back slots) and supply a capped external funding rate. | Change fees, margins, speed limit, funding cap, or its own key after creation (Tier A: `RulesFrozen`, `w.Frozen`). Move price faster than the clamp (Tier D: `handleUpdateOracle_spec`, `core_op4_oracle_auth_and_clamp`). |
| **Censoring block leader** | Delay oracle updates and choose their slot gaps. | Push a position that started the window healthy into bad debt within the proven windows at `mm = 1000`, `liqFee = 50` (Tier C, §2 row 8). Order transactions — **not** prevented. |
| **Hostile counterparty / matcher** | Fill an account that opted in, within fee/spread/margin limits. | Directly close, shrink, reprice, refee, remargin or block a signed withdrawal outside the item-2 protocol events (`handleTrade_spec`, `handleLiquidate_rejects_healthy_victim`, `clearDeadLeg_active_side_requires_zero_oi`, `op7_withdraw_constructive`; frozen rules, Tier A; compiled per-handler facts, Tier D). **Not a whole-trace theorem:** mode-0 ADL or wind-down can still shrink or close the position if the counterparty/MM itself goes bankrupt. |
| **Hostile sibling market** | Drain shared free collateral before a keeper settles. | Touch another leg's `lockedMm` (Tier D/E frame lemmas). **Not** prevented: loss of shared free collateral — the documented hostile-market catch. |
| **Insurance LP (early/late/donor)** | Deposit, request/cancel queued exit, withdraw, donate to the pool. | Buy into an over-fronted/wind-down pool; drain more than their share (Tier D/C). **Not** prevented: on a `withdrawDelaySlots = 0` pool, a mid-fronting cash-only exit can forfeit `F`; on a delayed pool, the signed request/timer and request-time `(I + F)/S` cap deliberately retain post-request upside (§2 row 20). |
| **Third party during an outage** | Start wind-down, refresh/clear/resolve/claim for anyone (`Op 14/10/26/13/16/17` are permissionless). | Withdraw for the owner — `Op 7` always needs the owner's signature. |

For modeled traces, Tier A preserves five-bucket conservation, frozen authorities, and frozen market rules.
Vault debits occur only on opcodes `7, 9, 12, 21, 25`. [Tier A theorems][custody]

### 1.2 Trusted computing base

| Item | Status | Boundary |
|---|---|---|
| Lean 4 kernel, build hygiene | `[propext, Classical.choice, Quot.sound]` only | `TypedHygieneCheck` over 48 non-empty prefixes (42 `Typed*`, 4 `Pure*`, `Percolator.Core.Kernels.Specs.`, `Percolator.Verify.KernelSpecs.`; syntactic heuristic with known false negatives); no `sorry`, `native_decide` or `bv_decide` tactic in `Percolator/`. `decide +kernel` is used in 4 files (see `PROOFS.md` §3). |
| `lean-svm` pin | `9d624a28b0ecfdf946711013b942723acfaaee23` | Agave, SPL Token v1, PDA derivation. |
| `--certify` | 11 targets (9 production + 2 fixtures) in `scripts/build-and-test.sh` | Lowering, optimization and refinement checks, plus a check of the emitted ELF layout/bytes against the assembler's own output. `Lower`, the assembler and `emitElf` remain in the TCB; no `CertifiedElfBinding` / `StaticProgramEquiv` theorem instantiates the production `.so` files yet. |
| `TypedWorld` assumptions | Structure fields | Concrete off-curve PDA, scoped seed uniqueness, signer policy. |
| Companion CPI contracts | Hypotheses of Tier-C/D theorems | `CoreInsDepositCpiContract`, `LpTrace` (hypotheses). `CalleeHardening` is a proven conclusion (`calleeLinkFacts`); `typed_proofD_calleeLinked_cash_floor` is a pure `LpPool`/`LpTrace` model result conjoined with it. `CalleeLink` gaps: **b1–b3** — legacy `calleeLinkedCpiHandler` passes `id` for clock/rent/`isExecutable` sysvars, only the `Full` handler copies them; **b5** — `commitOneCpiAccount` patches only the original `dataLen` plus lamports, not realloc/owner changes. |
| SPL quote mint | Deployment fact | Classic SPL Token v1. See the freeze-authority boundary below. |
| Upgrade authority | **Outside every theorem** | No loader or upgrade-authority statement appears in `Typed*`/`Pure*`. |

The default `handleInitDex` policy (`allowFreeze = 0`) rejects any quote mint with a freeze authority.
`allowFreeze = 1` opts into mints such as USDC. Their freeze authority can freeze the vault and block transfers.
`FreezeAccount` on the vault falls outside `SplTokenV1AcctRule`, the reduced rule used by the trace model.
[InitDex mint checks](Percolator/Core/SimpleOps.lean#L34)

### 1.3 Global assumptions every Tier-A statement carries

The initial state satisfies `w.Inv`, which covers the five DEX counters, SPL vault backing, `MktGlobalInv`,
and `PflMmExact`. A clean, successful `InitDex` establishes it. The Agave trace supplies `VaultScopedTrace`,
which covers the slot-zero DEX seeds for successful outflow opcodes. `TypedWorld` certifies uniqueness in
that domain and uses the concrete Ed25519 off-curve predicate. The concrete world checks all 256 bumps
for its DEX against SHA-256. [`TypedChainComposition`](Percolator/Verify/TypedChainComposition.lean)

`TypedChainFullInvAt` adds finite portfolio and market sums to `w.Inv`. It excludes unfunded live portfolios
in a state satisfying it. Matched deltas across all successful Core opcodes remain an open proof obligation.
[`TypedChainSums`](Percolator/Verify/TypedChainSums.lean)

---

## 2. Invariant catalog

| # | Invariant | Backing theorem(s) | Tier | Not covered / caveat | Test |
|---:|---|---|---|---|---|
| 1 | **5-bucket custody:** `C + I + R + F + B = V ≤ SPL vault`; surplus never decreases. (`V ≤ T`, not `=`: unsolicited transfers only add.) | [`TypedComposition.vault_never_insolvent`](Percolator/Verify/TypedComposition.lean#L68), [`TypedComposition.programAgaveTrace_vault_never_insolvent`](Percolator/Verify/TypedComposition.lean#L101) | A | — | all LiteSVM suites |
| 2 | **No unauthorized outflow:** vault balance falls only on `Op 7, 9, 12, 21, 25`; exact inflow/outflow telescoping, `unauthorisedOut = 0`. | [`TypedComposition.no_unauthorized_outflow`](Percolator/Verify/TypedComposition.lean#L76), [`TypedComposition.bounty_not_claimable`](Percolator/Verify/TypedComposition.lean#L90), [`TypedCompanionSuite.core_outflow_ops_exhaustive`](Percolator/Verify/TypedCompanionSuite.lean#L1390) | A | Per-account balance monotonicity and the exact "six events without your signature" list are not whole-trace theorems. | `boring_*` |
| 3 | **Per-market invariant** `MktGlobalInv`: ADL indices `≤ ADL_ONE`, `maxFrontBps ≤ 10_000`, **PotMutex** `realizedPool = 0 ∨ insFronted = 0`, `maxFrontBps = 0 → insFronted = 0`, resolved ratio ≤ 1; per-portfolio `PflMmExact`. | [`TypedComposition.programAgaveTrace_preserves_globalInv`](Percolator/Verify/TypedComposition.lean#L55), [`TypedComposition.waveHandlers`](Percolator/Verify/TypedComposition.lean#L47) (23/23 handlers, zero hypotheses) | A | The exact wrapping front-counter identity `insFronted + cumRepaid = cumFronted` is a kernel-level fact (`creditMarketFromLoser_spec`, `realizeFrontedPnl_spec`), not a separate whole-trace theorem here. | `boring_*` |
| 4 | **Frozen authorities:** `Dex.quoteMint`, `vaultPda`; per-market `oracleAuth`, `insuranceAuth`, `bufferAuth`, `rewardRecipient` never change (or the market is retired). | `w.Frozen` (= `AuthFrozen`) in [`TypedComposition.programAgaveTrace_preserves_globalInv`](Percolator/Verify/TypedComposition.lean#L55) | A | Program bytecode immutability is not modeled. | — |
| 5 | **Frozen market rules (F-03):** the 10 fields `imBps, mmBps, liqFeeBps, tradeFeeBps, maxMoveBps, maxOi, minMm, fundingCfg, maxStaleness, maxFrontBps` never change across all 24 live opcodes (or the market is retired). 24 live opcodes `0,2,4–14,16,17,19,21–28`; the rest rejected. | [`TypedFrozenAndGenesis.market_rules_frozen_trace_unconditional`](Percolator/Verify/TypedFrozenAndGenesis.lean#L117), [`TypedFrozenAndGenesis.live_code_iff_not_dead`](Percolator/Verify/TypedFrozenAndGenesis.lean#L23), [`TypedFrozenAndGenesis.all_opcodes_dispatched_and_covered`](Percolator/Verify/TypedFrozenAndGenesis.lean#L29) | A | — | — |
| 6 | **Genesis is reachable (F-02, non-vacuity):** from a clean pre-genesis chain, one `Op 0` step establishes `w.Inv`; all later traces preserve it. | [`TypedGenesisReachable.genesis_initDex_establishes_globalInv`](Percolator/Verify/TypedGenesisReachable.lean#L1040), [`TypedGenesisReachable.from_genesis_initDex_agaveTrace_preserves_globalInv`](Percolator/Verify/TypedGenesisReachable.lean#L1051) (symbolic, no `decide +kernel`), [`TypedWindDownAndLiveness.initDex_requires_preallocated_account`](Percolator/Verify/TypedWindDownAndLiveness.lean#L780) | A | `Op 0` needs a preallocated Dex account. | — |
| 7 | **Oracle authority & clamp:** only the stored `oracleAuth` (signing) may update, on an active market with a strictly newer slot; price change ≤ `markPrice·eff/10⁴`; `dt = 1` halves `maxMoveBps` only when `maxMoveBps > 1`, `dt ≥ 2` allows the full value (censorship bounds cover price loss only, not funding; the compiled-handler link now binds `mkt` via `UpdateOracleAccs.unpack`); buffers/insurance/authorities untouched. | [`TypedSimpleSpecs.handleUpdateOracle_spec`](Percolator/Verify/TypedSimpleSpecs.lean#L437), [`TypedOracleAdapterSpecs.core_op4_oracle_auth_and_clamp`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L36), [`TypedCensorshipBounds.compiled_handleUpdateOracle_effMaxMove_matches`](Percolator/Verify/TypedCensorshipBounds.lean#L205) | D / C | [`TypedCoreExactRules.handleUpdateOracle_funding_and_snap`](Percolator/Verify/TypedCoreExactRules.lean#L489) proves the combined `|Δprice| + fundE6` clamp and, for `¬empty ∧ fundingCfg ≠ 0`, the exact birth-frozen rate / 720,000-slot (80h) cap `funding.toNat ≤ pre.markPrice.toNat * (((pre.fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * min (s.slot - pre.lastOracleSlot).toNat 720000) / (10^6 * 72000)`. Core uses one `mulDiv64` floor over `oldPrice · (maxFund8hBps · 100) · dtCap / (10^6 · 72000)`, then takes the minimum with the remaining move budget. It also proves empty-market snap and the exact `kLong`/`kShort` update. Caveat: funding is forced to zero only when `fundingCfg = 0` or all four of `oiLong, oiShort, rawBasisLong, rawBasisShort` are 0 (one-sided zero OI does **not** zero funding). A hostile creator's oracle can still move at the clamp speed. | — |
| 8 | **Censorship survival** (`mm = 1000`, `liqFee = 50`, window starting at gap ≥ 2): safe for **K = 71** at `m = 25`, **89** at `m = 20`, **149** at `m = 12`, **224** at `m = 8`; each tight — a legal schedule breaks it at `K + 1` (72/90/150/225). | [`TypedCensorshipBounds.censorship_schedule_m25_exact`](Percolator/Verify/TypedCensorshipBounds.lean#L416), [`TypedCensorshipBounds.censorship_schedule_m20_exact`](Percolator/Verify/TypedCensorshipBounds.lean#L424), [`TypedCensorshipBounds.censorship_schedule_m12_exact`](Percolator/Verify/TypedCensorshipBounds.lean#L432), [`TypedCensorshipBounds.censorship_schedule_m8_exact`](Percolator/Verify/TypedCensorshipBounds.lean#L440), `_tight` variants, generic [`TypedCensorshipBounds.window_survival`](Percolator/Verify/TypedCensorshipBounds.lean#L400) | C | Tight only for these parameters; other `(m, mm, liq)` need the generic theorem. `decide +kernel` side conditions. | — |
| 9 | **Margin firewall, 5 moves:** given `maxMoveBps ≤ 1500` and `k5MoveBps ≤ mmBps` (enforced by `handleCreateMarket`, `SimpleOps.lean` L102–106), a leg's `lockedMm` covers its ceil-rounded loss over any 5 clamped price+funding moves, on unreduced and reduced (`raw ≤ 1000·oi`) sides, zero `hHead`. | [`TypedAdlSafety.reduced_adl_five_move_keeper_firewall_zero_hHead`](Percolator/Verify/TypedAdlSafety.lean#L613) | C | Pure-`Nat` formulas; tied to compiled kernels by [`TypedAdlSafety.effQtyCeil_core_refines`](Percolator/Verify/TypedAdlSafety.lean#L789), [`TypedAdlSafety.winnerGainK_core_refines`](Percolator/Verify/TypedAdlSafety.lean#L801), [`TypedAdlSafety.effQtyCeil_core_covers_true_notional`](Percolator/Verify/TypedAdlSafety.lean#L811). No single chain theorem. | `boring_50`, `boring_51`, `boring_62` |
| 10 | **ADL rounding & `ADL_MIN`:** unreduced side exact; reduced side round-trip bleed ≤ 1 k-unit per raw; funding overcharge ≤ 10 % of honest charge at `fundE6 = 1`, ≤ `eff/10⁷` settlement units per update; post-ADL kernels keep `adl ≥ ADL_MIN`. | [`TypedAdlSafety.applySidePay_usd_roundtrip_bleed_bound`](Percolator/Verify/TypedAdlSafety.lean#L262), [`TypedAdlSafety.gain_le_loss_le_gain_add_one`](Percolator/Verify/TypedAdlSafety.lean#L224), [`TypedCensorshipBounds.active_funding_overcharge_bounded`](Percolator/Verify/TypedCensorshipBounds.lean#L868), [`TypedCensorshipBounds.postAdl_open_preserves_adl_min`](Percolator/Verify/TypedCensorshipBounds.lean#L658), [`TypedCensorshipBounds.postAdl_close_preserves_adl_min`](Percolator/Verify/TypedCensorshipBounds.lean#L825), [`TypedCensorshipBounds.sideCapAndRedU64_spec`](Percolator/Verify/TypedCensorshipBounds.lean#L689) | C / D | | `boring_52`, `boring_62` |
| 11 | **`ADL_MIN = 1_000_000` wind-down branch** (`TradeAndLiqOps.lean` L393–407): a bankruptcy that would shrink a side past 1000:1, or take all matched OI while same-side legs remain (`eff == minOi && sameSideRem > 0`), switches mode-0 liquidation to `STATUS_WINDDOWN` and closes only the bankrupt leg. | [`TypedLiqPhases.liq_mode0_phase_preserves`](Percolator/Verify/TypedLiqPhases.lean#L164) (the branch preserves `MktGlobalInv`, authorities, conservation, `PflMmExact`) | D | Compiled mode-0 `handleLiquidate` either winds down (closing only the liquidated leg) or keeps the `ADL_MIN` healthy-leg invariant: [`TypedCoreExactRules.handleLiquidate_active_preserves_adl_min_or_winddown`](Percolator/Verify/TypedCoreExactRules.lean#L989) (not guarded: the opposite side when the liquidated side is fully drained, `eff = minOi ∧ sameSideRem = 0`). The exact trigger predicate is part of that dichotomy, not a stand-alone ⇒ statement. `boring_62` covers a >1000:1 breach preserving the healthy same-side leg; no test found for the `eff == minOi` sub-case. | `boring_62` |
| 12 | **Waterfall & buffer:** loss order own-profit → free collateral → own `lockedMm` → buffer `min(sf, buffer)` → wind-down on empty buffer; insurance repaid senior; insurance never pays bad debt directly. | kernel specs in `TypedKernelSpecs` (`settleFirewallLoss_spec`, `writeOffShortfall_spec`, `creditMarketFromLoser_spec`, `realizeFrontedPnl_spec`, `realizeWinnerPnl_spec`), frames [`TypedKernelInvMkt.settleAndRefreshLeg_preserves_inv`](Percolator/Verify/TypedKernelInvMkt.lean#L909), [`TypedKernelInvMkt.creditMarketFromLoser_preserves_mktInv`](Percolator/Verify/TypedKernelInvMkt.lean#L67) | D | Whole-trace `MarketPnlSolvent` is **not** proven: [`TypedPnlSolvent.settled_positive_pnl_counterexample`](Percolator/Verify/TypedPnlSolvent.lean#L163), [`TypedPnlSolvent.uncovered_settlement_counterexample`](Percolator/Verify/TypedPnlSolvent.lean#L649), [`TypedPnlSolvent.winddown_close_counterexample`](Percolator/Verify/TypedPnlSolvent.lean#L682). Kernel preservation under premises: [`TypedPnlSolvent.kernel_settle_preserves_pnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean#L480). | `boring_45`–`49`, `boring_55` |
| 13 | **Per-leg `lockedMm` isolation:** margin sync on one leg leaves other legs' `lockedMm` unchanged. | [`TypedKernelInvPfl.syncLegMargins_preserves_lockedMm`](Percolator/Verify/TypedKernelInvPfl.lean#L62), [`TypedKernelInvPfl.pflMmExact_iff_read`](Percolator/Verify/TypedKernelInvPfl.lean#L1006), [`PureKernels.pureSyncLegMargins_other_legs_lockedMm_unchanged`](Percolator/Verify/PureKernels.lean#L680) | D / E | | `boring_50` |
| 14 | **Cross-market isolation** of a market `m1` and a victim portfolio under hostile dispatch and external steps, relative to an `AccDb`/`M2Op` model. | [`TypedProofBAndD.typed_proofB_cross_market_isolation`](Percolator/Verify/TypedProofBAndD.lean#L112) | C | Byte-to-model link (`hLink`), model solvency and `foldApply` success are hypotheses; the model is not the whole program. | `boring_50` |
| 15 | **Liquidation:** flat-capped fee `min(maxFee, freeCap + lockedMm)` with exact SPL transfer; every active non-flat leg refreshed in the current slot (`checkAllLegsFreshLoop`) before fee/takeover. | [`TypedTradeAndLiqSpecs.handleLiquidate_spec`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L622), [`TypedTradeAndLiqSpecs.checkAllLegsFreshLoop_snapshot`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L312), [`TypedLiqPhases.liqFeeBlock_spec`](Percolator/Verify/TypedLiqPhases.lean#L535); pure [`PureLiquidateAndWindDown.pureOp12Liquidate_fee_exact`](Percolator/Verify/PureLiquidateAndWindDown.lean#L645), [`PureLiquidateAndWindDown.pureOp12Liquidate_anti_selective_all_active_legs_fresh`](Percolator/Verify/PureLiquidateAndWindDown.lean#L625) | D / E | Below-maintenance trigger and exact fee: [`TypedCoreExactRules.handleLiquidate_trigger_and_exact_fee`](Percolator/Verify/TypedCoreExactRules.lean#L2263); healthy victims rejected: [`TypedCoreExactRules.handleLiquidate_rejects_healthy_victim`](Percolator/Verify/TypedCoreExactRules.lean#L2385); sibling freshness from the pre-state: [`TypedCoreExactRules.op12_anti_selective_sibling_fresh`](Percolator/Verify/TypedCoreExactRules.lean#L2973). | `boring_57` |
| 16 | **Trade:** both owners sign and portfolios differ; opening IM checks after crediting both legs; matcher quote bounds and signed `limitPrice`. | [`TypedTradeAndLiqSpecs.handleTrade_spec`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L449), [`TypedTradeAndLiqSpecs.tradeCore_openImChecks`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L354), [`TypedTradeAndLiqSpecs.handleTradeWithMatcher_spec`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L1201), [`TypedTradeAndLiqSpecs.matcherLeg_valid`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L69); pure [`PureTradeCore.pureOp23MatcherBatch_intermediate_opening_leg_im_enforced`](Percolator/Verify/PureTradeCore.lean#L1768) | D / E | Per-handler, not whole-trace. Mode-0 open-arm spread band `imBps − mmBps`: [`TypedCoreExactRules.applyExecSpread_clamp_band`](Percolator/Verify/TypedCoreExactRules.lean#L3419), [`TypedCoreExactRules.tradeCore_mode0_spread_band`](Percolator/Verify/TypedCoreExactRules.lean#L3761), [`TypedCoreExactRules.handleTrade_open_arm_spread_band`](Percolator/Verify/TypedCoreExactRules.lean#L3831); exact fee formula [`TypedCoreExactRules.computeMarginReq_exact`](Percolator/Verify/TypedCoreExactRules.lean#L3390); Op 23 binds `limitPrice`/`buy`: [`TypedCoreExactRules.handleTradeWithMatcher_binds_limit_and_buy`](Percolator/Verify/TypedCoreExactRules.lean#L3207). On Op 23, `limitPrice ≠ 0` sets `allowWideClose = 1`, intentionally disabling the `imBps − mmBps` band on reduce-only closes (`boring_54`) in favor of the taker's signed `limitPrice`; mode-1 band (when `allowWideClose = 0`) and end-to-end trade-fee charge remain Core code + `boring_53`/`boring_54`. Ordering/MEV not covered. | `boring_53`, `boring_54` |
| 17 | **Wind-down exit.** Only `Op 7` needs the owner. | [Witnesses][exits] | B | See below. | [Tests][bo] |
| 18 | **Insurance — dead shares, signer, pricing, queued exit:** first deposit `> 1_000`, locks dead shares and donation; fresh receipt needs a signer; mint/burn at combined NAV; `cooldownSlots` and `withdrawDelaySlots` are bounded by `1_512_000` and the nonzero delay is bound into PDA seeds; `RequestWithdraw` (Op 4) and `CancelWithdraw` (Op 5) are owner-signed and do not burn shares. | [`TypedModuleMathAndIns.first_ins_deposit_locks_donation`](Percolator/Verify/TypedModuleMathAndIns.lean#L50), [`TypedModuleMathAndIns.insModule_deposit_fresh_receipt_requires_signer`](Percolator/Verify/TypedModuleMathAndIns.lean#L429), [`TypedModuleMathAndIns.insModule_init_pins_authorities`](Percolator/Verify/TypedModuleMathAndIns.lean#L352), [`TypedModuleMathAndIns.insModule_deposit_share_mint`](Percolator/Verify/TypedModuleMathAndIns.lean#L442), [`TypedModuleMathAndIns.insModule_withdraw_share_burn`](Percolator/Verify/TypedModuleMathAndIns.lean#L464), [`TypedInsuranceSpecs.compiled_withdraw_exact_payout`](Percolator/Verify/TypedInsuranceSpecs.lean#L1237), [`TypedInsuranceSpecs.compiled_requestWithdraw_locks_timer`](Percolator/Verify/TypedInsuranceSpecs.lean#L1289), [`compiled_cancelWithdraw_resets_start_slot`](Percolator/Verify/TypedInsuranceSpecs.lean#L1341) | D | | `boring_59`–`61`, `boring_63`, `boring_68` |
| 19 | **Insurance — legacy cash floor:** when `withdrawDelaySlots = 0`, immediately-withdrawable cash after an accepted deposit ≥ `(10⁴ − maxFrontBps)/10⁴` of it, minus the truncation term. | [`TypedModuleMathAndIns.insModule_compiled_late_deposit_cash_floor`](Percolator/Verify/TypedModuleMathAndIns.lean#L497), [`TypedProofBAndD.typed_proofD_calleeLinked_cash_floor`](Percolator/Verify/TypedProofBAndD.lean#L268) (pure `LpPool`/`LpTrace` model), [`TypedInsSlippageAndNoSat.ins_deposit_exact_truncation_floor`](Percolator/Verify/TypedInsSlippageAndNoSat.lean#L40) | D / C | Chain-level [`TypedChainComposition.typedChainTrace_late_depositor_ins_floor`](Percolator/Verify/TypedChainComposition.lean#L785) needs `HandlerInsDeposit` (undischarged). The floor does not make a delayed pool’s withdrawal immediate or uncapped. | `boring_68` |
| 20 | **Insurance — honest LP disclosures:** (a) on a `withdrawDelaySlots = 0` pool, cash-only exit `⌊burn·I/S⌋` **can forfeit the leaver's pro-rata claim on `F` mid-fronting**, accruing to remaining LPs and the 1,000 dead shares; (b) on a delayed pool, a matured request pays `min(⌊burn·I/S⌋, ⌊burn·exitCapPayout/pending⌋)` and burns all burned shares, where the request snapshots `⌊reqShares·(I + F)/S⌋`; for that compiled payout, `withdraw_exact_payout_nonzero` rules out `payout = 0` whenever `0 < S`, `burn·I ≥ S`, and, in delayed mode, `0 < pending` with `burn·exitCapPayout ≥ pending`; post-request new value stays with remaining/dead shares while downside is absorbed, while an ordinary repayment of already-snapshotted `F` is not new upside, and cancel/re-request can reset the snapshot only after another full delay; (c) minting truncation `1/(m+1)`: < 0.1 % only for `m ≥ 1,000`, < 0.01 % only for `m ≥ 10,000`; `handleDeposit` requires only `m > 0` (no `minShares` guard), so at `m = 1` up to ~50 % can be lost — check `m` off-chain. | [`TypedInsuranceSpecs.withdraw_cash_only_preserves_both`](Percolator/Verify/TypedInsuranceSpecs.lean#L153), [`compiled_requestWithdraw_locks_timer`](Percolator/Verify/TypedInsuranceSpecs.lean#L1289), [`compiled_cancelWithdraw_resets_start_slot`](Percolator/Verify/TypedInsuranceSpecs.lean#L1341), [`compiled_withdraw_timer_gate`](Percolator/Verify/TypedInsuranceSpecs.lean#L1232), [`compiled_withdraw_exact_payout`](Percolator/Verify/TypedInsuranceSpecs.lean#L1237), [`TypedModuleMathAndIns.insModule_withdraw_share_burn`](Percolator/Verify/TypedModuleMathAndIns.lean#L464), [`withdraw_exact_payout_nonzero`](Percolator/Verify/TypedInsuranceSpecs.lean#L1251), [`TypedInsSlippageAndNoSat.ins_deposit_exact_truncation_floor`](Percolator/Verify/TypedInsSlippageAndNoSat.lean#L40) | D / C | The capped residual retained by remaining/dead shares is deliberate anti-sandwich / risk-reward behavior, not a proven arithmetic leak. Zero-loss-per-LP-share under an honest keeper is **not** proven. | `boring_68` |
| 21 | **`NoSatLoss` arithmetic at `MAX_RAW = 10¹⁶`:** `rawB·dK ≤ (2⁶⁴−1)·(POS_SCALE·K_SCALE)` for `rawB ≤ MAX_RAW` iff `dK ≤ 18_446_744_073_709`; under `rawB ≤ 1000·oi`, iff `oi·dK ≤ 184_467_440_737_095_516_150_000_000`; compiled `mulDiv64CeilSat` is exact below these. | [`TypedInsSlippageAndNoSat.noSatLoss_of_maxRaw_and_priceDrift`](Percolator/Verify/TypedInsSlippageAndNoSat.lean#L122), [`TypedInsSlippageAndNoSat.noSatLoss_maxRaw_priceDrift_iff`](Percolator/Verify/TypedInsSlippageAndNoSat.lean#L128), [`TypedInsSlippageAndNoSat.noSatLoss_adl_oiDrift_iff`](Percolator/Verify/TypedInsSlippageAndNoSat.lean#L142), [`TypedInsSlippageAndNoSat.noSatLoss_concrete_bounds`](Percolator/Verify/TypedInsSlippageAndNoSat.lean#L160) | C | Arithmetic only. [`TypedChainComposition.typedChainTrace_noSatLoss_discharge`](Percolator/Verify/TypedChainComposition.lean#L1278) still assumes `rawBasis ≤ MAX_OI = 10¹³` and the undischarged `HandlerKRate`: **the `MAX_RAW` bound is not wired into the trace theorem.** | — |

---

### Wind-down exit witnesses

The `Op 14/10/26/13/16/17` steps take no signer. The exit witnesses assume block inclusion. A shortfall on
`Op 13` requires a fresh sibling, refreshed by `Op 10` if needed.

- The single-market and flat-sibling witnesses include an `Op 16` step with `totalPosPnl ≠ 0`. The two
  claim-containing witnesses require `posPnl.toNat < totalPosPnl.toNat` at `Op 17`.
  [Clear to withdraw](Percolator/Verify/TypedOutageExit.lean#L1430),
  [claim to withdraw](Percolator/Verify/TypedOutageExit.lean#L1588),
  [two-portfolio exit](Percolator/Verify/TypedOutageExit.lean#L1748),
  [constructive withdrawal](Percolator/Verify/TypedOutageExit.lean#L205)
- The live-OI `Op 13` witness assumes a non-losing leg and a stale oracle. The stale-oracle `Op 7` result
  is a handler-level spec. The separate final `Op 17` sweep witness assumes `posPnl = totalPosPnl` and nonzero
  `insuranceAuth` and `bufferAuth`. For a zero authority, orphan funds go to `rewardAccrued` if
  `rewardRecipient ≠ 0` or remain locked in that bucket (`boring_49`).
  [`Op 13` close](Percolator/Verify/TypedGeneralLiveness.lean#L1702),
  [`Op 7` withdrawal](Percolator/Verify/TypedGeneralLiveness.lean#L2395),
  [`Op 17` final sweep](Percolator/Verify/TypedGeneralLiveness.lean#L432)
- The two-market exit refreshes the sibling with `Op 10`. `TwoMktHyps` requires two zero-effective-exposure
  dead legs, with a settled sibling on a zero-OI side and a winding-down market with zero OI on both sides,
  one active leg, the user's raw basis equal to the whole side, zero opposite-side raw basis, and
  `totalPosPnl ≠ 0`. It also requires `lockOk` and `otherFlat`.
  [Two-market exit](Percolator/Verify/TypedMultiMarketOutageExit.lean#L1937)
- The separate wind-down reachability theorem starts with a Dex and reaches `Op 14` on an empty market.
  [Wind-down reachability](Percolator/Verify/TypedWindDownTrace.lean#L3550)

LiteSVM covers exit cases in `boring_45`–`boring_49`, `boring_55`, and `boring_57`.

---

## 3. Companion programs

Each companion is a standalone zero-key sBPF program; the specs are compiled-handler specs (Tier D) unless noted.

| Program | Invariant | Theorem |
|---|---|---|
| `OracleAdapter` | Init pins feed type, program, market and optional feed id (`nextCursor`-bound), caps `maxFeedAge ≤ MAX_ORACLE_STALENESS` (`boring_66`), and rejects 60B+ PythV2 init with zero `feedId` (`OErr.badFeedId`); crank checks pinned program, market and feed id (`nextCursor`-bound) before the update CPI; Op 5 `CrankMany` runs the same owner, magic, non-dup, program, market and feed-id checks for every group binds each group's PDA account to its own adapter (`sha256` PDA check over pinned descriptors, `306`), with the groups chained by cursor and state from the handler prefix to the CPI and each group's metas pinned to its market and PDA, and issues one CPI to `percProg` with data byte 27 and 2k accounts (the record j contents and whole-instruction equivalence with k × Op 1 are test-checked byte-for-byte in Suite 20, not proved). Hybrid horizon and base clock are **helper-level only** (`prepareHybridBase`; not linked to `lastOracleSlot` or `Op 14`). | [`TypedOracleAdapterSpecs.oracleAdapter_init_pins_feed_and_market`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L172), [`TypedOracleAdapterSpecs.oracleAdapter_crank_respects_pin_and_auth`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L92), [`TypedOracleAdapterSpecs.oracleAdapter_init_pythV2_rejects_zero_feedId`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L208), [`TypedOracleAdapterSpecs.oracleAdapter_crankGroup_respects_pin_and_auth`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L411), [`TypedOracleAdapterSpecs.oracleAdapter_crankMany_respects_pin_and_auth`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L743), [`TypedOracleAdapterSpecs.oracleAdapter_crankMany_chain_to_cpi`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L629), [`TypedOracleAdapterSpecs.oracleAdapter_crankMany_cpi_target_and_shape`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L762), [`TypedOracleAdapterSpecs.oracleAdapter_dispatch_live_opcodes`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L779), [`TypedOracleAdapterSpecs.oracleAdapter_init_maxFeedAge_capped`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L219), [`TypedCompanionFixes.oracleAdapter_hybrid_ah_horizon_bounded`](Percolator/Verify/TypedCompanionFixes.lean#L270), [`TypedCompanionFixes.oracleAdapter_carry_preserves_base_clock`](Percolator/Verify/TypedCompanionFixes.lean#L316) |
| `EwmaOracle` | Init authority pins, crank price/horizon checks, and settle guards. | [Specs](#ewmaoracle) |
| `Matcher` | Config needs authority; caller checks, return header and per-leg fill/spread bounds (it does not read `limitPrice`). There is **no caller check** in `Matcher`, and the notional-weighted discount theorem is a pure arithmetic mirror (the scan's sum-of-`cappedFill·mark` meaning is unproved) | [`TypedMatcherSpecs.matcher_config_requires_authority`](Percolator/Verify/TypedMatcherSpecs.lean#L992), [`TypedMatcherSpecs.matcher_match_return_header_and_bounds`](Percolator/Verify/TypedMatcherSpecs.lean#L1324), [`TypedCompanionFixes.matcher_notional_weighted_discount_bound`](Percolator/Verify/TypedCompanionFixes.lean#L18), [`TypedCompanionStrengthened.matcher_match_binds_allowed_and_notional_spread`](Percolator/Verify/TypedCompanionStrengthened.lean#L1189) |
| `LimitMatcher` | Place needs owner signer; fill checks `lpPfl` and caller; trigger price sound; `CrankTrailing` requires `STATUS_ACTIVE` (`boring_66`). OCO sibling clearing is **helper-level only** (`limitMatcher_oco_sync_reduces_sibling`); `limitMatcher_oco_fill_cancels_sibling` only shows an inactive slot makes `tryFillOrderSlot` a no-op and is **not** evidence of sibling clearing; `InitBook` has no theorem | [`TypedCompanionSuite.limitMatcher_place_requires_owner_signer`](Percolator/Verify/TypedCompanionSuite.lean#L104), [`TypedCompanionSuite.limitMatcher_match_checks_lpPfl_and_caller`](Percolator/Verify/TypedCompanionSuite.lean#L222), [`TypedCompanionSuite.limitMatcher_trigger_price_sound`](Percolator/Verify/TypedCompanionSuite.lean#L310), [`TypedCompanionFixes.limitMatcher_crankTrailing_requires_active`](Percolator/Verify/TypedCompanionFixes.lean#L463), [`TypedCompanionStrengthened.limitMatcher_oco_sync_reduces_sibling`](Percolator/Verify/TypedCompanionStrengthened.lean#L1901) |
| `OracleAmmMatcher` | Init pins `lpPfl` and authorities; config-needs-authority theorem has untied witnesses (the program has no config opcode); fills bounded; stale/invalid/over-wide feeds cannot reach the quote stores (blackout fails closed); increasing fills use the exact quantity cap and price band, and (#59) every risk-increasing fill must keep `lpPfl.totalIm + max(ceil(fillNotional·imBps/10⁴), minMm) ≤ equity/10`, with `imBps` and `minMm` pinned from the market at Init and `totalIm`/`imBps`/`minMm`/equity all read at the quote's entry state (reducing fills are never capped) | [`TypedOracleAmmSpecs.oracleAmm_init_pins_lpPfl_and_authorities`](Percolator/Verify/TypedOracleAmmSpecs.lean#L172), [`TypedOracleAmmSpecs.oracleAmm_config_requires_authority`](Percolator/Verify/TypedOracleAmmSpecs.lean#L241), [`TypedCompanionSuite.oracleAmm_blackout_fail_closed`](Percolator/Verify/TypedCompanionSuite.lean#L545), [`TypedCompanionSuite.oracleAmm_nonReducing_clamp_exact`](Percolator/Verify/TypedCompanionSuite.lean#L410), [`TypedCompanionStrengthened.oracleAmm_match_enforces_paused_allowed_and_caps`](Percolator/Verify/TypedCompanionStrengthened.lean#L534), [`TypedOracleAmmSpecs.ammImEntryCap`](Percolator/Verify/TypedOracleAmmSpecs.lean#L85) |
| `PercolatorVault` | Authority pins, receipt signer, feed age, and margin. | [Specs](#percolatorvault) |
| `RewardModule` | Authority pins, virtual bid cap, and mint extension policy. | [Specs](#rewardmodule) |
| `InsuranceModule` | See rows 18–20 | `TypedModuleMathAndIns`, `TypedInsuranceSpecs` |

### EwmaOracle

- Init pins authorities. The crank specs bound price and horizon and bind the price passed to CPI.
  [Init](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L491),
  [crank clamp and horizon](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L371),
  [crank CPI price](Percolator/Verify/TypedCompanionStrengthened.lean#L497)
- Successful `TriggerSettle` requires `STATUS_ACTIVE` and checks Pyth V2 `publishTime` against the clock,
  using `min(settleMaxAge, maxFeedAge)` for past quotes and 30 seconds of future tolerance (`boring_67`).
  [`TriggerSettle` theorem](Percolator/Verify/TypedCompanionFixes.lean#L540)
- Terminal-state monotonicity remains open. `ewmaOracle_terminal_monotonic` only exposes a state byte and
  a settled-price read. [Terminal-state specification](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L535)

### PercolatorVault

- Init pins authorities, a fresh receipt needs a signer, and AMM slots enforce `1 ≤ maxFeedAge ≤ 300`
  (`boring_66`). The margin helpers equal the Core kernels.
  [Init](Percolator/Verify/TypedCompanionSuite.lean#L894),
  [receipt signer](Percolator/Verify/TypedCompanionFixes.lean#L388),
  [AMM feed age](Percolator/Verify/TypedCompanionFixes.lean#L479),
  [margin helpers](Percolator/Verify/TypedFrozenAndGenesis.lean#L231)
- The compiled withdrawal pays `floor(burn × (capital + lockedMm) / totalShares)`, where `lockedMm`
  is the portfolio's total locked maintenance margin. Core requires enough free `capital` for the payout
  and enough total capital after the payout to cover `totalIm`. The NAV theorem has untied witnesses.
  [Withdrawal handler](Percolator/PercolatorVault.lean#L1225),
  [NAV bounds](Percolator/Verify/TypedCompanionSuite.lean#L791)
- **10% entry / 20% exit hysteresis band (#59).** New risk enters only at `totalIm ≤ equity/10`
  (post-takeover check in `VaultTakeoverLiquidate`, and `requireAmmImEntryCap` on risk-increasing AMM fills).
  A paying `WithdrawVault` must leave `totalIm ≤ equity/5` (#52 F14a, unchanged), and a zero-payout dust burn
  skips that gate. Pure theorem: from `totalIm ≤ equity/10`, any `payout ≤ equity/2` passes the exit gate
  (tight at equality). Limits: the takeover check is on the post-state, but the AMM cap is a pre-fill
  estimate at `max(mark, feed)`. It charges the IM Core settles per leg, `max(linearIm, minMm)`, with the
  market's `minMm` pinned in the slot at Init (charged on every increasing fill, so it over-counts on a leg
  already above the floor). Core's trade fee and ADL dust are not charged and can land a fill marginally
  above 10%.
  The headroom is aggregate and first-come: once withdrawals reach the 20% gate, later LPs wait for risk to
  come off. Core's `WithdrawCollateral` gate still applies, and adverse price moves after entry can erode the
  band. The compiled AMM conjunct (`AmmImEntryCap` inside `AmmRiskCaps`) is stated over the entry state's
  own `lpPfl.totalIm`, slot `imBps`, slot `minMm` and equity. The dust path is proved on the handler:
  `pv_dust_burn_exit_gate_passes` shows the gate (`pvRequireExitGate`) with a zero payout succeeds and changes
  nothing for every `totalIm`, and `WithdrawChecks` shows a zero queued payout ends in the state right after
  the receipt bookkeeping (no Core CPI ran), while a positive payout must pass the gate on the final state for
  the handler's own `vaultPfl` account. Not mechanized: that the handler's earlier writes (vault, receipt,
  owner lamports) leave `vaultPfl` untouched, and the NAV-load input state is an untied witness (as before).
  No LiteSVM test reaches the zero-payout dust path.
  [dust-burn gate lemma](Percolator/Verify/TypedCompanionSuite.lean#L696),
  [Withdraw exit-gate theorem](Percolator/Verify/TypedCompanionSuite.lean#L791),
  [Headroom theorem](Percolator/PercolatorVault.lean#L376),
  [on-chain guard form](Percolator/PercolatorVault.lean#L386),
  [AMM entry cap](Percolator/OracleAmmMatcher.lean#L909)

### RewardModule

- Init pins authorities via `parseIxOnly`. `computeVirtBidsU64` rejects results above `MAX_VIRT_BIDS`
  (`boring_66`). Deposit/claim conservation is an arithmetic theorem.
  [Init](Percolator/Verify/TypedRewardModuleSpecs.lean#L1242),
  [bid cap](Percolator/Verify/TypedCompanionFixes.lean#L443),
  [deposit/claim arithmetic](Percolator/Verify/TypedRewardModuleSpecs.lean#L772)
- The Token-2022 mint check reuses the verified `LeanSVM.Token2022` SDK TLV walk to reject unsafe mint
  extensions. `boring_67` exercises this policy.
  [Mint check](Percolator/RewardModule.lean#L410),
  [compiled extension rejection theorem](Percolator/Verify/TypedCompanionFixes.lean#L623)

---

## 4. Known non-guarantees

- Oracle honesty, transaction ordering/MEV, market-maker price quality, fee-recipient fairness, and counterparty availability on a live market are out of scope (see [`README.md`](README.md)).
- Whole-trace market PnL solvency, "full payout at any refreshed snapshot", honest-keeper zero-loss-per-share, a general bounded-transaction exit theorem, and program immutability are **not** proven in the Typed stack ([`PROOFS.md` §8](PROOFS.md)).
- `HandlerInsDeposit` and `HandlerKRate` are not discharged; chain theorems that name them are conditional.
- Five companion handlers still lack compiled specs. They are `LimitMatcher.InitBook`,
  `PercolatorVault.SetVaultMatcher`, `PercolatorVault.VaultTakeoverLiquidate`, `RewardModule.StartEpoch`,
  and `RewardModule.SettleEpoch`.
- **Partial-ADL dust legs:** a mode-0 liquidation that stays `STATUS_ACTIVE` can leave sub-1-lot opposite legs with `legCloseCap = 0` that neither `mode = 1` nor `Op 13` can close until wind-down or until added size restores a non-zero cap (see [`PROOFS.md` §8](PROOFS.md); deleting `cap = 0` legs on `STATUS_ACTIVE` without reducing `oi` would inflate `adl` and healthy bystanders' `effQty`/`MM`).
- Commit `cac0572` records 69/69 release tests passing (66 `boring_*` through `boring_67` and 3 `companion_*`).
  The other gates are `lake build --wfail`, `TypedHygieneCheck` (48/48 namespaces,
  0 unconstrained existentials), certification of 11/11 sBPF v3 ELFs, and 18/18 LiteSVM suites.

[custody]: PROOFS.md#51-tier-a--agave-traces-with-vault-seed-coverage
[exits]: #wind-down-exit-witnesses
[bo]: svm-runner/src/boring_tests.rs
