# `percolator-lean` Verification & TCB Reference

What is machine-checked about the compiled program, what each theorem actually assumes, and what is **not** proven. Metrics, names, line anchors and theorem statements were re-read from the tree at current `main`; every backticked identifier was grepped against `Percolator/` and the pinned `lean-svm`. Nothing was built or executed for this revision. Theorem links point at the declaration line in the source.

- Product-facing summary: [`README.md`](README.md)
- Invariant & threat-model catalog: [`INVARIANTS.md`](INVARIANTS.md)
- Account layouts, opcodes, build/test commands: [`ARCHITECTURE.md`](ARCHITECTURE.md)

---

## 1. Proof tiers (read this before any theorem name)

Every claim in this repository belongs to exactly one tier. A theorem is never described with a stronger tier than the one below.

| Tier | Meaning | Modules | Hypotheses you must accept |
|---|---|---|---|
| **A. Chain invariant** | Compiled Core traces with vault seed coverage. | See §5.1. | `w.Inv`, `VaultScopedTrace`. |
| **B. Constructive liveness witness** | An explicit transaction sequence is built on the compiled `Core.dispatch` and shown to succeed, from stated preconditions. These prove an exit **exists**, not that every state admits one. | [`TypedWindDownAndLiveness`](Percolator/Verify/TypedWindDownAndLiveness.lean), [`TypedWindDownTrace`](Percolator/Verify/TypedWindDownTrace.lean), [`TypedOutageExit`](Percolator/Verify/TypedOutageExit.lean), [`TypedGeneralLiveness`](Percolator/Verify/TypedGeneralLiveness.lean), [`TypedMultiMarketOutageExit`](Percolator/Verify/TypedMultiMarketOutageExit.lean) | Per-theorem account/leg preconditions (listed in §6.4). |
| **C. Conditional chain theorems and explicit bounds** | Either a chain theorem that still takes a named hypothesis, or an arithmetic/pure-`Nat` bound whose link to the chain is only by hypothesis. | [`TypedChainComposition`](Percolator/Verify/TypedChainComposition.lean) (`HandlerInsDeposit`, `HandlerKRate`), [`TypedInsSlippageAndNoSat`](Percolator/Verify/TypedInsSlippageAndNoSat.lean), [`TypedCensorshipBounds`](Percolator/Verify/TypedCensorshipBounds.lean), [`TypedAdlSafety`](Percolator/Verify/TypedAdlSafety.lean), [`TypedPnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean), [`TypedProofBAndD`](Percolator/Verify/TypedProofBAndD.lean) | See §6; `HandlerKRate` and `HandlerInsDeposit` are **not discharged anywhere** in the tree. |
| **D. Compiled single-handler / companion specs** | Exact input→output specs of one compiled handler (`SolanaM` / `SvmState`), or one compiled companion program. No claim about sequences. | `Typed*Specs`, `TypedTradeAndLiqSpecs`, `TypedKernelSpecs`, `TypedKernelInv*`, `TypedLiq*`, `Typed*Wire*`, [`TypedCompanionSuite`](Percolator/Verify/TypedCompanionSuite.lean), [`TypedCompanionFixes`](Percolator/Verify/TypedCompanionFixes.lean), [`TypedCompanionStrengthened`](Percolator/Verify/TypedCompanionStrengthened.lean) | The handler's own parse/alias/stack-room premises. |
| **E. Pure model** | Theorems about a mathematical model of the kernels (`Nat`/lists), not the bytecode. | `PureKernels`, `PureTradeCore`, `PureLiquidateAndWindDown`, `PureChainInvariants` | The model is faithful; it is **not** linked to the compiled code except where a Tier-D spec says so. |

**Not proven anywhere in the Typed stack** (older documentation claimed these; they are listed in §8 so nobody relies on them):
whole-trace `MarketPnlSolvent` preservation for all 23 opcodes; "full payout at any refreshed snapshot"; "zero loss per LP share under an honest keeper" as a chain theorem; the honest-keeper `NoSatLoss` at post-ADL `rawBasis` up to `MAX_RAW`; a general (non-witness) `≤ activeLegs₀ + 4` outage-exit theorem; frozen-bytecode (loader / upgrade-authority) lifts.

---

## 2. Measured scale (current `main`)

| Component | Files | Lines (`wc -l`) |
|---|---:|---:|
| Typed Core, [`Percolator/Core/`](Percolator/Core) (`Dispatch` 66, `Kernels` 1,194, `SimpleOps` 367, `TradeAndLiqOps` 792, `VaultOps` 274) | 5 | **2,693** |
| [`Percolator/Layout.lean`](Percolator/Layout.lean) (ABI layouts, constants) | 1 | **465** |
| [`Percolator/TypedAccounts.lean`](Percolator/TypedAccounts.lean) (typed codecs) | 1 | 292 |
| 8 production companions (`InsuranceModule` 614, `Matcher` 387, `LimitMatcher` 808, `OracleAmmMatcher` 1,152, `OracleAdapter` 843, `EwmaOracle` 541, `PercolatorVault` 1,217, `RewardModule` 1,073) | 8 | **6,635** |
| Test fixture `EvilMatcher.lean` | 1 | 94 |
| `Percolator/Verify/Typed*.lean` | 45 | 70,502 |
| `Percolator/Verify/Pure*.lean` | 4 | 4,925 |
| **Typed + Pure proof stack** | **49** | **75,427** |

- **Audited namespaces:** [`TypedHygieneCheck`](Percolator/Verify/TypedHygieneCheck.lean) runs `LeanSVM.Verify.Hygiene.auditNamespace` over **48 non-empty prefixes**: 42 `Percolator.Verify.Typed*.` modules + 4 `Percolator.Verify.Pure*.` modules + `Percolator.Core.Kernels.Specs.` + `Percolator.Verify.KernelSpecs.` (the 7 helper lemmas in [`TypedKernelSpecs`](Percolator/Verify/TypedKernelSpecs.lean)). There are 45 `Typed*` files (44 audited + `TypedHygieneCheck` itself); the two empty prefixes `TypedKernelSpecs.` / `TypedKernelInvMkt.` were removed.
- **Theorem count (source grep, not an audit figure):** 2,619 line-initial `theorem`/`lemma` declarations in the 49 Typed/Pure files, plus 124 `audit_alias` theorems in [`TypedAuditIndex`](Percolator/Verify/TypedAuditIndex.lean). The hygiene check reports pass/fail per prefix and does not print a count; this repository does not claim an "audited theorem count".
- [`Percolator/Verify/HygieneCheck.lean`](Percolator/Verify/HygieneCheck.lean) is a one-line re-import of `TypedHygieneCheck`; the root [`Percolator.lean`](Percolator.lean) imports `TypedHygieneCheck` and `TypedCompanionFixes`.

---

## 3. Build-time hygiene

The Lean 4 kernel (`leanprover/lean4:v4.36.0`) checks every proof on top of `LeanSVM.Verify` from the pinned
`lean-svm` revision `9d624a28b0ecfdf946711013b942723acfaaee23`.
[Lake configuration](lakefile.toml), [resolved manifest](lake-manifest.json)

- `auditNamespace` over the 48 non-empty namespaces fails `lake build` on any transitive axiom outside `[propext, Classical.choice, Quot.sound]` (private theorems included) and runs a syntactic unused-existential check. That check is a **heuristic, not a semantic proof of non-vacuity**: it has demonstrated false negatives (e.g. `∃ x : Nat, x != 0`).
- No `sorry`, `native_decide` or `bv_decide` tactic occurs in `Percolator/` (the strings appear only in comments stating their absence).
- `decide +kernel` **is** used on source lines in four files: [`TypedMultiMarketOutageExit`](Percolator/Verify/TypedMultiMarketOutageExit.lean) (37), [`TypedCensorshipBounds`](Percolator/Verify/TypedCensorshipBounds.lean) (13, the exact-`K` dynamic-program side conditions), [`PureTradeCore`](Percolator/Verify/PureTradeCore.lean) (2) and [`TypedAdlSafety`](Percolator/Verify/TypedAdlSafety.lean) (1). [`TypedComposition`](Percolator/Verify/TypedComposition.lean), [`TypedFrozenAndGenesis`](Percolator/Verify/TypedFrozenAndGenesis.lean) and [`TypedGenesisReachable`](Percolator/Verify/TypedGenesisReachable.lean) use none.

---

## 4. Module map (`Percolator/Verify/`)

| Group | Modules | Tier | Role |
|---|---|---|---|
| **Chain composition** | [`TypedComposition`](Percolator/Verify/TypedComposition.lean) | C → A | `VaultScopedTrace`. |
| **Frozen rules & genesis** | [`TypedFrozenAndGenesis`](Percolator/Verify/TypedFrozenAndGenesis.lean), [`TypedGenesisReachable`](Percolator/Verify/TypedGenesisReachable.lean) | A | F-03: 23-opcode completeness, 10-field `RulesFrozen`; F-02: symbolic genesis → trace. |
| **Kernel specs** | [`TypedKernelSpecs`](Percolator/Verify/TypedKernelSpecs.lean), [`TypedKernelInvMkt`](Percolator/Verify/TypedKernelInvMkt.lean), [`TypedKernelInvPfl`](Percolator/Verify/TypedKernelInvPfl.lean) | D | Compiled kernels (`mulDiv*`, margin, ADL derive/reduce, `creditMarketFromLoser`, `realize*Pnl`, `writeOffShortfall`, `settleFirewallLoss`, `syncLegMargins`, `settleAndRefreshLeg`, leg loops) and their market/portfolio invariant frames. |
| **Handler specs** | [`TypedSimpleSpecs`](Percolator/Verify/TypedSimpleSpecs.lean), [`TypedVaultSpecs`](Percolator/Verify/TypedVaultSpecs.lean), [`TypedTradeAndLiqSpecs`](Percolator/Verify/TypedTradeAndLiqSpecs.lean), [`TypedLiqPhases`](Percolator/Verify/TypedLiqPhases.lean), [`TypedLiqMode1`](Percolator/Verify/TypedLiqMode1.lean), [`TypedLiqId`](Percolator/Verify/TypedLiqId.lean), [`TypedLiqEnv4`](Percolator/Verify/TypedLiqEnv4.lean), [`TypedLiqMeta`](Percolator/Verify/TypedLiqMeta.lean) | D | Per-opcode specs for the 23 handlers; liquidation split into phases (mode 0 ADL / `STATUS_WINDDOWN` branch, fee, mode 1 takeover). |
| **Wire bridges** | [`TypedSimpleWire`](Percolator/Verify/TypedSimpleWire.lean), [`TypedVaultWire`](Percolator/Verify/TypedVaultWire.lean), [`TypedTradeWire1`](Percolator/Verify/TypedTradeWire1.lean), [`TypedTradeWire2`](Percolator/Verify/TypedTradeWire2.lean), [`TypedTradeWire3`](Percolator/Verify/TypedTradeWire3.lean), [`TypedRefreshLegsWire`](Percolator/Verify/TypedRefreshLegsWire.lean), [`TypedUpdateOraclesWire`](Percolator/Verify/TypedUpdateOraclesWire.lean), [`TypedCommitAndSplBridge`](Percolator/Verify/TypedCommitAndSplBridge.lean) | D | Discharge each opcode's `HandlerPres` against the serialized account database and SPL transfer effects. |
| **ADL, funding, censorship** | [`TypedAdlSafety`](Percolator/Verify/TypedAdlSafety.lean), [`TypedCensorshipBounds`](Percolator/Verify/TypedCensorshipBounds.lean) | C (+D refinements) | Post-ADL margin & round-trip bound, 5-move firewall, `ADL_MIN` preservation, funding overcharge bound, exact oracle-censorship `K`. |
| **Exact Core rules** | [`TypedCoreExactRules`](Percolator/Verify/TypedCoreExactRules.lean) | D | Compiled birth rules (Op 2), oracle funding cap / snap / `k` update (Op 4), liquidation trigger, exact fee, healthy-victim rejection and sibling freshness (Op 12), #46 `ADL_MIN` / wind-down dichotomy, `applySidePay` roundtrip and reduced bounds, mode-0 open-arm spread band, exact trade fee, Op 23 `limit`/`buy` binding. |
| **Solvency kernels** | [`TypedPnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean) | C | Kernel-level `MarketPnlSolvent` preservation under stated premises, **plus three counterexample theorems** (§8). |
| **Isolation & insurance linkage** | [`TypedProofBAndD`](Percolator/Verify/TypedProofBAndD.lean), [`TypedModuleMathAndIns`](Percolator/Verify/TypedModuleMathAndIns.lean), [`TypedInsuranceSpecs`](Percolator/Verify/TypedInsuranceSpecs.lean), [`TypedInsSlippageAndNoSat`](Percolator/Verify/TypedInsSlippageAndNoSat.lean) | C / D | Read-only cross-market isolation model; `InsuranceModule` share math, cash floor, truncation bound; `NoSatLoss` arithmetic. |
| **Wind-down & liveness** | [`TypedWindDownAndLiveness`](Percolator/Verify/TypedWindDownAndLiveness.lean), [`TypedWindDownTrace`](Percolator/Verify/TypedWindDownTrace.lean), [`TypedOutageExit`](Percolator/Verify/TypedOutageExit.lean), [`TypedGeneralLiveness`](Percolator/Verify/TypedGeneralLiveness.lean), [`TypedMultiMarketOutageExit`](Percolator/Verify/TypedMultiMarketOutageExit.lean) | B | Constructive `Op 14/13/16/17/10/7` steps and exit traces. |
| **Companions** | [`TypedOracleAdapterSpecs`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L1949), [`TypedOracleAmmSpecs`](Percolator/Verify/TypedOracleAmmSpecs.lean), [`TypedMatcherSpecs`](Percolator/Verify/TypedMatcherSpecs.lean), [`TypedRewardModuleSpecs`](Percolator/Verify/TypedRewardModuleSpecs.lean), [`TypedEwmaAndOcoSpecs`](Percolator/Verify/TypedEwmaAndOcoSpecs.lean), [`TypedCompanionSuite`](Percolator/Verify/TypedCompanionSuite.lean), [`TypedCompanionFixes`](Percolator/Verify/TypedCompanionFixes.lean), [`TypedCompanionStrengthened`](Percolator/Verify/TypedCompanionStrengthened.lean) | D | Compiled specs for `OracleAdapter`, `OracleAmmMatcher`, `Matcher`, `LimitMatcher`, `RewardModule`, `EwmaOracle`, `PercolatorVault`, `InsuranceModule`. |
| **Pure models** | [`PureKernels`](Percolator/Verify/PureKernels.lean), [`PureTradeCore`](Percolator/Verify/PureTradeCore.lean), [`PureLiquidateAndWindDown`](Percolator/Verify/PureLiquidateAndWindDown.lean), [`PureChainInvariants`](Percolator/Verify/PureChainInvariants.lean) | E | Pure-`Nat` kernel, trade, liquidation/wind-down and chain models. |
| **Index & hygiene** | [`TypedAuditIndex`](Percolator/Verify/TypedAuditIndex.lean), [`TypedHygieneCheck`](Percolator/Verify/TypedHygieneCheck.lean) | — | 124 statement-preserving aliases of the headline theorems (an auditor's reading list); the build-time audit. |

---

## 5. Headline theorems by tier

### 5.1 Tier A — Agave traces with vault seed coverage

`VaultScopedTrace` covers the slot-zero DEX seeds for successful outflow opcodes.
`TypedWorld` uses the concrete Ed25519 predicate and `DomainScopedPdaUnique` for those seeds.
`concreteTypedWorld` checks the hash of every bump for its DEX in the Lean kernel.
[`TypedChainComposition`](Percolator/Verify/TypedChainComposition.lean)

- [`TypedComposition.programAgaveTrace_preserves_globalInv`](Percolator/Verify/TypedComposition.lean#L55) — `w.Inv` is preserved and `w.Frozen c0 cN` holds: `Dex.quoteMint`/`vaultPda` and each market's `oracleAuth`/`insuranceAuth`/`bufferAuth`/`rewardRecipient` never change, and `w.Inv` includes 5-bucket conservation, SPL vault backing, `MktGlobalInv` (ADL indices ≤ `ADL_ONE`, `maxFrontBps ≤ 10_000`, **`realizedPool = 0 ∨ insFronted = 0`**, resolved ratio ≤ 1) and `PflMmExact`.
- [`TypedComposition.vault_never_insolvent`](Percolator/Verify/TypedComposition.lean#L68) / [`TypedComposition.programAgaveTrace_vault_never_insolvent`](Percolator/Verify/TypedComposition.lean#L101) — `C + I + R + F + B = V ≤ SPL vault balance`, and surplus (`SPL − V`) never decreases.
- [`TypedComposition.no_unauthorized_outflow`](Percolator/Verify/TypedComposition.lean#L76) — the SPL vault balance drops only on opcodes `7, 9, 12, 21, 25`.
- [`TypedComposition.bounty_not_claimable`](Percolator/Verify/TypedComposition.lean#L90) — exact SPL telescoping, `unauthorisedOut = 0`, `authorisedOut + V_N ≤ inflow + V_0`.
- `TypedComposition.waveHandlers` supplies all 23 handler preservation proofs under `VaultSeedScope`.
  [`TypedComposition`](Percolator/Verify/TypedComposition.lean)
- **F-03** Each live market keeps its ten birth-frozen rules or is retired by `Op 19 CloseAccount`.
  Retired accounts stay retired. The 23 live opcodes are `0,2,4–14,16,17,19,21–27`.
  [`TypedFrozenAndGenesis`](Percolator/Verify/TypedFrozenAndGenesis.lean)
- **F-02** One successful `InitDex` from `CleanGenesis` establishes `w.Inv` and the empty portfolio and market
  sums. Subsequent scoped Agave traces preserve `w.Inv` and `w.Frozen`.
  [`TypedGenesisReachable`](Percolator/Verify/TypedGenesisReachable.lean)

### 5.2 Tier B — constructive `ProgramAgaveTrace` liveness witnesses

- `TypedOutageExit` provides constructive withdrawal and three composed exit traces. Their `Op 16` steps
  assume `totalPosPnl ≠ 0`. The two traces with `Op 17` require `posPnl.toNat < totalPosPnl.toNat`.
  [Withdrawal](Percolator/Verify/TypedOutageExit.lean#L205),
  [clear → resolve → withdraw](Percolator/Verify/TypedOutageExit.lean#L1430),
  [resolve → claim → withdraw](Percolator/Verify/TypedOutageExit.lean#L1588),
  [two-portfolio exit](Percolator/Verify/TypedOutageExit.lean#L1748)
- `TypedGeneralLiveness` gives a chain-level live-OI `Op 13` witness for a non-losing leg in
  `STATUS_WINDDOWN` with a stale oracle, and a final `Op 17` dust sweep when `posPnl = totalPosPnl` and
  `insuranceAuth` and `bufferAuth` are both nonzero. Its stale-oracle `Op 7` spec is Tier D and takes
  the open sibling leg's market as a trailing account.
  [`op13_clearDeadLeg_winddown_nonzero_oi`](Percolator/Verify/TypedGeneralLiveness.lean#L1702),
  [`op17_claimResolved_final_sweep`](Percolator/Verify/TypedGeneralLiveness.lean#L432),
  [`op7_withdraw_open_leg_stale_oracle`](Percolator/Verify/TypedGeneralLiveness.lean#L2395)
- The two-market exit witness is described in §6.4.
  [Two-market exit](Percolator/Verify/TypedMultiMarketOutageExit.lean#L1937)
- The building blocks include `Op 16` resolution with `totalPosPnl ≠ 0`, which leaves the Dex bytes
  unchanged, and `Op 17` claiming with `posPnl.toNat < totalPosPnl.toNat`.
  [`Op 14` start wind-down](Percolator/Verify/TypedWindDownAndLiveness.lean#L102),
  [`Op 16` resolve](Percolator/Verify/TypedWindDownAndLiveness.lean#L246),
  [`Op 10` probe bankrupt](Percolator/Verify/TypedWindDownAndLiveness.lean#L541),
  [`Op 17` claim](Percolator/Verify/TypedWindDownAndLiveness.lean#L1114),
  [`Op 13` clear dead leg](Percolator/Verify/TypedWindDownTrace.lean#L2478),
  [wind-down reachability](Percolator/Verify/TypedWindDownTrace.lean#L3550)

### 5.3 Tier C — conditional theorems and explicit bounds

- [`TypedChainComposition`](Percolator/Verify/TypedChainComposition.lean): [`TypedChainComposition.typedChainTrace_late_depositor_ins_floor`](Percolator/Verify/TypedChainComposition.lean#L785) (needs `HandlerInsDeposit w`, `S > 0` and the pre-deposit fronting cap) and [`TypedChainComposition.typedChainTrace_noSatLoss_discharge`](Percolator/Verify/TypedChainComposition.lean#L1278) (needs `HandlerKRate`, `lag·δ ≤ MAX_PRICE·K_SCALE`, a rate-bounded genesis, and `rawBasis ≤ MAX_OI` inside `TypedKRate`). Core `Op 8` mints no shares, so the LP share supply is an external quantity of the floor theorem.
- [`TypedInsSlippageAndNoSat`](Percolator/Verify/TypedInsSlippageAndNoSat.lean): [`TypedInsSlippageAndNoSat.ins_deposit_exact_truncation_floor`](Percolator/Verify/TypedInsSlippageAndNoSat.lean#L40), [`TypedInsSlippageAndNoSat.noSatLoss_of_maxRaw_and_priceDrift`](Percolator/Verify/TypedInsSlippageAndNoSat.lean#L122), [`TypedInsSlippageAndNoSat.noSatLoss_maxRaw_priceDrift_iff`](Percolator/Verify/TypedInsSlippageAndNoSat.lean#L128), [`TypedInsSlippageAndNoSat.noSatLoss_adl_oiDrift_iff`](Percolator/Verify/TypedInsSlippageAndNoSat.lean#L142), [`TypedInsSlippageAndNoSat.noSatLoss_concrete_bounds`](Percolator/Verify/TypedInsSlippageAndNoSat.lean#L160) — see §6.3 and §6.6. These are `Nat` arithmetic plus one compiled `mulDiv64CeilSat` spec; they are **not** chain theorems.
- [`TypedProofBAndD`](Percolator/Verify/TypedProofBAndD.lean): [`TypedProofBAndD.typed_proofB_cross_market_isolation`](Percolator/Verify/TypedProofBAndD.lean#L112) — over a `TypedChainTrace` parameterised by a market `m1` and a victim portfolio `user`, those accounts' bodies stay consistent with an `AccDb`/`M2Op` model that folds a list of market-2 operations: `m1`'s insurance, realized pool, buffer and phase and the user's free and locked margin are unchanged, and `Core.dispatch` success implies `entrypoint` success. Hypotheses: the byte-to-model link `hLink`, the model's `solvent`, and `foldApply` success. [`TypedProofBAndD.typed_proofD_calleeLinked_cash_floor`](Percolator/Verify/TypedProofBAndD.lean#L268) and [`TypedProofBAndD.typed_proofD_late_depositor_ins5000_floor`](Percolator/Verify/TypedProofBAndD.lean#L291) — pure `LpPool`/`LpTrace` model results (cash floor, late-depositor floor) conjoined with the proven `CalleeHardening` conclusion (`calleeLinkFacts`); not a composition of compiled Core with the compiled module.
- [`TypedAdlSafety`](Percolator/Verify/TypedAdlSafety.lean) (pure-`Nat` mirrors of the compiled kernels, plus Tier-D refinements): [`TypedAdlSafety.reduced_adl_five_move_keeper_firewall_zero_hHead`](Percolator/Verify/TypedAdlSafety.lean#L613), [`TypedAdlSafety.applySidePay_usd_roundtrip_bleed_bound`](Percolator/Verify/TypedAdlSafety.lean#L262), [`TypedAdlSafety.gain_le_loss_le_gain_add_one`](Percolator/Verify/TypedAdlSafety.lean#L224), and the compiled refinements [`TypedAdlSafety.effQtyCeil_core_refines`](Percolator/Verify/TypedAdlSafety.lean#L789), [`TypedAdlSafety.winnerGainK_core_refines`](Percolator/Verify/TypedAdlSafety.lean#L801), [`TypedAdlSafety.effQtyCeil_core_covers_true_notional`](Percolator/Verify/TypedAdlSafety.lean#L811).
- [`TypedCensorshipBounds`](Percolator/Verify/TypedCensorshipBounds.lean): §6.2 and [`TypedCensorshipBounds.active_funding_overcharge_bounded`](Percolator/Verify/TypedCensorshipBounds.lean#L311) (§6.1).
- [`TypedPnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean): [`TypedPnlSolvent.kernel_settle_preserves_pnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean#L480), [`TypedPnlSolvent.kernel_trade_preserves_pnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean#L531), [`TypedPnlSolvent.kernel_liq_and_clear_preserves_pnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean#L570), [`TypedPnlSolvent.settleAndRefreshLeg_preserves_of_covered_posting`](Percolator/Verify/TypedPnlSolvent.lean#L770), [`TypedPnlSolvent.oracle_price_and_funding_preserve_pnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean#L371), [`TypedPnlSolvent.typed_chain_bounty_not_claimable_maxFront5000`](Percolator/Verify/TypedPnlSolvent.lean#L870) — each takes the named solvency/coverage premises; none is a whole-trace invariant.

### 5.4 Tier D — compiled handler and companion specs

- Handlers: [`TypedSimpleSpecs.handleInitDex_spec`](Percolator/Verify/TypedSimpleSpecs.lean#L768), [`TypedSimpleSpecs.handleCreateMarket_spec`](Percolator/Verify/TypedSimpleSpecs.lean#L878), [`TypedSimpleSpecs.handleUpdateOracle_spec`](Percolator/Verify/TypedSimpleSpecs.lean#L437), [`TypedVaultSpecs.handleDepositCollateral_spec`](Percolator/Verify/TypedVaultSpecs.lean#L1157), [`TypedVaultSpecs.handleWithdrawCollateral_spec`](Percolator/Verify/TypedVaultSpecs.lean#L1265), [`TypedTradeAndLiqSpecs.handleTrade_spec`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L187), [`TypedTradeAndLiqSpecs.tradeCore_openImChecks`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L156), [`TypedTradeAndLiqSpecs.handleTradeWithMatcher_spec`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L513), [`TypedTradeAndLiqSpecs.matcherLeg_valid`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L31), [`TypedTradeAndLiqSpecs.handleLiquidate_spec`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L237), [`TypedTradeAndLiqSpecs.checkAllLegsFreshLoop_snapshot`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L127), [`TypedTradeAndLiqSpecs.handleRefreshLeg_spec`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L331), [`TypedTradeAndLiqSpecs.handleClearDeadLeg_spec`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L437), [`TypedTradeAndLiqSpecs.handleClaimResolved_spec`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L290), [`TypedSimpleSpecs.handleResolveMarket_spec`](Percolator/Verify/TypedSimpleSpecs.lean#L359), [`TypedSimpleSpecs.handleStartWindDown_spec`](Percolator/Verify/TypedSimpleSpecs.lean#L137), [`TypedCompanionSuite.core_outflow_ops_exhaustive`](Percolator/Verify/TypedCompanionSuite.lean#L905).
- Oracle: [`TypedOracleAdapterSpecs.core_op4_oracle_auth_and_clamp`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L36) proves authority and the combined price clamp. [`TypedCoreExactRules.handleUpdateOracle_funding_and_snap`](Percolator/Verify/TypedCoreExactRules.lean#L489) additionally proves the birth-frozen funding-rate / 720,000-slot cap and the exact `k` update (details in §8).
- Successful `EwmaOracle.TriggerSettle` requires `STATUS_ACTIVE`. For Pyth V2 it checks `publishTime`
  against the clock's Unix timestamp, with past age capped by `min(settleMaxAge, maxFeedAge)` and
  up to 30 seconds of future skew. [Settle guards](Percolator/Verify/TypedCompanionFixes.lean#L540)
- Kernels (namespace `Percolator.Core.Kernels.Specs`): `creditMarketFromLoser_spec`, `realizeFrontedPnl_spec`, `realizeWinnerPnl_spec`, `writeOffShortfall_spec`, `settleFirewallLoss_spec`, `settleAndRefreshLeg_spec`, `syncLegMargins_spec`, `verifyLegFreshAgainstMkt_spec` (all in [`TypedKernelSpecs`](Percolator/Verify/TypedKernelSpecs.lean); indexed in [`TypedAuditIndex`](Percolator/Verify/TypedAuditIndex.lean)), and the invariant frames [`TypedKernelInvMkt.settleAndRefreshLeg_preserves_inv`](Percolator/Verify/TypedKernelInvMkt.lean#L909), [`TypedKernelInvPfl.syncLegMargins_preserves_lockedMm`](Percolator/Verify/TypedKernelInvPfl.lean#L62), [`TypedKernelInvPfl.pflMmExact_iff_read`](Percolator/Verify/TypedKernelInvPfl.lean#L1006), [`TypedLiqPhases.liq_mode0_phase_preserves`](Percolator/Verify/TypedLiqPhases.lean#L425).
- `InsuranceModule`: [`TypedModuleMathAndIns.insModule_init_pins_authorities`](Percolator/Verify/TypedModuleMathAndIns.lean#L352), [`TypedModuleMathAndIns.insModule_deposit_fresh_receipt_requires_signer`](Percolator/Verify/TypedModuleMathAndIns.lean#L429), [`TypedModuleMathAndIns.insModule_deposit_share_mint`](Percolator/Verify/TypedModuleMathAndIns.lean#L442), [`TypedModuleMathAndIns.insModule_withdraw_share_burn`](Percolator/Verify/TypedModuleMathAndIns.lean#L464), [`TypedModuleMathAndIns.first_ins_deposit_locks_donation`](Percolator/Verify/TypedModuleMathAndIns.lean#L50), [`TypedModuleMathAndIns.insModule_compiled_late_deposit_cash_floor`](Percolator/Verify/TypedModuleMathAndIns.lean#L497) (compiled `handleDeposit` → `InsPoolTrace`, assuming `CoreInsDepositCpiContract`), [`TypedModuleMathAndIns.insModule_late_depositor_unconditional_cash_floor`](Percolator/Verify/TypedModuleMathAndIns.lean#L128), [`TypedInsuranceSpecs.withdraw_cash_only_preserves_both`](Percolator/Verify/TypedInsuranceSpecs.lean#L153), [`TypedInsuranceSpecs.compiled_requestWithdraw_locks_timer`](Percolator/Verify/TypedInsuranceSpecs.lean#L1289), [`TypedInsuranceSpecs.compiled_cancelWithdraw_resets_start_slot`](Percolator/Verify/TypedInsuranceSpecs.lean#L1341), [`TypedInsuranceSpecs.compiled_withdraw_timer_gate`](Percolator/Verify/TypedInsuranceSpecs.lean#L1232), [`TypedInsuranceSpecs.compiled_withdraw_exact_payout`](Percolator/Verify/TypedInsuranceSpecs.lean#L1237), [`TypedInsuranceSpecs.withdraw_exact_payout_nonzero`](Percolator/Verify/TypedInsuranceSpecs.lean#L1251), [`TypedInsuranceSpecs.combinedInsTrace_refines_insPoolTrace`](Percolator/Verify/TypedInsuranceSpecs.lean#L1524).
- Other companion specs cover matcher blackout and quote checks, LimitMatcher ownership, trigger price
  and OCO sync, and vault NAV bounds.
  [AMM blackout](Percolator/Verify/TypedCompanionSuite.lean#L545),
  [LimitMatcher owner signer](Percolator/Verify/TypedCompanionSuite.lean#L104),
  [trigger price](Percolator/Verify/TypedCompanionSuite.lean#L310),
  [vault NAV](Percolator/Verify/TypedCompanionSuite.lean#L791),
  [vault 10% entry / 20% exit headroom (#59, pure)](Percolator/PercolatorVault.lean#L376),
  [AMM IM entry cap incl. `minMm` floor (#59, compiled, entry-state values)](Percolator/Verify/TypedOracleAmmSpecs.lean#L85),
  [vault withdraw exit gate + dust-burn skip (#59, compiled)](Percolator/Verify/TypedCompanionSuite.lean#L791),
  [matcher spread](Percolator/Verify/TypedCompanionStrengthened.lean#L1145),
  [AMM quote checks](Percolator/Verify/TypedCompanionStrengthened.lean#L1469),
  [EWMA crank horizon and CPI price](Percolator/Verify/TypedCompanionStrengthened.lean#L497),
  [OCO sibling sync](Percolator/Verify/TypedCompanionStrengthened.lean#L1825)

### 5.5 Tier E — pure models

[`PureChainInvariants.genesis_establishes_globalInv`](Percolator/Verify/PureChainInvariants.lean#L129), [`PureChainInvariants.pureChainTrace_vault_never_insolvent`](Percolator/Verify/PureChainInvariants.lean#L433), [`PureChainInvariants.pureStep_late_depositor_floor`](Percolator/Verify/PureChainInvariants.lean#L577), [`PureKernels.pureSyncLegMargins_other_legs_lockedMm_unchanged`](Percolator/Verify/PureKernels.lean#L680), [`PureTradeCore.pureOp23MatcherBatch_intermediate_opening_leg_im_enforced`](Percolator/Verify/PureTradeCore.lean#L1768), [`PureLiquidateAndWindDown.pureOp12Liquidate_anti_selective_all_active_legs_fresh`](Percolator/Verify/PureLiquidateAndWindDown.lean#L625), [`PureLiquidateAndWindDown.pureOp12Liquidate_fee_exact`](Percolator/Verify/PureLiquidateAndWindDown.lean#L645), [`PureLiquidateAndWindDown.pureWindDown_terminates_to_resolved`](Percolator/Verify/PureLiquidateAndWindDown.lean#L928) (a model of wind-down termination; the compiled-code counterpart is the Tier-B witnesses above, not a general theorem).

---

## 6. Honest scope disclosures

### 6.1 Post-ADL margin, the `ADL_MIN` floor and the 5-move firewall (#42 / #45 / #46)

- **Floor.** `ADL_MIN = 1_000_000` against `ADL_ONE = 10⁹` (a 1000:1 raw-to-effective ratio). In `handleLiquidate` mode 0, if closing the bankrupt leg would leave a same-side residual that is wiped to zero effective OI (`eff == minOi && sameSideRem > 0`) or would push a remaining side's derived ADL index into `(0, ADL_MIN)`, the market is switched to `STATUS_WINDDOWN` in the same transaction and **only the bankrupt leg is closed** (`closeSingleLegSide`); healthy same-side legs are not wiped. ([`TradeAndLiqOps.lean`](Percolator/Core/TradeAndLiqOps.lean) L387–407.) **Proof status:** [`TypedLiqPhases.liq_mode0_phase_preserves`](Percolator/Verify/TypedLiqPhases.lean#L425) proves this branch preserves `MktGlobalInv`, market authorities, bucket conservation and the victim's `PflMmExact`; [`TypedCensorshipBounds.postAdl_open_preserves_adl_min`](Percolator/Verify/TypedCensorshipBounds.lean#L658), [`TypedCensorshipBounds.postAdl_close_preserves_adl_min`](Percolator/Verify/TypedCensorshipBounds.lean#L825) and [`TypedCensorshipBounds.sideCapAndRedU64_spec`](Percolator/Verify/TypedCensorshipBounds.lean#L689) prove `ADL_MIN` preservation of the compiled `postAdlRawAddU64` / `sideCapAndRedU64`. **Compiled #46 theorem:** [`TypedCoreExactRules.handleLiquidate_active_preserves_adl_min_or_winddown`](Percolator/Verify/TypedCoreExactRules.lean#L3044) — for a successful mode-0 `handleLiquidate`, either `WdArm` (`STATUS_WINDDOWN`, only the liquidated leg closed, `rawBasis` of that side dropped by exactly `rawClose`, opposite side untouched) or `ActArm` (status unchanged and the liquidated side satisfies the `ADL_MIN` healthy-leg invariant; if any liquidated-side `rawBasis` remains, both sides do). Scope: the opposite side is not guarded when the liquidation drains the liquidated side completely (`eff = minOi ∧ sameSideRem = 0`; the designed full-ADL path to a dead leg cleared by Op 13), and the tail-entry `STATUS_ACTIVE` plus `StackRoom sFee 128` are premises because the fee CPI is opaque. `boring_62` (F-04 scenario) exercises a >1000:1 breach flipping the market to wind-down while preserving the healthy same-side leg.
- **Creation-time rules.** `handleCreateMarket` rejects markets unless `liqFeeBps ≤ mmBps`, `maxMoveBps ≤ 1500`, `k5MoveBps + liqAtP5 ≤ mmBps` and `mmBps + maxMoveBps ≤ imBps` ([`SimpleOps.lean`](Percolator/Core/SimpleOps.lean) L102–106); the firewall theorem below takes the first two and `k5MoveBps ≤ mmBps` as hypotheses. The compiled birth rules are now a theorem: [`TypedCoreExactRules.handleCreateMarket_birth_rules`](Percolator/Verify/TypedCoreExactRules.lean#L1377) — a successful `handleCreateMarket` writes every risk parameter equal to its instruction byte, satisfies all of the checks above plus `tradeFeeBps ≤ 1000`, `0 < maxOi ≤ MAX_OI`, `minMm > 0`, `maxFrontBps ≤ 10⁴`, and starts at `ADL_ONE` / `STATUS_ACTIVE` with zero OI, raw basis, PnL, insurance, fronted and buffer (premise: `SpanValid` of the market data).
- **Margin.** `computeMarginWithAdlFloor` adds `adlDustMargin = ⌈eff / 2_000_000⌉` on ADL-reduced sides (`oi < raw`), and the effective quantity uses `effQtyCeil`. [`TypedAdlSafety.effQtyCeil_core_covers_true_notional`](Percolator/Verify/TypedAdlSafety.lean#L811) shows the ceiling covers the true notional.
- **Round-trip bleed.** One combined net `applySidePay` per oracle update. [`TypedAdlSafety.applySidePay_usd_roundtrip_bleed_bound`](Percolator/Verify/TypedAdlSafety.lean#L262) / [`TypedAdlSafety.gain_le_loss_le_gain_add_one`](Percolator/Verify/TypedAdlSafety.lean#L224): loser loss and winner gain differ by at most one k-unit per raw; zero on an unreduced side (`oi = raw`).
- **5-move firewall.** [`TypedAdlSafety.reduced_adl_five_move_keeper_firewall_zero_hHead`](Percolator/Verify/TypedAdlSafety.lean#L613): for `0 < oi ≤ raw ≤ 1000·oi`, `maxMoveBps ≤ 1500`, a market whose rules satisfy `k5MoveBps(maxMoveBps) ≤ mmBps`, and any five consecutive clamped moves (price **plus** funding charge bounded per step, K dropping by at most the loser formula), the leg's locked maintenance margin covers the ceil-rounded loss — with **no** head-room hypothesis, **no** price floor beyond `p0` being the step-0 price, and **no** lower bound on `liqFeeBps`. This is a pure-`Nat` theorem about the formulas; the compiled kernels are tied to it only through the Tier-D refinements listed in §5.3.
- **Funding overcharge.** [`TypedCensorshipBounds.active_funding_overcharge_bounded`](Percolator/Verify/TypedCensorshipBounds.lean#L868): with `ADL_MIN ≤ ADL_ONE·oi/raw` (i.e. `raw ≤ 1000·oi`) and `fundE6 ≥ 1`, the compiled `mulDiv64Ceil` loser charge `r` never undercharges, overcharges the exact rational by strictly less than one k-unit, is at most **10 %** of the honest charge of `fundE6 = 1` (`10·r ≤ 11·⌊oi·dK/raw⌋`), and costs a leg `rawB` at most `eff / 10⁷` extra settlement units per update.

### 6.2 Oracle-censorship survival: exact `dt ≥ 1` bounds (#44 Finding 3)

The compiled speed limit is `effMaxMove = if curSlot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove`. **`dt = 1` halves `maxMoveBps`; any `dt ≥ 2` allows the full `maxMoveBps`.** The bounds below model *every* legal schedule (arbitrary slots, arbitrary prices respecting the clamp), not just `dt = 1`; the dynamic programs `Nb`/`Lo` find the worst compounded ratio over all gap patterns. [`TypedCensorshipBounds.compiled_handleUpdateOracle_effMaxMove_matches`](Percolator/Verify/TypedCensorshipBounds.lean#L584) ties the model to the compiled handler (statement now binds `mkt` via `UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s`). The model covers **price loss plus liquidation fee only; funding is excluded** (it shares the same per-update budget). `dt = 1` halves `maxMoveBps` only when `maxMoveBps > 1`.

For `mmBps = 1000` and `liqFeeBps = 50`, a position that was healthy at the window start (maintenance margin at entry price `p`, liquidation fee at exit price `q`) ends a window of `K` slots (starting at `last + 2 ≤ t`) with **loss plus liquidation fee ≤ its starting equity** — i.e. no bad debt (`qty·|p − q|/PS + liqFee ≤ eq₀`); it does not say the position cannot be liquidated. The exact maxima:

| `maxMoveBps` `m` | proven-safe `K` (slots) | Safe theorem | Tightness (explicit legal schedule that breaks at `K + 1`) |
|---:|---:|---|---|
| 25 | **71** | [`TypedCensorshipBounds.censorship_schedule_m25_exact`](Percolator/Verify/TypedCensorshipBounds.lean#L416) | [`TypedCensorshipBounds.censorship_schedule_m25_tight`](Percolator/Verify/TypedCensorshipBounds.lean#L494) (`K + 1 = 72`) |
| 20 | **89** | [`TypedCensorshipBounds.censorship_schedule_m20_exact`](Percolator/Verify/TypedCensorshipBounds.lean#L424) | [`TypedCensorshipBounds.censorship_schedule_m20_tight`](Percolator/Verify/TypedCensorshipBounds.lean#L504) (`90`) |
| 12 | **149** | [`TypedCensorshipBounds.censorship_schedule_m12_exact`](Percolator/Verify/TypedCensorshipBounds.lean#L432) | [`TypedCensorshipBounds.censorship_schedule_m12_tight`](Percolator/Verify/TypedCensorshipBounds.lean#L514) (`150`) |
| 8 | **224** | [`TypedCensorshipBounds.censorship_schedule_m8_exact`](Percolator/Verify/TypedCensorshipBounds.lean#L440) | [`TypedCensorshipBounds.censorship_schedule_m8_tight`](Percolator/Verify/TypedCensorshipBounds.lean#L524) (`225`) |

The generic statement is [`TypedCensorshipBounds.window_survival`](Percolator/Verify/TypedCensorshipBounds.lean#L400). "Tight" means tight **at these parameters** (`mm = 1000`, `liq = 50`, the DP in `Nb`/`Lo`); the side conditions are discharged with `decide +kernel` (§3). Earlier documentation quoted `K = 72/90/145/200`; those numbers are superseded.

### 6.3 `InsuranceModule`: what a liquidity provider does and does not get (#44 Finding 2)

- **Two exit modes.** With `withdrawDelaySlots = 0`, `Withdraw` burns `b` shares and the exact compiled payout is `⌊b·I / S⌋`. With `withdrawDelaySlots > 0`, `RequestWithdraw` (Op 4) records `pendingWithdrawShares = reqShares` without burning shares and snapshots `exitCapPayout = ⌊reqShares·(I + F)/S⌋` for a live bound market ([`TypedInsuranceSpecs.compiled_requestWithdraw_locks_timer`](Percolator/Verify/TypedInsuranceSpecs.lean#L1289)). `CancelWithdraw` (Op 5) clears pending/request/unlock/cap and resets `startSlot` without changing shares ([`compiled_cancelWithdraw_resets_start_slot`](Percolator/Verify/TypedInsuranceSpecs.lean#L1341)); an owner may then re-request at the current `(I + F)/S`, subject to another full delay. After `withdrawUnlockSlot`, `Withdraw` requires `0 < b ≤ pending` and the exact compiled payout is `min(⌊b·I/S⌋, ⌊b·exitCapPayout/pending⌋)` while burning all `b` shares; for that payout, `withdraw_exact_payout_nonzero` gives `0 < payout` once `0 < S`, `b·I ≥ S`, and, in delayed mode, `0 < pending ≤ b·exitCapPayout` ([`compiled_withdraw_timer_gate`](Percolator/Verify/TypedInsuranceSpecs.lean#L1232), [`compiled_withdraw_exact_payout`](Percolator/Verify/TypedInsuranceSpecs.lean#L1237), [`TypedModuleMathAndIns.insModule_withdraw_share_burn`](Percolator/Verify/TypedModuleMathAndIns.lean#L464), [`compiled_withdraw_consumes_pending`](Percolator/Verify/TypedInsuranceSpecs.lean#L1234), [`withdraw_exact_payout_nonzero`](Percolator/Verify/TypedInsuranceSpecs.lean#L1251)).
- **Cash-only and capped-exit economics.** [`TypedInsuranceSpecs.withdraw_cash_only_preserves_both`](Percolator/Verify/TypedInsuranceSpecs.lean#L153) shows that the uncapped payout never exceeds `I`; when `F > 0` and `b > 0`, remaining holders strictly gain: `(I + F)·(S − b) < (I − payout + F)·S`. In delayed mode, downside remains fully exposed. The request already values `F`, so an ordinary `F → I` repayment does not create new upside; the cap binds when post-request value raises combined NAV per share above the snapshot—fees or donations, or another LP’s cash-only exit forfeiting `F` and raising the remaining shares’ `F` claim. That excess is capped at the request snapshot and remains pro rata with all remaining shares, including the **1,000 permanent dead shares**; if the exiting LP is the last live LP, it remains in the pool for remaining shares/dead shares and future authorized settlement or deposits rather than becoming an extra redemption claim. This is the explicit anti-sandwich / risk-reward cap, not an arithmetic or rounding leak. The old advice “exit when `F = 0` to get the full value” applies only to the legacy immediate mode and cannot bypass a delayed pool’s timer or cap.
- **Dead shares.** The first deposit requires `amount > DEAD_INS_SHARES = 1_000`, mints `amount − 1_000`, and locks the dead shares and any pre-existing donation ([`TypedModuleMathAndIns.first_ins_deposit_locks_donation`](Percolator/Verify/TypedModuleMathAndIns.lean#L50)).
- **Minting truncation (`+1` share).** [`TypedInsSlippageAndNoSat.ins_deposit_exact_truncation_floor`](Percolator/Verify/TypedInsSlippageAndNoSat.lean#L40): for any `k ≤ minted shares`, `payout·(k+1)·10⁴ ≥ k·(10⁴ − maxFrontBps)·amount − (k+1)·10⁴`, i.e. the legacy immediately-withdrawable cash is at least `k/(k+1) · amount · (1 − maxFrontBps/10⁴)` minus one cash atom. The truncation overhead relative to the exact floor is `1/(m+1)` for `m` minted shares: **under 0.1 % only for `m ≥ 1,000`, under 0.01 % only for `m ≥ 10,000`**. `handleDeposit` requires only `m > 0` (no `minShares` / slippage guard), so at `m = 1` the loss can be ~50 % (e.g. a $100,000 deposit at `maxFrontBps = 5000` can withdraw as little as ~$25,075); the caller must check `m` off-chain. Pure-`Nat`; Core `Op 8` mints no shares, so `S` is external to the chain model.
- **Cash floor without a keeper.** [`TypedModuleMathAndIns.insModule_compiled_late_deposit_cash_floor`](Percolator/Verify/TypedModuleMathAndIns.lean#L497) (compiled `handleDeposit`, assuming the Core CPI contract) and [`TypedProofBAndD.typed_proofD_calleeLinked_cash_floor`](Percolator/Verify/TypedProofBAndD.lean#L268) (callee-linked): for `withdrawDelaySlots = 0`, immediately-withdrawable cash is at least `(10⁴ − maxFrontBps)/10⁴` of the deposit up to the truncation term — `50 %` at `maxFrontBps = 5000`.
- **Guards** (compiled, exercised by `boring_59`–`boring_61`, `boring_63`, and `boring_68`): deposits require `STATUS_ACTIVE`, `F·10⁴ ≤ (I + F)·maxFrontBps`, and `isSigner receipt` when `receiptMagic = 0`; `cooldownSlots` and `withdrawDelaySlots` are each bounded by `1_512_000`, and the nonzero delay is bound into the `["ins_pool", mkt, cooldownSlots_le, withdrawDelaySlots_le, bump]` PDA seeds; cooldown and queued-exit slot comparisons are full-width `UInt64`; request/cancel are owner-signed; delayed withdrawal requires a nonempty, matured, sufficiently large request; partial consumption subtracts the proportional cap from `exitCapPayout`; full consumption clears it.
- **Not proven:** "zero loss per LP share under an honest keeper" as a chain theorem. The chain-level floor needs `HandlerInsDeposit`, which no theorem discharges.

### 6.4 Outage exit: who may sign, and what is proven (#44 Finding 1)

- **Authorization split.** `Op 14 StartWindDown`, `Op 10 RefreshLeg`, `Op 26 RefreshLegs`, `Op 13 ClearDeadLeg`, `Op 16 ResolveMarket` and `Op 17 ClaimResolved` are **permissionless** — `op14_startWindDown_constructive`, `op16_resolveMarket_constructive`, `op10_probeBankrupt_constructive`, `op17_claimResolved_constructive` and the `Op 13` theorems are all stated with an empty signer list. **`Op 7 WithdrawCollateral` always requires the portfolio owner's signature** (`handleWithdrawCollateral_spec` records `p.owner = key 2` plus an `Authorization` predicate; `op7_withdraw_constructive` takes `ownerKey ∈ signers`). A third party can wind a market down and clear/resolve/claim for a user; only the owner can move the money out.
- In the single-market and flat-sibling traces, other active legs are `SIDE_FLAT`, post-withdrawal
  `totalIm ≤ (capital − amount) + totalLockedMm`, and the vault, mint, and destination accounts are valid.
  The `Op 16` witness requires `totalPosPnl ≠ 0`. With zero total positive PnL, the handler can resolve and
  sweep dust, changing the Dex. The strict remainder in the composed `Op 17` claims leaves the final
  claimant outside those traces.
  [Constructive witnesses](#52-tier-b--constructive-programagavetrace-liveness-witnesses)
- **Cross-margin siblings.** In `handleClearDeadLeg`, when a bankrupt leg incurs `shortfall > 0`, `checkAllLegsFreshLoop` requires every other open leg to have been refreshed in the current slot and the sibling `Market` accounts to be supplied as trailing accounts. A stale sibling therefore blocks `Op 13` until a permissionless `Op 10` refreshes it.
- The separate final-claim sweep proof requires a claim equal to the entire remaining `totalPosPnl` and
  both authority keys nonzero. The compiled handler can also pay the final claimant when both are zero.
  [Final-claim sweep theorem](Percolator/Verify/TypedGeneralLiveness.lean#L432)
- On a `STATUS_ACTIVE` market, `Op 13` closes a side only when that side's OI is zero.
  [Active-market close rule](Percolator/Verify/TypedWindDownAndLiveness.lean#L761)
- The two-market trace runs `Op 14 → Op 13 → Op 16 → Op 10 → Op 7`. It refreshes the possibly stale sibling
  with `Op 10` and leaves that leg open at withdrawal. `TwoMktHyps` requires two zero-effective-exposure
  dead legs. The sibling is settled (`entryK = kSide`, `posPnl = 0`) on a zero-OI side. The winding-down
  market has zero OI on both sides, one active leg, the user's raw basis equal to the whole side,
  zero opposite-side raw basis, and `totalPosPnl ≠ 0`. The freed lock covers `minMm` (`lockOk`), all other
  legs are flat (`otherFlat`), the withdrawal fits capital and initial margin, and the owner signs.
  [Two-market exit](Percolator/Verify/TypedMultiMarketOutageExit.lean#L1937)
- The handler-level stale-oracle withdrawal spec takes the sibling market as a trailing account. The
  separate wind-down reachability theorem starts with a Dex and reaches `Op 14` on an empty market.
  [Stale-oracle withdrawal](Percolator/Verify/TypedGeneralLiveness.lean#L2395),
  [wind-down reachability](Percolator/Verify/TypedWindDownTrace.lean#L3550)
- **Not proven:** a general theorem that every wind-down state admits an exit in `≤ activeLegs₀ + 4` transactions. What exists is the witness family above plus the pure-model [`PureLiquidateAndWindDown.pureWindDown_terminates_to_resolved`](Percolator/Verify/PureLiquidateAndWindDown.lean#L928). Exit assumes block inclusion.

### 6.5 Genesis and frozen rules

The clean `InitDex` theorem starts from a successful compiled step. The concrete `TypedWorld` certifies the PDA
fields for its DEX. The trace preservation theorem also requires coverage of the outflow seeds used along the trace.
[`TypedGenesisReachable`](Percolator/Verify/TypedGenesisReachable.lean)

### 6.6 `NoSatLoss`, `MAX_RAW`, and what is wired to the chain

- Post-ADL legs may carry `rawBasis` up to `MAX_RAW = 10¹⁶` (`1000 × MAX_OI`). [`TypedInsSlippageAndNoSat.noSatLoss_of_maxRaw_and_priceDrift`](Percolator/Verify/TypedInsSlippageAndNoSat.lean#L122) proves `rawB·dK ≤ (2⁶⁴ − 1)·(POS_SCALE·K_SCALE)` for all `rawB ≤ MAX_RAW` when the K-drift satisfies `dK ≤ 18_446_744_073_709`; [`TypedInsSlippageAndNoSat.noSatLoss_maxRaw_priceDrift_iff`](Percolator/Verify/TypedInsSlippageAndNoSat.lean#L128) shows that bound is sharp, [`TypedInsSlippageAndNoSat.noSatLoss_adl_oiDrift_iff`](Percolator/Verify/TypedInsSlippageAndNoSat.lean#L142) gives the exact threshold under `rawB ≤ 1000·oi` (`oi·dK ≤ 184_467_440_737_095_516_150_000_000`), and [`TypedInsSlippageAndNoSat.noSatLoss_concrete_bounds`](Percolator/Verify/TypedInsSlippageAndNoSat.lean#L160) shows the compiled `mulDiv64CeilSat` returns the exact unsaturated ceiling quotient under either bound.
- The chain-level [`TypedChainComposition.typedChainTrace_noSatLoss_discharge`](Percolator/Verify/TypedChainComposition.lean#L910) still assumes `rawBasis ≤ MAX_OI` (`10¹³`) via `TypedKRate`, and takes the keeper obligation `HandlerKRate` as a hypothesis. **The `MAX_RAW` arithmetic is proven but not yet wired into the trace theorem.**

---

## 7. Trusted computing base

| Component | Status | Boundary |
|---|---|---|
| Lean 4 kernel + build hygiene | `[propext, Classical.choice, Quot.sound]` | Enforced by `TypedHygieneCheck` over 48 non-empty namespaces (§2–3); the unused-existential check is a syntactic heuristic. |
| `lean-svm` `9d624a28` | Pinned in Lake | Agave runtime/syscalls, SPL Token v1, and PDA derivation. |
| `lean-svm build … --certify` | Run for all **11** targets in [`scripts/build-and-test.sh`](scripts/build-and-test.sh) (9 production programs + `evil_matcher` + `noop` fixtures) | As implemented by the pinned `lean-svm`, checks lowering, optimization and refinement of each compiled program, and verifies the emitted ELF layout/bytes against the assembler's own output. `Lower`, the assembler and `emitElf` remain in the TCB, and no `CertifiedElfBinding` / `StaticProgramEquiv` theorem instantiates the production `.so` files yet (the only instance is a sample). The validators themselves are in the TCB. |
| `TypedWorld` assumptions | Fields of the structure | Vault PDA is off-curve, derived from `[TAG_DEX_VAULT, dex, bump]`, seed-unique, and not an allowed inbound-CPI signer. Signature authenticity is modeled by the `allowedSigners` predicate (a field of `TypedWorld`), not derived. |
| Companion CPI contracts | Hypotheses of Tier-C/D theorems | e.g. `CoreInsDepositCpiContract`, `LpTrace` are hypotheses. `CalleeHardening` is a **proven conclusion** (`calleeLinkFacts`), not a hypothesis. [`TypedProofBAndD.typed_proofD_calleeLinked_cash_floor`](Percolator/Verify/TypedProofBAndD.lean#L268) is a pure `LpPool`/`LpTrace` model result conjoined with `CalleeHardening`. `CalleeLink` gaps (not closed by the pin): **b1–b3** — the legacy `calleeLinkedCpiHandler` passes `id` for the clock/rent/`isExecutable` sysvars; only the `Full` handler (`mkCalleeState`) copies them, and the policy/contract theorems are stated for the legacy handler; **b5** — `commitOneCpiAccount` patches only the original `dataLen` plus lamports, not realloc or owner changes. |
| SPL quote mint | Deployment fact | Classic SPL Token v1. See the freeze-authority boundary below. |
| Program upgrade authority | **Outside every theorem** | `Typed*`/`Pure*` contain no loader or upgrade-authority statement (grep for `loader`/`upgrade` finds none outside comments). Burn the upgrade authority to `None` and verify the on-chain ELF hash yourself. |

`handleInitDex` with the default policy (`allowFreeze = 0`) rejects a mint with a freeze authority. The explicit
`allowFreeze = 1` opt-in permits a USDC-style mint whose freeze authority can freeze the vault.
Freezing changes the vault's state from initialized to frozen and blocks SPL transfers. The step falls outside
`SplTokenV1AcctRule`, the reduced SPL rule used by `AgaveExternalIxStep` in Tier A.
[InitDex mint checks](Percolator/Core/SimpleOps.lean#L34)

---

## 8. Known gaps and counterexamples (so they are not relied on)

- **`MarketPnlSolvent` is not a whole-trace invariant.** [`TypedPnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean) proves kernel preservation under premises and *refutes* the unconditional versions: [`TypedPnlSolvent.settled_positive_pnl_counterexample`](Percolator/Verify/TypedPnlSolvent.lean#L163) (a fully settled market can hold a claim backed only by the realized pool), [`TypedPnlSolvent.uncovered_settlement_counterexample`](Percolator/Verify/TypedPnlSolvent.lean#L649) (a successful bankrupt `settleAndRefreshLeg` can consume unrealized-loss backing and enter wind-down while leaving `MarketPnlSolvent` false) and [`TypedPnlSolvent.winddown_close_counterexample`](Percolator/Verify/TypedPnlSolvent.lean#L682) (a wind-down single-side close can unbalance `oiLong ≠ oiShort`). Consequently "full pot at any refreshed snapshot" is not claimed.
- **Partial-ADL dust legs (not covered by `ADL_MIN`).** A mode-0 liquidation that stays `STATUS_ACTIVE` subtracts `eff` from both OIs but `rawClose` from the liquidated side only; the opposite side's `oi/raw` falls, and any opposite leg with `rawLeg · oi < raw` gets `legCloseCap = 0` while `effQtyCeil ≥ 1`. Such a sub-1-lot leg cannot be closed by `mode = 1` (or modes 2–3), and `Op 13` on an `ACTIVE` market requires `oi = 0`, until wind-down or until added size restores a non-zero cap; it keeps at least `minMm` locked meanwhile. Both side indexes stay `≥ ADL_MIN`, so the dichotomy theorem does not see it.
- **`HandlerKRate` / `HandlerInsDeposit`** are never discharged (no theorem outside `TypedChainComposition` mentions them).
- **Honest-keeper end-to-end** ("an honest keeper means zero bad debt and zero LP loss") is supported by the Tier-C pieces (§6.1 firewall, kernel specs) and by tests `boring_50`, `boring_51`, but there is no single chain theorem.
- **Per-account idle-balance monotonicity** and the exact "six events without your signature" list are not whole-trace theorems; Tier A gives conservation and outflow authorization, Tier D gives per-handler signer checks.
- **Now proved in `TypedCoreExactRules` (Tier D, compiled code):** creation-time birth rules ([`TypedCoreExactRules.handleCreateMarket_birth_rules`](Percolator/Verify/TypedCoreExactRules.lean#L280)); the compiled oracle result ([`TypedCoreExactRules.handleUpdateOracle_funding_and_snap`](Percolator/Verify/TypedCoreExactRules.lean#L489)) proves both the combined `|Δprice| + fundE6` clamp and the exact birth-frozen `maxFund8hBps` / 720,000-slot (80h) cap. For `¬empty ∧ fundingCfg ≠ 0` it states `funding.toNat ≤ pre.markPrice.toNat * (((pre.fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * min (s.slot - pre.lastOracleSlot).toNat 720000) / (10^6 * 72000)`. The compiled order is one `mulDiv64` floor over `oldPrice · (maxFund8hBps · 100) · dtCap / (10^6 · 72000)`, followed by the minimum with the remaining move budget, so the single-fraction bound follows. It also proves empty-market snap and the exact `kLong`/`kShort` update; funding is forced to zero only when `fundingCfg = 0` or all four of `oiLong, oiShort, rawBasisLong, rawBasisShort` are 0 (one-sided zero OI does **not** zero funding). The below-maintenance liquidation trigger and exact fee ([`TypedCoreExactRules.handleLiquidate_trigger_and_exact_fee`](Percolator/Verify/TypedCoreExactRules.lean#L831)), rejection of healthy victims ([`TypedCoreExactRules.handleLiquidate_rejects_healthy_victim`](Percolator/Verify/TypedCoreExactRules.lean#L900)), Op 12 sibling freshness ([`TypedCoreExactRules.op12_anti_selective_sibling_fresh`](Percolator/Verify/TypedCoreExactRules.lean#L1094)); the #46 `ADL_MIN` / wind-down dichotomy ([`TypedCoreExactRules.handleLiquidate_active_preserves_adl_min_or_winddown`](Percolator/Verify/TypedCoreExactRules.lean#L1059)); the compiled `applySidePay` unreduced roundtrip ([`TypedCoreExactRules.compiled_applySidePay_unreduced_roundtrip`](Percolator/Verify/TypedCoreExactRules.lean#L139), [`TypedCoreExactRules.compiled_applySidePay_unreduced_roundtrip_short`](Percolator/Verify/TypedCoreExactRules.lean#L168)) and reduced-side bounds ([`TypedCoreExactRules.compiled_applySidePay_reduced_bound`](Percolator/Verify/TypedCoreExactRules.lean#L154), [`TypedCoreExactRules.compiled_applySidePay_reduced_bound_short`](Percolator/Verify/TypedCoreExactRules.lean#L183)); the mode-0 open-arm spread band ([`TypedCoreExactRules.applyExecSpread_clamp_band`](Percolator/Verify/TypedCoreExactRules.lean#L1244), [`TypedCoreExactRules.tradeCore_mode0_spread_band`](Percolator/Verify/TypedCoreExactRules.lean#L1323), [`TypedCoreExactRules.handleTrade_open_arm_spread_band`](Percolator/Verify/TypedCoreExactRules.lean#L1348)), exact trade fee ([`TypedCoreExactRules.computeMarginReq_exact`](Percolator/Verify/TypedCoreExactRules.lean#L1233)) and Op 23 `limit`/`buy` binding ([`TypedCoreExactRules.handleTradeWithMatcher_binds_limit_and_buy`](Percolator/Verify/TypedCoreExactRules.lean#L1199)).
- **Still kernel/test coverage only:** the mode-1 and Op 23 spread band, the end-to-end trade-fee charge, and a whole-trace "ADL only on bankruptcy" statement (a Core guard, exercised by tests). The signed `limitPrice` bound per handler is `matcherLeg_valid` / [`TypedCoreExactRules.handleTradeWithMatcher_binds_limit_and_buy`](Percolator/Verify/TypedCoreExactRules.lean#L1199), not a whole-trace statement.

---

## 9. Tests, certification and reproduction

Counts below are **definitions in the source tree**; this documentation pass did not execute the test suites.

- `scripts/build-and-test.sh` builds `lean-svm`, runs `lake build` (kernel-checks all proofs and the hygiene audit), compiles **11** `--certify` ELFs, then runs **18** LiteSVM verification/exchange/stress/fuzz suites (`cargo run --release` in [`svm-runner`](svm-runner)) and `cargo test --release`.
- The release suite defines 69 tests (66 `boring_*` and 3 `companion_*`). `boring_67` exercises the
  `EwmaOracle` settle guards and `RewardModule` mint-extension checks using the `LeanSVM.Token2022` SDK.
  [Release tests](svm-runner/src/boring_tests.rs)
- Digests of the certified ELFs depend on the pinned compiler; regenerate with `./scripts/build-and-test.sh` and `sha256sum build/*.so`. No digest table is kept here because `build/` is not checked in and an unreproduced table would be unverifiable.

```bash
./scripts/build-and-test.sh                 # proofs + hygiene + 11 certified ELFs + 18 suites + boring tests
lake build Percolator.Verify.TypedHygieneCheck   # proofs and namespace audit only
```
