# `percolator-lean` — Formally Verified Cross-Margin Perpetuals DEX on Solana

> **Educational & Research Software — Not Audited for Production Use**
>
> Provided strictly for educational and research purposes under the [Apache License 2.0](LICENSE), **"AS IS"** without warranty of any kind. Do not deploy with real user funds without an independent security audit.

`percolator-lean` is a zero-operator-key, cross-margin perpetual futures **margin, risk-isolation, and settlement engine** written in Lean 4 and compiled to zero-heap sBPF v3 bytecode via [`lean-svm`](https://github.com/aeyakovenko/lean-svm) (pinned in [`lakefile.toml`](lakefile.toml)). Up to 8 market positions share free collateral in one account, while each market's open interest, mark price, funding, payout pot, bad-debt buffer, insurance fund, and ADL are isolated.

- **Technical reference** (account layouts, opcodes, companion programs, build & test commands): [`ARCHITECTURE.md`](ARCHITECTURE.md)
- **Verification & TCB reference** (proof tiers, module map, measured metrics, known gaps): [`PROOFS.md`](PROOFS.md)
- **Invariant & threat-model catalog**: [`INVARIANTS.md`](INVARIANTS.md)

**At a glance.** The on-chain core is [`Percolator/Core/`](Percolator/Core) (2,653 lines) plus [`Layout.lean`](Percolator/Layout.lean) (465); eight zero-key companion programs (6,635 lines) provide insurance pools, matchers, oracle adapters, rewards and a vault. 75,427 lines of Lean ([`Percolator/Verify/Typed*.lean` and `Pure*.lean`](Percolator/Verify)) are kernel-checked under axioms `[propext, Classical.choice, Quot.sound]` only, with a build-time hygiene audit over 48 non-empty namespaces: 70,502 lines in 45 `Typed*` files (44 audited modules + `TypedHygieneCheck`) reason about the *compiled* program, and 4,925 lines in 4 `Pure*` modules reason about a mathematical model of it. Every sentence below says which kind of proof backs it — and where there is none.

---

## What is not promised

- **That the oracle is honest.** Only its speed (and external funding rate) are limited. On a market whose creator runs the oracle, the price can go anywhere at that speed.
- **That anything above maintenance margin is ring-fenced.** The rest of the account backs every position. Use a separate account for a market you do not trust.
- **That someone will take the other side** when you want to close on a live market.
- **Transaction ordering.** A block producer can put another transaction ahead of yours.
- **A good price from a market maker you opted into as a liquidity provider.**
- **That a market's fee recipient is fair.** Check it before trading.
- **That the on-chain bytecode is immutable.** No theorem covers the program upgrade authority; burn it and verify the deployed ELF yourself.

---

## What the exchange relies on: a keeper.

Someone has to settle losing positions in each market and take over the ones that fall below maintenance margin. Anyone can do it and it needs no permission. How long a position can go between visits is set by the market's maintenance margin and speed limit; `CreateMarket` only accepts rules (`maxMoveBps ≤ 1500`, `liqFeeBps ≤ mmBps`, `k5MoveBps + liqAtP5 ≤ mmBps`, `mmBps + maxMoveBps ≤ imBps`; [`SimpleOps.lean`](Percolator/Core/SimpleOps.lean) L102–106) under which a position's locked margin covers five maximum-size price moves. If nobody settles a losing position for longer than that while the price runs against it, its owner can walk away from the loss and the market's buffer pays.

- **Five-move window, after ADL too.** Oracle price and external funding are applied in **one** net `applySidePay` per update, and margin on an ADL-reduced side carries an extra `⌈eff / 2_000_000⌉` dust term. [`TypedAdlSafety.reduced_adl_five_move_keeper_firewall_zero_hHead`](Percolator/Verify/TypedAdlSafety.lean#L613) proves a leg's locked maintenance margin covers its loss over any five clamped moves on both unreduced sides and reduced sides (`raw ≤ 1000·oi`) with no head-room, price-floor or fee-lower-bound hypothesis — given the creation-time rule `k5MoveBps ≤ mmBps` and `maxMoveBps ≤ 1500` above. *Scope: a theorem about the margin/K formulas, tied to the compiled kernels by refinement lemmas; the creation-time check itself is enforced in Core code and exercised by tests, not stated in that theorem.*
- **Oracle censorship.** The speed limit halves `maxMoveBps` only on back-to-back slots (`dt = 1`) and only when `maxMoveBps > 1` (the code guard is `rawMaxMove > 1`); any gap `dt ≥ 2` allows the full `maxMoveBps`. At `mmBps = 1000`, `liqFeeBps = 50`, a position that was healthy at the start of the window provably ends it with loss plus liquidation fee within its starting equity (no bad debt) for a censored window of up to **K = 71** slots at `maxMoveBps = 25`, **89** at 20, **149** at 12 and **224** at 8 — and each bound is tight (an explicit legal schedule breaks it at `K + 1`). The bounds cover **price loss plus liquidation fee only; funding is excluded** from the model. Details and preconditions: [`PROOFS.md` §6.2](PROOFS.md).

---

## How a bankruptcy is handled (the waterfall)

When a losing position settles a loss on a market, cash is taken strictly in this order:

1. **That position's own unpaid profit** on the same market.
2. **The trader's shared free collateral** (anything in their account above locked maintenance margins).
3. **That position's own locked maintenance margin.** Maintenance margin locked on your other markets is never touched. Free collateral is shared, and another market can take it first, so each market relies on a keeper to settle losing positions in time.
4. **If the trader still cannot cover the loss (bankruptcy):**
   - **Per-market buffer absorbs bad debt first:** the market's separate bad-debt buffer pays up to the shortfall (`min(shortfall, buffer)`). That payment repays any fronted insurance first before a single dollar enters the payout pot, and while buffer cash remains the market stays live (the bankrupt position is closed via ADL at the mark price).
   - **Two ways a market turns itself off for good (`STATUS_WINDDOWN`):** (a) a bad-debt charge empties the buffer, or (b) closing the bankrupt leg by ADL would shrink a remaining side by more than **1000 : 1** (`ADL_MIN = 1_000_000`). In case (b) `handleLiquidate` mode 0 switches the market to wind-down in the same transaction and closes **only the bankrupt leg** — healthy same-side positions are not wiped. The trigger in [`TradeAndLiqOps.lean`](Percolator/Core/TradeAndLiqOps.lean) L346–360 also covers the case where the bankrupt leg takes all matched OI but same-side legs remain (`eff == minOi && sameSideRem > 0`).
   - **Insurance is fronting-only:** the market's insurance fund fronts winners for timing (up to its creation-time cap) and is always repaid first by losing traders or buffer charges before the payout pot refills. It is **never** directly drained to pay bad debt; its worst-case loss without a keeper is any unpaid front left over if the market closes in deficit (capped at `maxFrontBps`).
   - **Pro-rata cut only after wind-down:** your profit is never haircut while a market is live. Only after the market enters wind-down and open positions are closed do remaining unpaid winners share the market's payout pot **pro-rata** via `ResolveMarket` + `ClaimResolved` (everyone takes the same percentage cut).

**Proof status of the waterfall.** Compiled kernel specs (Tier D): `creditMarketFromLoser_spec`, `realizeFrontedPnl_spec`, `realizeWinnerPnl_spec`, `writeOffShortfall_spec`, `settleFirewallLoss_spec` in [`TypedKernelSpecs`](Percolator/Verify/TypedKernelSpecs.lean), with invariant frames such as [`TypedKernelInvMkt.settleAndRefreshLeg_preserves_inv`](Percolator/Verify/TypedKernelInvMkt.lean#L909). Chain-wide (Tier A), the invariant [`TypedComposition.programAgaveTrace_preserves_globalInv`](Percolator/Verify/TypedComposition.lean#L54) includes 5-bucket conservation and **`realizedPool = 0 ∨ insFronted = 0`** (insurance is repaid before the pot refills). The mode-0 `ADL_MIN` branch is covered by [`TypedLiqPhases.liq_mode0_phase_preserves`](Percolator/Verify/TypedLiqPhases.lean#L425) (it preserves the market/portfolio invariants and conservation) and `ADL_MIN`-preservation of the compiled add/close kernels ([`TypedCensorshipBounds`](Percolator/Verify/TypedCensorshipBounds.lean)); the *trigger condition itself* is not stated as a theorem; `boring_62` (its F-04 scenario: a >1000:1 breach flips the market to wind-down and preserves the healthy same-side leg) exercises it, but no test isolates the `eff == minOi && sameSideRem > 0` sub-case. **Not proven:** that `MarketPnlSolvent` holds after every opcode — [`TypedPnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean) contains counterexamples to the unconditional form ([`PROOFS.md` §8](PROOFS.md)).

---

## What traders and insurance LPs get

### 1. Your money is where the exchange says it is.
- **Promise.** Every dollar on the books (collateral, insurance, payout pots, rewards, and market buffers)
  sits in one token vault whose transfer authority is an off-curve PDA.
- **Example:** You deposit $10,000 and do nothing; whatever anyone else does, your balance never goes down.
- **Catch:** Unsolicited token transfers sent straight to the vault outside an exchange deposit can leave extra uncounted tokens there, never a shortage.
- **Freeze authority.** By default, `handleInitDex` with `allowFreeze = 0` rejects a mint with a freeze authority.
  Opting in with `allowFreeze = 1` permits a USDC-style mint whose freeze authority can freeze the vault and
  block transfers. The trace model excludes that freeze because it falls outside `SplTokenV1AcctRule`.
- **Proof (Tier A).** A `ProgramAgaveTrace` with vault seed coverage preserves the DEX counter equation
  `C + I + R + F + B = V ≤ SPL vault` and nondecreasing surplus from `w.Inv`.
  [`programAgaveTrace_vault_never_insolvent`](Percolator/Verify/TypedComposition.lean)
- The stronger `TypedChainFullInvAt` adds finite portfolio and market sums. It bounds each live portfolio by
  the SPL vault and holds after a clean `InitDex`. Preservation of these sums across all Core opcodes is open.
  [`TypedChainSums`](Percolator/Verify/TypedChainSums.lean)
- The associated `TypedChainTrace` theorems give exact inflow/outflow telescoping and `unauthorisedOut = 0`.
  The per-account balance claim uses per-handler specs together with these trace results.
  [`bounty_not_claimable`](Percolator/Verify/TypedComposition.lean#L90),
  [`no_unauthorized_outflow`](Percolator/Verify/TypedComposition.lean#L76)

### 2. Only you can move your money or trade for you.
- **Promise:** Nobody else can withdraw from your account, trade from it, close it, or change who owns it. Without your signature the only things that happen to it are: someone deposits into it; your profit or loss is settled at the current mark; a position is liquidated below maintenance margin; a position is reduced by ADL because a trader on the other side went bankrupt; a position is closed once the market enters wind-down; you are paid out when a closed market is settled. If you opted in to a market-maker program as a liquidity provider, it can also fill you within the cost limits in item 4.
- **Example:** You hold $5,000 in an account with no market-maker opt-in and sign nothing; no counterparty or operator can pull funds out or open a trade on your account.
- **Catch:** Once you opt in to a market-maker program, it can fill your account up to the exchange's fee, spread, and margin limits without another signature from you.
- **Proof:** Chain-wide (Tier A): the SPL vault balance can fall only on opcodes `7, 9, 12, 21, 25` ([`TypedComposition.no_unauthorized_outflow`](Percolator/Verify/TypedComposition.lean#L76); compiled-dispatch version [`TypedCompanionSuite.core_outflow_ops_exhaustive`](Percolator/Verify/TypedCompanionSuite.lean#L1390)) and authorities are frozen (`w.Frozen`). Per-handler checks (Tier D): [`TypedVaultSpecs.handleWithdrawCollateral_spec`](Percolator/Verify/TypedVaultSpecs.lean#L2811) (the portfolio's `owner` is the account passed as owner, an `Authorization` predicate holds, post-withdrawal `totalIm ≤ capital − amount + totalLockedMm`, and all open siblings are fresh), [`TypedSimpleSpecs.handleCloseAccount_spec`](Percolator/Verify/TypedSimpleSpecs.lean#L828) (requires a signing authority and a distinct writable destination), [`TypedTradeAndLiqSpecs.handleTrade_spec`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L449) (both portfolio owners are in the signer set, the two portfolios differ). *The exact "six events" enumeration is not a whole-trace theorem in the Typed stack.*

### 3. You open a long against a market maker.
- **Promise:** The market maker is only the other side of the trade. After the fill they cannot close your long, shrink it, change its entry price, raise your fee or margin, or stop you withdrawing collateral above your initial margin.
- **Example:** You buy 1 BTC at $60,000 with $6,000 of collateral. The market maker would like you out. Their only tool is the one everyone has: the price has to move against you until you are below maintenance margin.
- **Catch:** If the market maker also runs that market's oracle, they can move the price, at most by the speed limit each slot.
- **Proof:** Frozen rules (Tier A): [`TypedFrozenAndGenesis.market_rules_frozen_trace_unconditional`](Percolator/Verify/TypedFrozenAndGenesis.lean#L210) — across all 22 live opcodes each live market keeps all **10** birth-frozen rule fields (`imBps, mmBps, liqFeeBps, tradeFeeBps, maxMoveBps, maxOi, minMm, fundingCfg, maxStaleness, maxFrontBps`) or is retired; there is no admin opcode (the dead opcodes `1,3,15,18,20,≥27` are rejected, [`TypedFrozenAndGenesis.live_code_iff_not_dead`](Percolator/Verify/TypedFrozenAndGenesis.lean#L54)). Isolation of a market `m1` and a victim portfolio from hostile steps: [`TypedProofBAndD.typed_proofB_cross_market_isolation`](Percolator/Verify/TypedProofBAndD.lean#L356) (Tier C; the trace is parameterised by those two accounts, and the byte-to-`AccDb`/`M2Op`-model link `hLink` and model solvency are hypotheses). One-transaction withdrawal: [`TypedOutageExit.op7_withdraw_constructive`](Percolator/Verify/TypedOutageExit.lean#L205) (Tier B).

### 4. What a trade can cost you.
- **Promise:** The fee, at the rate set when the market was created and never changed, and the gap between your fill price and the mark price. When you open, the fill must stay within the market's opening spread band of the mark (`openCapBps = imBps - mmBps`), and on a matcher fill (`Op 23`) your signed `limitPrice` is enforced (`buy: exec ≤ limit`, `sell: limit ≤ exec`). On `LimitMatcher` stop/take-profit orders, `slippageBps` is the maker-chosen concession (`0` fills at the exact mark, clamped to the band). Any loss you already carry on that position is settled at the same time. Nothing else leaves your account.
- **Example:** Fee 0.05%, you buy $60,000 of BTC at a fill $30 above mark: you pay $30 fee and $30 spread.
- **Catch:** The opening spread band bounds how far an opening fill can deviate from the current mark; it does **not** constrain transaction ordering.
- **Proof (Tier D, per handler):** [`TypedTradeAndLiqSpecs.tradeCore_openImChecks`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L354) (an opening execution runs both IM checks after crediting both legs), [`TypedTradeAndLiqSpecs.matcherLeg_valid`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L69) (returned quote: `0 < price ≤ MAX_PRICE`, `0 < qty ≤ maxQty`, and the signed `limitPrice` bound — `buy: price ≤ limit`, `sell: limit ≤ price`), [`TypedTradeAndLiqSpecs.handleTradeWithMatcher_spec`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L1201) (valid returned header, settlement loop reached), [`TypedCompanionSuite.limitMatcher_trigger_price_sound`](Percolator/Verify/TypedCompanionSuite.lean#L310), [`TypedCompanionStrengthened.matcher_match_binds_allowed_and_notional_spread`](Percolator/Verify/TypedCompanionStrengthened.lean#L1189); intermediate opening-leg IM in the pure model [`PureTradeCore.pureOp23MatcherBatch_intermediate_opening_leg_im_enforced`](Percolator/Verify/PureTradeCore.lean#L1768). **Exact Core rules (Tier D, `TypedCoreExactRules`):** the mode-0 opening spread band `|execPrice − markP| ≤ ⌊markP·(imBps − mmBps)/10⁴⌋` (or `execPrice ∈ {0, markP}`) is proved at the clamp [`TypedCoreExactRules.applyExecSpread_clamp_band`](Percolator/Verify/TypedCoreExactRules.lean#L3419), through `tradeCore` [`TypedCoreExactRules.tradeCore_mode0_spread_band`](Percolator/Verify/TypedCoreExactRules.lean#L3761) and end-to-end for Op 11 [`TypedCoreExactRules.handleTrade_open_arm_spread_band`](Percolator/Verify/TypedCoreExactRules.lean#L3831); the trade-fee formula is [`TypedCoreExactRules.computeMarginReq_exact`](Percolator/Verify/TypedCoreExactRules.lean#L3390) (`⌈⌈qty·mark/POS_SCALE⌉·bps/10⁴⌉`); Op 23 binds the matcher `limitPrice` and `buy` direction per leg in [`TypedCoreExactRules.handleTradeWithMatcher_binds_limit_and_buy`](Percolator/Verify/TypedCoreExactRules.lean#L3207). **Honest scope:** on Op 23, setting `limitPrice ≠ 0` sets `allowWideClose = 1` (`TradeAndLiqOps.lean`), intentionally disabling the `imBps − mmBps` spread band on reduce-only closes (`boring_54`) in favor of the taker's signed `limitPrice` (so a trader can always close at a signed limit); the mode-0 opening spread band holds unconditionally, while the mode-1 band (when `allowWideClose = 0`) and end-to-end trade-fee charge remain kernel (`applyExecSpread`, [`Kernels.lean`](Percolator/Core/Kernels.lean)) and test coverage (`boring_53`, `boring_54`).

### 5. What holding a position can cost you.
- **Promise:** Only the price moving against you, and funding. The mark price can move at most the speed limit per slot, and half that on back-to-back slots (when `maxMoveBps > 1`). External funding `(fundSign, fundE6)` is supplied by the market's creation-time oracle authority and capped inside Core by the birth-frozen maximum funding rate, the elapsed-slot cap and the remaining per-slot move budget. Fees, margins, the speed limit, funding cap and the oracle key can never be changed.
- **Example:** Speed limit 0.75%. On a $60,000 long, the most you can lose to a mark move plus funding in one slot is $450.
- **Catch:** The speed limit caps how fast the mark moves, not whether the oracle reports true spot; an empty market (zero OI) snaps to a new price with funding forced to zero. On an ADL-reduced side, the loser's funding charge can exceed the exact rational by under one k-unit: at most **10 %** of the honest charge at `fundE6 = 1` and at most `eff / 10⁷` settlement units per update ([`TypedCensorshipBounds.active_funding_overcharge_bounded`](Percolator/Verify/TypedCensorshipBounds.lean#L868); assumes the `ADL_MIN` ratio `raw ≤ 1000·oi`, which is not a chain invariant). A flat round trip bleeds at most one k-unit per raw ([`TypedAdlSafety.applySidePay_usd_roundtrip_bleed_bound`](Percolator/Verify/TypedAdlSafety.lean#L262)) and exactly zero on an unreduced side.
- **Proof:** [`TypedSimpleSpecs.handleUpdateOracle_spec`](Percolator/Verify/TypedSimpleSpecs.lean#L573) and [`TypedOracleAdapterSpecs.core_op4_oracle_auth_and_clamp`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L657) (Tier D: only the stored oracle authority, signing, on an `STATUS_ACTIVE` market with a strictly newer slot; price in `(0, MAX_PRICE]`; for a non-empty market `|Δprice| ≤ markPrice·eff/10⁴` with `eff` halved exactly when `slot = lastOracleSlot + 1`; buffers, insurance and authorities untouched). **External-funding cap, empty-market snap and exact `kLong`/`kShort` update (Tier D):** [`TypedCoreExactRules.handleUpdateOracle_funding_and_snap`](Percolator/Verify/TypedCoreExactRules.lean#L1829) — the combined `|Δprice| + fundE6` clamp holds on every non-empty market, `markPrice = newPrice` on every success, and `k` moves exactly as the single combined `applySidePay`. Honest caveat: funding is forced to zero only when `fundingCfg = 0` or all four of `oiLong, oiShort, rawBasisLong, rawBasisShort` are 0 (one-sided zero OI does **not** zero funding). frozen rules (Tier A, item 3); censorship bounds K = 71/89/149/224 and `dt = 1` vs `dt ≥ 2` clamp: [`TypedCensorshipBounds.compiled_handleUpdateOracle_effMaxMove_matches`](Percolator/Verify/TypedCensorshipBounds.lean#L584) and [`PROOFS.md` §6.2](PROOFS.md) (Tier C).

### 6. Liquidation.
- **Promise:** A position can be liquidated only when it is below maintenance margin (or incurs settlement shortfall). The fee is flat-capped at `min(maxFee, freeCap + lockedMm)` at the rate set when the market was created. Your other positions are not touched. To block selective liquidation while profitable sibling legs sit unrefreshed, `Op 12` enforces `checkAllLegsFreshLoop`: every active open sibling leg must already be refreshed in the current slot (matching `entryK = kSide`, post-oracle guard, `cachedMm` using `computeMarginWithAdlFloor`, or a live bankruptcy re-check) before liquidation can succeed.
- **Example:** Your BTC long requires $3,000 of maintenance margin and your account holds $3,200 backing it; nobody can liquidate it, and if a move pushes you below $3,000, the liquidation fee stays within the market's cap while your other positions remain untouched.
- **Catch:** Collateral above maintenance margin backs all your positions, so a loss on one can leave another with no cushion.
- **Proof:** [`TypedTradeAndLiqSpecs.handleLiquidate_spec`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L622) (Tier D: a successful liquidation passes `checkAllLegsFreshLoop` — every active non-flat leg refreshed in the current slot — before any fee or takeover, and the fee equals `min(maxFee, freeCap + lockedMm)` with the exact SPL transfer), [`TypedTradeAndLiqSpecs.checkAllLegsFreshLoop_snapshot`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L312), and the phase frames [`TypedLiqPhases.liqFeeBlock_spec`](Percolator/Verify/TypedLiqPhases.lean#L535), [`TypedLiqPhases.liq_mode0_phase_preserves`](Percolator/Verify/TypedLiqPhases.lean#L425). **The below-maintenance trigger and exact fee are proved on the compiled handler:** [`TypedCoreExactRules.handleLiquidate_trigger_and_exact_fee`](Percolator/Verify/TypedCoreExactRules.lean#L2263) (conclusion: `shortfall > 0 ∨ capital + lockedMm + posPnl < cachedMm` on the post-settle leg) and [`TypedCoreExactRules.handleLiquidate_rejects_healthy_victim`](Percolator/Verify/TypedCoreExactRules.lean#L2385) (healthy victims are rejected). Both are conditional on `StackRoom s 2048` and a `PFrame` hypothesis on every successful `LiquidateBaseAccs.unpack` + `checkDMP`. pure-model exact fee and anti-selective freshness: [`PureLiquidateAndWindDown.pureOp12Liquidate_fee_exact`](Percolator/Verify/PureLiquidateAndWindDown.lean#L645), [`PureLiquidateAndWindDown.pureOp12Liquidate_anti_selective_all_active_legs_fresh`](Percolator/Verify/PureLiquidateAndWindDown.lean#L625) (Tier E).

### 7. You open a position in a hostile market.
- **Promise:** Say the market's creator runs its oracle and walks the price against you. The worst case is that you lose everything in that account except the maintenance margin locked on your other positions.
- **Example:** One account holds $10,000. A BTC long has $2,000 of maintenance margin locked, a NEWCOIN position has $1,000 locked, and $7,000 is free collateral. NEWCOIN is walked against you. You can lose the $1,000 and the $7,000. The $2,000 on BTC stays.
- **Catch:** The BTC long is then sitting exactly at maintenance margin, so the next move against it makes it liquidatable. If nobody refreshes a losing BTC position before its unsettled loss exceeds its locked maintenance margin, a trader can strip their shared free collateral through NEWCOIN first and default on BTC, charging BTC's buffer. To cap the damage at what you put into NEWCOIN, trade NEWCOIN from its own account.
- **Proof:** per-leg `lockedMm` frame — [`TypedKernelInvPfl.syncLegMargins_preserves_lockedMm`](Percolator/Verify/TypedKernelInvPfl.lean#L62), [`TypedKernelInvPfl.pflMmExact_iff_read`](Percolator/Verify/TypedKernelInvPfl.lean#L1006), [`PureKernels.pureSyncLegMargins_other_legs_lockedMm_unchanged`](Percolator/Verify/PureKernels.lean#L680) (Tiers D/E); cross-market isolation of read-only state — [`TypedProofBAndD.typed_proofB_cross_market_isolation`](Percolator/Verify/TypedProofBAndD.lean#L356) (Tier C); the five-move keeper window — [`TypedAdlSafety.reduced_adl_five_move_keeper_firewall_zero_hHead`](Percolator/Verify/TypedAdlSafety.lean#L613) (Tier C). Exercised by `boring_50` and `boring_51`. **Not proven:** a single end-to-end "honest keeper ⇒ zero bad debt" chain theorem.

### 8. Getting paid when you win.
- **Promise:** Your profit is never haircut while your market is live. It is paid from what that market's losers pay in (or from its bad-debt buffer); if losers have not settled yet you wait, or the market's insurance fund fronts you early up to its creation-time cap — fronted insurance is always repaid first before a dollar enters the payout pot. Only if the market turns itself off (empty buffer, or a >1000:1 ADL wipeout, see the waterfall) can unpaid profit be cut, pro-rata via `ResolveMarket` + `ClaimResolved`.
- **Example:** You win $500 while the market's payout pot holds $200 and insurance fronting is off; you wait for $300 of losing positions to settle. If a loser goes bankrupt owing $300 and the buffer holds $1,000, the buffer pays and you are paid in full while the market keeps trading. If a larger bankruptcy empties the buffer leaving $400 for $500 of winner claims, the market turns off and every unpaid winner takes the same 20% cut.
- **Catch:** Insurance fronting stops once a market enters wind-down; `ClaimResolved` is then the single payout path at the exact frozen ratio `⌊posPnl × resolvedNum / resolvedDen⌋`.
- **Proof (Tier D):** [`TypedTradeAndLiqSpecs.handleClaimResolved_spec`](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L766) (requires a resolved market and a flat target leg), [`TypedSimpleSpecs.handleResolveMarket_spec`](Percolator/Verify/TypedSimpleSpecs.lean#L471) (requires wind-down with no OI, raw basis or active legs; records the payout ratio when positive PnL remains), kernel specs `realizeWinnerPnl_spec` / `realizeFrontedPnl_spec` / `creditMarketFromLoser_spec`; chain-wide PotMutex via `w.Inv` (Tier A). **Not proven:** "full payout at any refreshed snapshot" and whole-trace `MarketPnlSolvent` (counterexamples in [`TypedPnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean)); kernel-level preservation under explicit premises is in [`TypedPnlSolvent.kernel_settle_preserves_pnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean#L480).

### 9. ADL.
- **Promise:** Your position can be reduced without your consent only when a trader on the other side of the same market goes bankrupt while the market remains live. It is reduced at the mark price, by the same proportion as everyone else on your side. If the reduction would shrink a side past 1000 : 1, the market goes to wind-down instead (see the waterfall).
- **Example:** A long in your market goes bankrupt owing $1,000 more than their collateral and locked margin while the buffer covers it and the market stays live; your winning short is scaled down proportionally at the mark price alongside all other shorts in that market, while positions in other markets are untouched.
- **Catch:** **Partial-ADL dust (known gap):** a partial ADL that stays `STATUS_ACTIVE` subtracts `eff` from both OIs but the liquidated raw from one side only, so the opposite side's `oi/raw` falls and any opposite leg with `rawLeg · oi < raw` gets `legCloseCap = 0` while `effQtyCeil ≥ 1`. Such a sub-1-lot dust leg cannot be closed by `mode = 1` (or modes 2–3) nor by `Op 13` (it requires `oi = 0` while `ACTIVE`) until wind-down or until size is added to restore a non-zero cap; it keeps at least `minMm` locked meanwhile. Not covered by the `ADL_MIN` invariant (both side indexes stay `≥ ADL_MIN`). Otherwise integer scaling rounds against dust: unreduced sides are exact; on a reduced side a round trip bleeds at most one k-unit per raw, and margin carries an `⌈eff / 2_000_000⌉` dust term so that bleed cannot outrun locked margin over five moves.
- **Proof:** [`TypedAdlSafety.effQtyCeil_core_covers_true_notional`](Percolator/Verify/TypedAdlSafety.lean#L811), [`TypedAdlSafety.winnerGainK_core_refines`](Percolator/Verify/TypedAdlSafety.lean#L801) (compiled refinements); #46 floor on compiled mode-0 `handleLiquidate`: [`TypedCoreExactRules.handleLiquidate_active_preserves_adl_min_or_winddown`](Percolator/Verify/TypedCoreExactRules.lean#L2918) (either `STATUS_WINDDOWN` closing only the liquidated leg, or the `ADL_MIN` healthy-leg invariant on the liquidated side; scope: the opposite side is not guarded when the liquidation drains the liquidated side completely, `eff = minOi ∧ sameSideRem = 0`); roundtrip/reduced-side bounds of the compiled `applySidePay`: [`TypedCoreExactRules.compiled_applySidePay_unreduced_roundtrip`](Percolator/Verify/TypedCoreExactRules.lean#L454) (+ [`TypedCoreExactRules.compiled_applySidePay_unreduced_roundtrip_short`](Percolator/Verify/TypedCoreExactRules.lean#L538)), [`TypedCoreExactRules.compiled_applySidePay_reduced_bound`](Percolator/Verify/TypedCoreExactRules.lean#L495) (+ [`TypedCoreExactRules.compiled_applySidePay_reduced_bound_short`](Percolator/Verify/TypedCoreExactRules.lean#L579)), [`TypedAdlSafety.applySidePay_usd_roundtrip_bleed_bound`](Percolator/Verify/TypedAdlSafety.lean#L262), [`TypedAdlSafety.gain_le_loss_le_gain_add_one`](Percolator/Verify/TypedAdlSafety.lean#L224), [`TypedAdlSafety.reduced_adl_five_move_keeper_firewall_zero_hHead`](Percolator/Verify/TypedAdlSafety.lean#L613) (Tier C); `ADL_MIN` preservation [`TypedCensorshipBounds.postAdl_open_preserves_adl_min`](Percolator/Verify/TypedCensorshipBounds.lean#L658) / [`TypedCensorshipBounds.postAdl_close_preserves_adl_min`](Percolator/Verify/TypedCensorshipBounds.lean#L825). Exercised by `boring_52`, `boring_62`, `boring_63`.

### 10. If the oracle dies (or the market winds down).
- **Promise:** Anyone can start a wind-down once the oracle passes its staleness limit, and a buffer-emptying or >1000:1 bankruptcy enters wind-down automatically. Once in wind-down, anyone can close open positions one leg at a time at the last mark, resolve the market and let you claim. A dead market never blocks your other markets.
- **Who signs what:** `Op 14` (start wind-down), `Op 10` (refresh leg), `Op 26` (refresh legs), `Op 13` (clear dead leg), `Op 16` (resolve) and `Op 17` (claim) are **permissionless**. **`Op 7` (withdraw) always needs the portfolio owner's signature** — a third party can clear and resolve for you, but only you can move the money out.
- **Cross-margin catch:** if a cleared leg has a shortfall, every other open leg must already be refreshed in the current slot and its market passed as a trailing account; a stale sibling blocks `Op 13` until a permissionless `Op 10` refreshes it.
- **Example:** Your market's oracle stops past its staleness limit while you hold $10,000 of collateral. Anyone starts wind-down and closes every open leg without a counterparty or your signature, resolves the market, and you withdraw with your own signature while your other markets keep operating.
- **Catch:** On a live market with a fresh oracle and non-empty buffer, closing still needs a counterparty; exit assumes your transactions get included in blocks.
- **Proof (Tier B).** The compiled `Core.dispatch` exit witnesses cover single-market or flat-sibling portfolios.
  The `Op 16` step assumes `totalPosPnl ≠ 0`. The claim-containing exits require a strict remainder
  (`posPnl.toNat < totalPosPnl.toNat`) at `Op 17`.
  [Clear to withdraw](Percolator/Verify/TypedOutageExit.lean#L1430),
  [claim to withdraw](Percolator/Verify/TypedOutageExit.lean#L1588),
  [two-portfolio exit](Percolator/Verify/TypedOutageExit.lean#L1748)
- The separate final `Op 17` sweep witness assumes `posPnl = totalPosPnl` and nonzero `insuranceAuth` and
  `bufferAuth`. For a zero authority, orphan funds sweep to `rewardAccrued` if `rewardRecipient ≠ 0` or
  remain unwithdrawable in the corresponding bucket (`boring_49`).
  [`op17_claimResolved_final_sweep`](Percolator/Verify/TypedGeneralLiveness.lean#L432)
- The live-OI wind-down `Op 13` witness assumes a non-losing leg and a stale oracle. There is also a Tier D
  `Op 7` handler spec for withdrawal with an open sibling leg whose oracle is stale.
  [`op13_clearDeadLeg_winddown_nonzero_oi`](Percolator/Verify/TypedGeneralLiveness.lean#L1702),
  [`op7_withdraw_open_leg_stale_oracle`](Percolator/Verify/TypedGeneralLiveness.lean#L2395)
- The two-market witness takes `Op 14 → Op 13 → Op 16 → Op 10 → Op 7`, refreshing the sibling with `Op 10`.
  `TwoMktHyps` assumes both legs have zero effective exposure. The sibling is settled on a zero-OI side.
  The winding-down market has zero OI on both sides, one active leg, the user's raw basis equal to the whole
  side, zero raw basis on the opposite side, and `totalPosPnl ≠ 0`. The freed lock covers `minMm` (`lockOk`),
  and all other legs are flat (`otherFlat`).
  [`multiMarket_withdraw_stale_sibling_ok`](Percolator/Verify/TypedMultiMarketOutageExit.lean#L1937)
- The genesis and wind-down reachability theorems are separate. The latter starts from a chain with a Dex and
  reaches `Op 14` on an empty market. The exit witnesses start from their own preconditions.
  [Genesis reachability](Percolator/Verify/TypedGenesisReachable.lean#L1051),
  [wind-down reachability](Percolator/Verify/TypedWindDownTrace.lean#L3550).
  LiteSVM exercises exit paths in `boring_45`–`boring_49`, `boring_55`, and `boring_57`.

### 11. Withdrawing.
- **Promise:** If you are above initial margin after the withdrawal, one transaction signed by you gets the money out. A stalled oracle does not block it when your other legs are flat or already refreshed.
- **Example:** Your portfolio holds $8,000 of collateral against $5,000 of initial margin; a single transaction signed by you withdraws $3,000 to your token account even if one market's oracle is stalled.
- **Catch:** The withdrawal must refresh active non-bankrupt positions in the same slot and be included in a block.
- The constructive `Op 7` proof uses one `ProgramAgaveStep` (Tier B). The Tier D handler specs cover
  collateral withdrawal, including the case with an open stale-oracle sibling leg.
  [Constructive withdrawal](Percolator/Verify/TypedOutageExit.lean#L205),
  [withdrawal handler spec](Percolator/Verify/TypedVaultSpecs.lean#L2688),
  [stale-oracle withdrawal](Percolator/Verify/TypedGeneralLiveness.lean#L2395)

### 12. Providing insurance liquidity (`InsuranceModule`).
- **Promise:** Share-pool math blocks LP-to-LP dilution and skims: deposits price at combined NAV `I + F`, require `STATUS_ACTIVE` and `F · 10_000 ≤ (I + F) · maxFrontBps` (late depositors never buy into an over-fronted or wind-down pool), require a signer for a fresh receipt, and bind `cooldownSlots` into the pool PDA seeds. Even with **no keeper at all**, the cash you can withdraw immediately after any accepted deposit is at least `(10_000 − maxFrontBps)/10_000` of it — **50 %** at `maxFrontBps = 5000`, 100 % at `0` — **less the minting-truncation term below, which can be as large as ~50 % when only one share is minted.**
- **Example:** You deposit $100,000 at `maxFrontBps = 5000`. If incumbent withdrawals have pushed `F / (I + F)` above 50 %, the deposit is rejected rather than priced into an over-fronted pool. But `handleDeposit` only requires `m > 0` minted shares (no `minShares` / slippage guard): if the deposit mints only 1 share (`k = 1`), floor truncation can take up to ~50 % and withdrawable cash can be as low as about $25,075 instead of $50,000. **Do not assume $50,000 is withdrawable; check `k` off-chain first.**
- **Honest disclosures:**
  - **Cash-only exit forfeits your claim on `F` mid-fronting.** `Withdraw` pays `⌊burn · I / S⌋` from unencumbered cash only. If you exit while `insFronted > 0`, your pro-rata share of the fronted amount stays behind: it accrues to the remaining LPs and to the **1,000 permanent dead shares** ([`TypedInsuranceSpecs.withdraw_cash_only_preserves_both`](Percolator/Verify/TypedInsuranceSpecs.lean#L654): with `F > 0` and `burn > 0` the remaining holders strictly gain). Exit when `F = 0` to get the full value.
  - **`+1`-share minting truncation.** Floor share minting costs up to one share of NAV: with `k` shares minted, withdrawable cash is at least `k/(k+1) · amount · (1 − maxFrontBps/10⁴)` minus one cash atom ([`TypedInsSlippageAndNoSat.ins_deposit_exact_truncation_floor`](Percolator/Verify/TypedInsSlippageAndNoSat.lean#L58)) — under 0.1 % overhead **only when `k ≥ 1,000`**, under 0.01 % **only when `k ≥ 10,000`**. Nothing on-chain enforces this: `handleDeposit` requires only `m > 0` (no `minShares` / slippage guard), so at `k = 1` the truncation can cost up to ~50 %. The caller must check the expected minted share count off-chain.
  - **Dead shares.** The first deposit must exceed `DEAD_INS_SHARES = 1,000`, which are locked forever along with any pre-existing donation.
- **Catch:** New deposits pause while `F / (I + F) > maxFrontBps` or after wind-down; withdrawals stay open.
- **Proof:** [`TypedModuleMathAndIns.insModule_compiled_late_deposit_cash_floor`](Percolator/Verify/TypedModuleMathAndIns.lean#L689) (compiled `handleDeposit`, assuming `CoreInsDepositCpiContract`), [`TypedModuleMathAndIns.insModule_withdraw_share_burn`](Percolator/Verify/TypedModuleMathAndIns.lean#L628), [`TypedModuleMathAndIns.insModule_deposit_fresh_receipt_requires_signer`](Percolator/Verify/TypedModuleMathAndIns.lean#L540), [`TypedModuleMathAndIns.first_ins_deposit_locks_donation`](Percolator/Verify/TypedModuleMathAndIns.lean#L113), [`TypedProofBAndD.typed_proofD_calleeLinked_cash_floor`](Percolator/Verify/TypedProofBAndD.lean#L726) (a pure `LpPool`/`LpTrace` model result conjoined with the proven `CalleeHardening` conclusion `calleeLinkFacts`; not a Core + module composition), [`TypedChainComposition.typedChainTrace_late_depositor_ins_floor`](Percolator/Verify/TypedChainComposition.lean#L832) (Tier C, **conditional on `HandlerInsDeposit`, which is not discharged**). **Not proven:** "zero loss per LP share under an honest keeper" as a chain theorem. Exercised by `boring_59`–`boring_61`, `boring_63`.

---

## What each sentence rests on

Tiers: **A** chain invariant over `ProgramAgaveTrace` with vault seed coverage, **B** constructive witness on the
compiled dispatch, **C** conditional theorem or explicit bound, **D** compiled handler or companion spec,
and **E** pure model. [Definitions and gaps](PROOFS.md)

| # | Sentence | Theorems | Tier |
|---|---|---|---|
| 1 | Vault backing and outflow authorization | [Solvency][vault-trace], [outflow][vault-outflow] | A |
| 2 | Only you move your money / trade | `no_unauthorized_outflow`, `core_outflow_ops_exhaustive`; `handleWithdrawCollateral_spec`, `handleTrade_spec`, `handleCloseAccount_spec` | A + D |
| 3 | Counterparty cannot change terms; no admin | `market_rules_frozen_trace_unconditional` (10 fields), `live_code_iff_not_dead`, `typed_proofB_cross_market_isolation` | A + C |
| 4 | Signed limit price and opening-IM checks (mode-0 open-arm spread band and exact trade-fee formula: `TypedCoreExactRules`; mode-1 / Op 23 band and end-to-end fee: Core code + `boring_53`) | `tradeCore_openImChecks`, `handleTradeWithMatcher_spec`, `matcherLeg_valid`, `limitMatcher_trigger_price_sound` | D |
| 5 | Oracle authority, speed limit (`dt = 1` halved), censorship survival K = 71/89/149/224 (funding cap, empty-market snap, `k` update: `handleUpdateOracle_funding_and_snap`) | `handleUpdateOracle_spec`, `core_op4_oracle_auth_and_clamp`, `censorship_schedule_m{25,20,12,8}_exact` / `_tight`, `active_funding_overcharge_bounded` | D + C |
| 6 | Liquidation fee cap and sibling freshness (below-MM trigger and exact fee: `handleLiquidate_trigger_and_exact_fee`, `handleLiquidate_rejects_healthy_victim`) | `handleLiquidate_spec`, `checkAllLegsFreshLoop_snapshot`, `liq_mode0_phase_preserves`; `pureOp12Liquidate_*` | D + E |
| 7 | Hostile market cannot touch other legs' locked MM | `syncLegMargins_preserves_lockedMm`, `typed_proofB_cross_market_isolation`, `reduced_adl_five_move_keeper_firewall_zero_hHead` | D + C |
| 8 | Winners paid; fronted insurance repaid first; pro-rata only after wind-down | kernel specs, `handleClaimResolved_spec`, PotMutex inside `w.Inv` | D + A (no whole-trace solvency) |
| 9 | `ADL_MIN` 1000:1 floor on the liquidated side ("ADL only on bankruptcy" is a Core guard / test coverage, not a whole-trace theorem); bounded bleed | `effQtyCeil_core_covers_true_notional`, `applySidePay_usd_roundtrip_bleed_bound`, `postAdl_*_preserves_adl_min`, `liq_mode0_phase_preserves` | C + D |
| 10 | Permissionless wind-down exit; `Op 7` needs owner | `constructive_outage_exit_*`, `op13_clearDeadLeg_winddown_nonzero_oi`, `op7_withdraw_open_leg_stale_oracle`, `multiMarket_withdraw_stale_sibling_ok` | B |
| 11 | One-transaction withdrawal | `op7_withdraw_constructive`, `handleWithdrawCollateral_spec` | B + D |
| 12 | Insurance LP floor, forfeits, truncation | `insModule_compiled_late_deposit_cash_floor`, `withdraw_cash_only_preserves_both`, `ins_deposit_exact_truncation_floor`, `typed_proofD_calleeLinked_cash_floor` (pure `LpPool`/`LpTrace` model result) | D + C |
| — | Genesis reachable; invariant non-vacuous | `from_genesis_initDex_agaveTrace_preserves_globalInv` | A |
| — | `NoSatLoss` at `MAX_RAW` | `noSatLoss_of_maxRaw_and_priceDrift`, `noSatLoss_adl_oiDrift_iff`, `noSatLoss_concrete_bounds` — arithmetic only; chain theorem `typedChainTrace_noSatLoss_discharge` still assumes `rawBasis ≤ MAX_OI` and `HandlerKRate` | C |

---

## Trust boundary and tests

- The TCB includes the Lean kernel, the pinned `lean-svm` `9d624a28` runtime model (Agave, SPL Token v1, and
  PDA derivation), and the `TypedWorld` assumptions (off-curve vault PDA, unique seeds, and signer authenticity).
  `lean-svm build --certify` checks lowering, optimization, refinement, and the emitted ELF layout and bytes
  against the assembler's output for all 11 targets. `Lower`, the assembler, and `emitElf` remain in the TCB.
  The production ELFs lack a `CertifiedElfBinding` or `StaticProgramEquiv` theorem.
  `TypedHygieneCheck` uses the syntactic `Hygiene.auditNamespace` heuristic over 48 non-empty namespaces on
  every `lake build`, including `Percolator.Verify.KernelSpecs.`. The proof catalog details the trust boundary
  and the `CalleeLink` legacy handler and `commitOneCpiAccount` gaps. [Proof catalog §7][tcb]
- The tree defines 11 certified ELF targets, 18 LiteSVM suites, and 69 release tests (66 `boring_*` and
  3 `companion_*`). Commit `cac0572` records a 69/69 release run. `boring_67` covers the `EwmaOracle` settle
  guards and `RewardModule`'s mint-extension policy, which uses the `LeanSVM.Token2022` SDK walk.
  [Release tests](svm-runner/src/boring_tests.rs)
- **Run everything:** `./scripts/build-and-test.sh`.

[vault-trace]: Percolator/Verify/TypedComposition.lean#L102
[vault-outflow]: Percolator/Verify/TypedComposition.lean#L76
[tcb]: PROOFS.md#7-trusted-computing-base
