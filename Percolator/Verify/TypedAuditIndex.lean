import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedTradeAndLiqSpecs
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedUpdateOraclesWire
import Percolator.Verify.TypedTradeFreshWire
import Percolator.Verify.TypedChainSums
import Percolator.Verify.TypedCompanionFixes
import Percolator.Verify.TypedOracleAdapterSpecs
import Percolator.Verify.PureKernels
import Percolator.Verify.PureTradeCore
import Percolator.Verify.PureLiquidateAndWindDown
import Percolator.Verify.PureChainInvariants
import Percolator.Verify.TypedGovernanceSpecs
import Percolator.Verify.TypedIncentivesSpecs

/-!
# Typed Core audit index

Each alias preserves the source theorem's statement and hypotheses. The kernel and
handler sections cover compiled Core executions and identify pure-model results
explicitly. The typed chain results compose account-database traces with the local
handler obligations stated in their hypotheses.
-/

namespace Percolator.Verify.TypedAuditIndex

local syntax (docComment)? "audit_alias " ident " := " ident : command
macro_rules
  | `($[$doc:docComment]? audit_alias $name := $source) =>
    `($[$doc]? theorem $name : type_of% @$source := @$source)

/-! ## 1. Layout and `rfl` ABI parity -/

/-- Typed Dex size and field offsets agree definitionally with the wire layout. -/
audit_alias dex_abi := Percolator.dex_offsets_rfl
/-- Typed Market size and field offsets agree definitionally with the wire layout. -/
audit_alias market_abi := Percolator.market_offsets_rfl
/-- Typed portfolio header and leg size, stride and offsets agree with the wire layout. -/
audit_alias portfolio_abi := Percolator.portfolio_offsets_rfl
/-- The combined portfolio layout has the exact account size. -/
audit_alias portfolio_total_size := Percolator.portfolioLayout_totalSize
/-- The wire offsets and widths satisfy the layout bounds. -/
audit_alias layout_bounds := Percolator.layout_sizes_valid
/-- There are exactly eight leg slots in a portfolio account. -/
audit_alias portfolio_capacity := Core.Kernels.Specs.c_max
/-- The compiled leg pointer uses the typed array's header size and stride. -/
audit_alias leg_address := Core.Kernels.Specs.legPtrAt_eq
/-- Distinct in-bounds leg indices address disjoint slots. -/
audit_alias leg_slots_disjoint := Core.Kernels.Specs.legs_disj

/-! ## 2. Kernel math, loops, waterfall and margin sync -/

/-- The upper word of the full-width product is the natural quotient by two to the 64th power. -/
audit_alias mul_high := Core.Kernels.Specs.mulHi64_spec
/-- Successful checked multiplication and division gives the floor quotient and a framed step. -/
audit_alias mul_div_floor := Core.Kernels.Specs.mulDiv64_step
/-- Successful checked ceiling multiplication and division gives the ceiling quotient and a framed step. -/
audit_alias mul_div_ceil := Core.Kernels.Specs.mulDiv64Ceil_step
/-- Saturating floor division clamps the quotient to the 64-bit limit. -/
audit_alias mul_div_floor_saturated := Core.Kernels.Specs.mulDiv64Sat_spec
/-- Saturating ceiling division clamps the rounded quotient to the 64-bit limit. -/
audit_alias mul_div_ceil_saturated := Core.Kernels.Specs.mulDiv64CeilSat_spec
/-- Margin uses ceiling rounding at both the position-scale and basis-point divisions. -/
audit_alias margin_rounding := Core.Kernels.Specs.computeMarginReq_spec
/-- Nonzero exposure takes the greater of the margin requirement and its floor. -/
audit_alias margin_floor := Core.Kernels.Specs.computeMarginWithFloor_spec
/-- Deriving the ADL multiplier follows the open-interest and raw-basis formula. -/
audit_alias adl_multiplier := Core.Kernels.Specs.deriveAdlU64_spec
/-- A quantity reduction follows the prescribed rounding and clamp for raw basis. -/
audit_alias proportional_raw_reduction := Core.Kernels.Specs.proportionalRawRedU64_spec
/-- An amount of raw basis closed maps to the prescribed open-interest reduction. -/
audit_alias proportional_oi_reduction := Core.Kernels.Specs.proportionalOiForRawU64_spec
/-- An addition after ADL follows the raw-basis conversion and its bounds. -/
audit_alias post_adl_raw_add := Core.Kernels.Specs.postAdlRawAddU64_spec
/-- The wiped-out side case rejects a post-ADL raw addition. -/
audit_alias post_adl_wiped_out := Core.Kernels.Specs.postAdlRawAddU64_err_wipedOut
/-- The overfull side case rejects a post-ADL raw addition. -/
audit_alias post_adl_overfull := Core.Kernels.Specs.postAdlRawAddU64_err_overfull
/-- A leg's effective quantity is computed using its market side's ADL multiplier. -/
audit_alias effective_leg_quantity := Core.Kernels.Specs.legEffectiveQty_spec
/-- The scan finds the first active leg for a market, or returns the out-of-range sentinel. -/
audit_alias find_market_leg := Core.Kernels.Specs.findLegLoop_spec
/-- The scan finds the first inactive slot, or returns the out-of-range sentinel. -/
audit_alias find_empty_leg := Core.Kernels.Specs.findEmptySlotLoop_spec
/-- A successful flatness scan certifies inactive, flat slots without changing state. -/
audit_alias flat_scan_sound := Core.Kernels.Specs.checkAllLegsFlatLoop_spec
/-- A suffix of inactive, flat slots suffices for the scan to succeed. -/
audit_alias flat_scan_complete := Core.Kernels.Specs.checkAllLegsFlatLoop_succeeds
/-- The zeroing loop agrees with its counted word-by-word model. -/
audit_alias zero_words := Core.Kernels.Specs.zeroWordsLoop_eq
/-- Freeing an empty leg has the specified slot and accounting effects. -/
audit_alias free_empty_leg := Core.Kernels.Specs.freeLegIfEmpty_spec
/-- The freshness scan certifies visited legs and the requested locked-margin checks. -/
audit_alias all_legs_fresh := Core.Kernels.Specs.checkAllLegsFreshLoop_spec
/-- The market freshness check characterizes ordinary and bankrupt leg cases. -/
audit_alias leg_market_freshness := Core.Kernels.Specs.verifyLegFreshAgainstMkt_spec
/-- Loss credits repay fronted insurance before flowing to the realized pool. -/
audit_alias credit_loser := Core.Kernels.Specs.creditMarketFromLoser_spec
/-- The fronted payout uses realized funds and then allowed insurance fronting. -/
audit_alias realize_fronted_pnl := Core.Kernels.Specs.realizeFrontedPnl_spec
/-- The winner payout obeys its specified funding branches, frame and accounting. -/
audit_alias realize_winner_pnl := Core.Kernels.Specs.realizeWinnerPnl_spec
/-- Shortfall write-off obeys the bankruptcy guard and its backing and accounting bounds. -/
audit_alias write_off_shortfall := Core.Kernels.Specs.writeOffShortfall_spec
/-- Saturating gain credit clamps the amount that can be booked to the market. -/
audit_alias credit_saturated_gain := Core.Kernels.Specs.creditSatGain_spec
/-- The firewall debits positive PnL, free capital and locked margin in order. -/
audit_alias loss_waterfall := Core.Kernels.Specs.settleFirewallLoss_spec
/-- Margin sync adjusts the selected leg and cached header totals by the prescribed deltas. -/
audit_alias sync_leg_margins := Core.Kernels.Specs.syncLegMargins_spec
/-- Margin sync preserves exact leg sums and total credit, and leaves other legs untouched. -/
audit_alias sync_leg_margin_sums := Core.Kernels.Specs.syncLegMargins_sums
/-- Compiled settlement and refresh give the composite accounting and market solvency postconditions. -/
audit_alias settle_and_refresh := Core.Kernels.Specs.settleAndRefreshLeg_spec
/-- Pure margin sync preserves exact maintenance-margin totals. -/
audit_alias pure_sync_mm_exact := PureKernels.pureSyncLegMargins_preserves_mmTotalsExact
/-- Pure margin sync preserves capital plus locked maintenance margin. -/
audit_alias pure_sync_credit := PureKernels.pureSyncLegMargins_preserves_totalCap
/-- Pure margin sync preserves locked margin for every other leg. -/
audit_alias pure_sync_other_legs := PureKernels.pureSyncLegMargins_other_legs_lockedMm_unchanged
/-- Pure loser credit preserves market PnL solvency. -/
audit_alias pure_credit_loser_solvent := PureKernels.pureCreditMarketFromLoser_preserves_pnlSolvent
/-- Pure fronted realization preserves market PnL solvency under the backing hypotheses. -/
audit_alias pure_realize_fronted_solvent := PureKernels.pureRealizeFrontedPnl_preserves_pnlSolvent
/-- Pure winner realization specifies the payout and accounting update. -/
audit_alias pure_realize_winner := PureKernels.pureRealizeWinnerPnl_spec
/-- The pure shortfall transition specifies the write-off and its accounting. -/
audit_alias pure_write_off := PureKernels.pureWriteOffShortfall_spec
/-- The pure firewall specifies loss allocation and its conservation properties. -/
audit_alias pure_loss_waterfall := PureKernels.pureSettleFirewallLoss_spec
/-- Pure settlement and refresh specify the combined margin and accounting effects. -/
audit_alias pure_settle_and_refresh := PureKernels.pureSettleAndRefreshLeg_spec

/-! ## 3. The 24-op dispatcher, trade, liquidation and matcher handlers -/

/-- Successful compiled dispatch splits into the 24 live opcode and handler pairs. -/
audit_alias dispatch_24_ops := TypedChainComposition.dispatch_cases
/-- Dispatch routes the first opcode byte from the parsed instruction. -/
audit_alias dispatch_route := TypedChainComposition.dispatch_eq_route
/-- The dispatcher rejects retired and unrecognized opcodes. -/
audit_alias dispatch_invalid_op := TypedChainComposition.dispatch_invalid_opcodes_err
/-- The dispatcher rejects empty instruction data. -/
audit_alias dispatch_empty_input := TypedChainComposition.dispatch_empty_ix_err
/-- The entrypoint reports invalid data for retired and unrecognized opcodes. -/
audit_alias entrypoint_invalid_op := TypedChainComposition.entrypoint_invalid_opcodes_err
/-- The entrypoint reports invalid data for empty instructions. -/
audit_alias entrypoint_empty_input := TypedChainComposition.entrypoint_empty_ix_err
/-- Successful dispatch yields entrypoint return code zero and the same resulting state. -/
audit_alias entrypoint_success := TypedChainComposition.entrypoint_of_dispatch_ok
/-- Successful trade authenticates both owners and uses distinct portfolios. -/
audit_alias trade_handler := TypedTradeAndLiqSpecs.handleTrade_spec
/-- The trade kernel exposes the opening initial-margin checks for the relevant modes. -/
audit_alias trade_opening_im := TypedTradeAndLiqSpecs.tradeCore_openImChecks
/-- The trade trailing account cursor is tied to the serialized account bundle. -/
audit_alias trade_account_cursor := TypedTradeAndLiqSpecs.tradeTrailingCursor
/-- The portfolio initial-margin check reads the corresponding header. -/
audit_alias portfolio_initial_margin := TypedTradeAndLiqSpecs.requirePortfolioIm_header
/-- The all-leg freshness check exposes the snapshot used by the handlers. -/
audit_alias handler_freshness_snapshot := TypedTradeAndLiqSpecs.checkAllLegsFreshLoop_snapshot
/-- Successful liquidation exposes all-leg freshness and exact fee-transfer evidence. -/
audit_alias liquidation_handler := TypedTradeAndLiqSpecs.handleLiquidate_spec
/-- The dead-leg handler exposes the validated account and kernel execution. -/
audit_alias clear_dead_leg_handler := TypedTradeAndLiqSpecs.handleClearDeadLeg_spec
/-- The resolved-claim handler bounds payment by the realized pool and exposes leg cleanup and dust sweep. -/
audit_alias claim_resolved_handler := TypedTradeAndLiqSpecs.handleClaimResolved_spec
/-- The refresh handler exposes settlement and the bankruptcy probe. -/
audit_alias refresh_leg_handler := TypedTradeAndLiqSpecs.handleRefreshLeg_spec
/-- A successful bankruptcy probe gives the written mark and its slot readback. -/
audit_alias bankruptcy_readback := TypedTradeAndLiqSpecs.bankruptProbe_readback
/-- Op 27: every market of a successful batched oracle update was `STATUS_ACTIVE`, was updated by a signing authority holding its stored `oracleAuth`, and moved within the clamp. -/
audit_alias update_oracles_auth_and_clamp := TypedUpdateOraclesWire.handleUpdateOracles_auth_and_clamp
/-- Op 27: every market of a successful batched oracle update satisfies the Op 4 funding cap, empty-market snap and exact `k` update. -/
audit_alias update_oracles_funding_and_snap := TypedUpdateOraclesWire.handleUpdateOracles_funding_and_snap
/-- Op 27: each pair's authority account is a signer whose key is the market's stored `oracleAuth`. -/
audit_alias update_oracle_one_auth := TypedUpdateOraclesWire.updateOracleOne_auth
/-- Op 27: each pair satisfies the per-pair copy of the Op 4 funding and snap rules. -/
audit_alias update_oracle_one_rules := TypedCoreExactRules.updateOracleOne_funding_and_snap
/-- Op 27: the per-pair loop invariant over all markets (stack, memory frame, authorization, rules). -/
audit_alias update_oracles_loop := TypedUpdateOraclesWire.updateOraclesLoop_spec
/-- Op 27: the pair rules and Op 4's `OracleRules` are the same characterization for the same 17 payload bytes. -/
audit_alias update_oracle_rules_equiv := TypedUpdateOraclesWire.oracleRules_iff_oneRules
/-- Op 27: the pair rules determine the post-state market uniquely. -/
audit_alias update_oracle_rules_unique := TypedUpdateOraclesWire.oneRules_post_unique
/-- Op 27: a successful pair update and a successful Op 4 on the same accounts and payload leave the same market state. -/
audit_alias update_oracle_one_matches_op4 := TypedUpdateOraclesWire.updateOracleOne_matches_op4
/-- Op 27: every named market took one rate-limited step of the censorship-bound model. -/
audit_alias update_oracles_reach_step := TypedUpdateOraclesWire.handleUpdateOracles_markets_reach_step
/-- Op 27: a successful batched oracle update preserves the chain invariant. -/
audit_alias update_oracles_pres := TypedUpdateOraclesWire.handleUpdateOracles_pres
/-- Op 28: a successful mask scan means every active, non-flat leg outside the traded market has its slot bit set. -/
audit_alias require_masked_legs_sound := TypedTradeFreshWire.requireMaskedLegsLoop_sound
/-- Op 28: every set bit of a refresh loop's mask comes from an iteration of that run that refreshed the leg from its trailing market. -/
audit_alias refresh_trail_bits_sound := TypedTradeFreshWire.refreshTrailMaskLoop_bits_sound
/-- Op 28: on success every active, non-flat leg outside the traded market of each portfolio was settled and refreshed in this instruction from its own market account. -/
audit_alias trade_fresh_every_other_leg_refreshed := TypedTradeFreshWire.handleTradeFresh_every_other_leg_refreshed
/-- Op 28: a successful fused refresh and trade preserves the chain invariant. -/
audit_alias trade_fresh_pres := TypedTradeFreshWire.handleTradeFresh_pres
/-- Matcher headers satisfy the magic, status and sequence checks. -/
audit_alias matcher_header := TypedTradeAndLiqSpecs.matcherHeader_valid
/-- Matcher legs satisfy the quantity and price checks for their side. -/
audit_alias matcher_leg := TypedTradeAndLiqSpecs.matcherLeg_valid
/-- The single-account matcher CPI uses the specified account footprint. -/
audit_alias matcher_cpi_single := TypedTradeAndLiqSpecs.matcherCpi_single
/-- The three-account matcher CPI uses the specified account footprint. -/
audit_alias matcher_cpi_three := TypedTradeAndLiqSpecs.matcherCpi_three
/-- The single-account matcher CPI preserves account data outside its context. -/
audit_alias matcher_cpi_single_frame := TypedTradeAndLiqSpecs.matcherCpi_single_preserves
/-- The three-account matcher CPI preserves canonical account data outside the writable context. -/
audit_alias matcher_cpi_three_frame := TypedTradeAndLiqSpecs.matcherCpi_three_preserves
/-- The offers loop records the checks and execution of the matcher legs it settles. -/
audit_alias matcher_offers_loop := TypedTradeAndLiqSpecs.settleMatcherOffersLoop_spec
/-- The matcher handler connects the CPI result and checked header to the settlement loop. -/
audit_alias matcher_trade_handler := TypedTradeAndLiqSpecs.handleTradeWithMatcher_spec
/-- Pure trade preserves conservation, open-interest balance, exact margin and PnL solvency. -/
audit_alias pure_trade_invariants := PureTradeCore.pureTradeCore_preserves_Inv
/-- Pure trade enforces initial margin on each side in mode zero. -/
audit_alias pure_trade_mode0_im := PureTradeCore.pureTradeCore_mode0_im
/-- Pure handoff trade enforces initial margin for the opening side. -/
audit_alias pure_trade_handoff_im := PureTradeCore.pureTradeCore_hand_im
/-- Pure netted trade preserves all trade invariants. -/
audit_alias pure_netted_trade_invariants := PureTradeCore.pureTradeNettedCore_preserves_all_invariants
/-- Pure Op 11 preserves all trade invariants. -/
audit_alias pure_op11_invariants := PureTradeCore.pureOp11Trade_preserves_all_invariants
/-- Pure Op 23 preserves all trade invariants for a successful batch. -/
audit_alias pure_matcher_batch_invariants := PureTradeCore.pureOp23MatcherBatch_preserves_all_invariants
/-- Pure Op 23 enforces initial margin at intermediate opening legs. -/
audit_alias pure_matcher_batch_im := PureTradeCore.pureOp23MatcherBatch_intermediate_opening_leg_im_enforced
/-- Pure liquidation requires fresh active sibling legs and keeps surviving open legs fresh. -/
audit_alias pure_liquidation_freshness :=
  PureLiquidateAndWindDown.pureOp12Liquidate_anti_selective_all_active_legs_fresh
/-- Pure liquidation charges the exact capped fee and debits the vault by it. -/
audit_alias pure_liquidation_fee := PureLiquidateAndWindDown.pureOp12Liquidate_fee_exact
/-- Pure liquidation preserves bucket conservation, PnL backing and exact margins. -/
audit_alias pure_liquidation_invariants :=
  PureLiquidateAndWindDown.pureOp12Liquidate_preserves_bucketConserved_and_mktPnlSolvent
/-- Pure refresh establishes the bankruptcy stamp postcondition. -/
audit_alias pure_refresh_bankruptcy := PureLiquidateAndWindDown.pureOp10RefreshLeg_bankrupt_stamp
/-- Pure dead-leg clearing strictly decreases the active-leg count. -/
audit_alias pure_clear_dead_leg_progress := PureLiquidateAndWindDown.pureOp13ClearDeadLeg_strictly_decreases_activeLegs
/-- Pure resolution establishes the resolved-market invariant. -/
audit_alias pure_resolve_invariants := PureLiquidateAndWindDown.pureOp16ResolveMarket_inv
/-- Pure resolved claims conserve buckets, preserve backing and pay at most realized funds. -/
audit_alias pure_claim_invariants := PureLiquidateAndWindDown.pureOp17ClaimResolved_solvent_and_conserved
/-- Pure wind-down reaches resolution with clearing steps bounded by the open-leg count. -/
audit_alias pure_wind_down_terminates := PureLiquidateAndWindDown.pureWindDown_terminates_to_resolved
/-- The specified pure genesis and stale-oracle inputs reach a wind-down-ready state. -/
audit_alias pure_genesis_wind_down := PureLiquidateAndWindDown.pureGenesis_reaches_windDownReady

/-! ## 4. Chain invariants, vault solvency, outflow authorization and the bounty -/

/-- Pure collateral, insurance and buffer deposits preserve bucket conservation. -/
audit_alias pure_vault_deposit := PureKernels.pureVaultDeposit_conserves_buckets
/-- Pure collateral, insurance and buffer withdrawals and reward claims preserve bucket conservation. -/
audit_alias pure_vault_withdraw := PureKernels.pureVaultWithdraw_conserves_buckets
/-- The pure resolved dust sweep moves the remainder out of the realized pool and conserves buckets. -/
audit_alias pure_sweep_resolved_dust := PureKernels.pureSweepResolvedDust_spec
/-- Pure resolution fixes the payout ratio and preserves the bucket accounting. -/
audit_alias pure_resolve_accounting := PureKernels.pureResolveMarket_spec
/-- The pure resolved payout specifies the balance updates and the cap on payment. -/
audit_alias pure_claim_accounting := PureKernels.pureClaimResolved_spec

/-- Typed trace induction preserves the global invariant and freezes birth authorities. -/
audit_alias typed_chain_facts := TypedChainComposition.typedChainTrace_facts
/-- Agave traces of the compiled dispatch with vault seed coverage inherit the global invariant. -/
audit_alias agave_global_invariant := TypedChainComposition.programAgaveTrace_preserves_globalInv
/-- The concrete vault is distinct from its DEX. -/
audit_alias concrete_vault_ne_dex := TypedChainComposition.concreteTypedWorld_vault_ne_dex
/-- The finite account sums and DEX counter invariant bound each live portfolio by the SPL vault. -/
audit_alias full_inv_portfolio_backed := TypedChainSums.TypedChainFullInvAt.portfolio_le_vault
/-- Each typed chain step carries the accounting and authorization facts for its kind. -/
audit_alias typed_chain_step_facts := TypedChainComposition.TypedChainStep.facts
/-- A typed trace preserves the global invariant from an invariant initial state. -/
audit_alias typed_chain_invariant := TypedChainComposition.typedChainTrace_preserves_globalInv
/-- The typed chain's SPL vault covers its accounted liabilities. -/
audit_alias typed_vault_solvent := TypedChainComposition.typedChainTrace_vault_never_insolvent
/-- A vault debit along the typed trace requires a live run of opcode 7, 9, 12, 21 or 25. -/
audit_alias typed_outflow_authorized := TypedChainComposition.typedChainTrace_no_unauthorized_outflow
/-- Individual debit and credit facts telescope to the typed trace's vault ledger. -/
audit_alias typed_vault_ledger := TypedChainComposition.typedChainTrace_ledger_telescopes
/-- Authorized outflows and remaining liabilities are bounded by inflows plus opening liabilities. -/
audit_alias typed_bounty_not_claimable := TypedChainComposition.typedChainTrace_bounty_not_claimable
/-- The typed trace yields the cash-only floor for late insurance deposits under its stated premises. -/
audit_alias typed_late_insurance_floor := TypedChainComposition.typedChainTrace_late_depositor_ins_floor
/-- The typed keeper-rate obligation bounds drift enough to discharge loss saturation. -/
audit_alias typed_keeper_no_sat_loss := TypedChainComposition.typedChainTrace_noSatLoss_discharge
/-- Pure Op 0 establishes the global invariant, including with a pre-existing vault surplus. -/
audit_alias pure_genesis_invariant := PureChainInvariants.genesis_establishes_globalInv
/-- Every pure chain posting preserves the invariant. -/
audit_alias pure_chain_step_invariant := PureChainInvariants.pureStep_preserves_globalInv
/-- Pure traces from genesis preserve the global invariant. -/
audit_alias pure_chain_invariant := PureChainInvariants.pureChainTrace_preserves_globalInv
/-- The pure trace's vault always covers the accounted buckets. -/
audit_alias pure_vault_solvent := PureChainInvariants.pureChainTrace_vault_never_insolvent
/-- Existing pure-chain accounts retain their birth authorities. -/
audit_alias pure_authorities_immutable := PureChainInvariants.pureStep_immutable_authorities
/-- Vault debits from reachable pure states have account-level authorization. -/
audit_alias pure_outflow_authorized := PureChainInvariants.pureChainTrace_no_unauthorized_outflow
/-- The pure trace gives the exact vault ledger, including opening surplus. -/
audit_alias pure_vault_ledger := PureChainInvariants.pureChainTrace_exact_vault
/-- Pure withdrawals and fees are funded by deposits, preserving the opening bounty. -/
audit_alias pure_bounty_not_claimable := PureChainInvariants.pureChainTrace_bounty_not_claimable
/-- The pure late-insurance floor holds at the addressed post-deposit market. -/
audit_alias pure_late_insurance_floor := PureChainInvariants.pureStep_late_depositor_floor
/-- Cash-only pro-rata insurance withdrawals leave cash for the remaining shares. -/
audit_alias pure_insurance_withdrawal := PureChainInvariants.pureStep_proRata_insurance_withdrawal
/-- The pure trace admits a positive collateral deposit and withdrawal round trip. -/
audit_alias pure_collateral_roundtrip := PureChainInvariants.pureChainTrace_collateral_roundtrip

/-! ## 5. Companion module PDD fixes -/

/-- The weighted matcher discount satisfies the notional inequality on each side. -/
audit_alias matcher_discount_bound := TypedCompanionFixes.matcher_notional_weighted_discount_bound
/-- One atom on the opposite side obeys the matcher discount bound. -/
audit_alias matcher_one_atom := TypedCompanionFixes.matcher_one_atom_opposite
/-- The compiled discount search returns the exact bounded discount. -/
audit_alias matcher_discount_search := TypedCompanionFixes.matcher_searchDiscount_exact
/-- Reading the base publication ID leaves the state unchanged on success. -/
audit_alias oracle_base_read_pure := TypedCompanionFixes.basePublicationId_pure
/-- Preparing the hybrid base leaves the state unchanged on success. -/
audit_alias oracle_hybrid_base_pure := TypedCompanionFixes.prepareHybridBase_pure
/-- Hybrid AH fallback respects the base publication horizon. -/
audit_alias oracle_hybrid_horizon := TypedCompanionFixes.oracleAdapter_hybrid_ah_horizon_bounded
/-- Carrying an oracle value preserves the base publication clock. -/
audit_alias oracle_carry_clock := TypedCompanionFixes.oracleAdapter_carry_preserves_base_clock
/-- Committing a base publication preserves adapter configuration. -/
audit_alias oracle_base_commit_config := TypedCompanionFixes.commitBasePublication_preserves_config
/-- Each Op 5 group checks owner, magic, percProg and market binding, and the Pyth feed pin, as Op 1 does. -/
audit_alias oracle_crank_group_pin_auth := TypedOracleAdapterSpecs.oracleAdapter_crankGroup_respects_pin_and_auth
/-- Every group of a successful Op 5 run satisfies those checks at its own entry state. -/
audit_alias oracle_crank_many_pin_auth := TypedOracleAdapterSpecs.oracleAdapter_crankMany_respects_pin_and_auth
/-- Op 5 end to end: from the handler's prefix state through every group (checks, PDA descriptors, metas pairing) to the one CPI. -/
audit_alias oracle_crank_many_chain_to_cpi := TypedOracleAdapterSpecs.oracleAdapter_crankMany_chain_to_cpi
/-- Op 5 signer seeds: after the group loop and the eight `writeSeedPtrs` calls, slot j's signer descriptor and seed words (including group j's adapter key pointer) read as the CPI needs. -/
audit_alias oracle_crank_many_seed_slots := TypedOracleAdapterSpecs.oa_chain_seed_slots
/-- Op 5 issues one CPI to percProg with data byte 0 equal to 27 and 2k accounts. -/
audit_alias oracle_crank_many_cpi := TypedOracleAdapterSpecs.oracleAdapter_crankMany_cpi_target_and_shape
/-- The adapter dispatcher succeeds only on opcodes 0, 1 and 5. -/
audit_alias oracle_dispatch_live_opcodes := TypedOracleAdapterSpecs.oracleAdapter_dispatch_live_opcodes
/-- The companion vault requires a signer to create a fresh receipt. -/
audit_alias fresh_receipt_signer := TypedCompanionFixes.percolatorVault_fresh_receipt_requires_signer

/-! ## 6. Governance and incentives companion modules -/

/-- Finalization is CPI-free, inside the voting window, and needs a strict coin majority of the larger supply. -/
audit_alias governance_finalize := TypedGovernanceSpecs.gov_finalize_requires_strict_majority_and_window
/-- A vote is CPI-free, cast once per canonical record inside the window, and locks the escrow past the window
    end. -/
audit_alias governance_cast_vote := TypedGovernanceSpecs.gov_castVote_no_double_vote_and_locks_past_end
/-- Only the escrow owner exits, and only once every proposal the escrow voted on is closed. The exit pays out of
    the pinned vault into a different initialized token account of the realm mint that the owner names, and
    debits the escrow by the exact amount. -/
audit_alias governance_unlock := TypedGovernanceSpecs.gov_unlock_owner_only_and_disjoint_from_voting
/-- Realm setup needs a mint without freeze authority and pins a single vault without delegate or close
    authority. -/
audit_alias governance_init_pins_vault := TypedGovernanceSpecs.gov_init_pins_unfreezable_single_vault
/-- Proposal creation is CPI-free and writes only the realm and the new proposal. -/
audit_alias governance_create_proposal := TypedGovernanceSpecs.gov_createProposal_writes_only_realm_and_proposal
/-- A lock is voter-signed, pays into the pinned vault and credits the escrow by the exact amount. On a fresh and
    on an existing escrow the recorded owner is the signing voter. -/
audit_alias governance_lock := TypedGovernanceSpecs.gov_lock_credits_exact_amount
/-- Flagship: none of `InitGovRealm`, `CreateProposal`, `CastVote`, `FinalizeProposal`, `LockVoteCoins` and
    `UnlockVoteCoins` can reduce or redirect a voter's escrowed coins, and only the owner's own vote extends
    their lock. SPL transfer semantics are assumed. -/
audit_alias governance_participation_risk_free := TypedGovernanceSpecs.gov_participation_risk_free
/-- Flagship: after any sequence of locks and unlocks the vault covers the sum of all escrow balances. -/
audit_alias governance_escrow_solvency := TypedGovernanceSpecs.gov_escrow_solvency_trace
/-- Every escrow record outside the written spans of a step keeps all its fields. -/
audit_alias governance_escrow_frame := TypedGovernanceSpecs.WritesOnly.escrow_kept
/-- One key tuple has one canonical record address. -/
audit_alias governance_record_unique := TypedGovernanceSpecs.canonicalPda_unique
/-- Realm setup, proposals, votes and finalization are CPI-free. Lock and unlock end in one SPL transfer. -/
audit_alias governance_no_mint := TypedGovernanceSpecs.gov_no_mint_authority_or_treasury
/-- The base emission schedule is monotone, capped by the terminal value, and matches the compiled code. -/
audit_alias incentives_schedule := TypedIncentivesSpecs.incentives_baseEpochMint_monotone_and_capped
/-- The effective emission never exceeds the base schedule and is zero at a zero rate. -/
audit_alias incentives_effective_rate := TypedIncentivesSpecs.incentives_effectiveEpochMint_bounded_and_zero_capable
/-- The canonical pool of an epoch opens only during that epoch and is capped by its effective emission. -/
audit_alias incentives_pool_cap := TypedIncentivesSpecs.incentives_initEpochPool_cap_within_schedule
/-- A claim is owner-signed, single-use, at or after the claim-open slot, and keeps the pool within its cap and
    the terminal emission. -/
audit_alias incentives_claim := TypedIncentivesSpecs.incentives_claimEpoch_strictly_bounded
/-- Any sequence of guarded claims mints at most the summed base schedule. -/
audit_alias incentives_cumulative := TypedIncentivesSpecs.incentives_cumulative_issuance_bounded
/-- Applying a proposal is CPI-free, single-use per canonical marker, timelocked, writes only the config, the
    marker and the target, and preserves the frozen schedule. -/
audit_alias incentives_apply_governance :=
  TypedIncentivesSpecs.incentives_applyGov_cpi_free_timelocked_and_schedule_immutable
/-- Submitting a receipt needs a genuine live receipt of a canonical target, writes only the canonical checkpoint
    and the pool before the claim-open slot, scores only shares not queued for withdrawal, and a same-slot
    resubmission scores zero. -/
audit_alias incentives_submit_receipt := TypedIncentivesSpecs.incentives_submitReceipt_readonly_and_anti_double_count
/-- Every accepted submission of an epoch precedes every claim of it, so claimants share one frozen total score. -/
audit_alias incentives_freeze_before_claim := TypedIncentivesSpecs.incentives_submit_claim_disjoint_windows
/-- Initialization starts with no targets, bounded target and delay parameters, and the full emission rate. -/
audit_alias incentives_birth_bounds := TypedIncentivesSpecs.incentives_init_birth_bounds
/-- The only token-program CPI of the incentives program is the capped mint of a claim. -/
audit_alias incentives_single_cpi := TypedIncentivesSpecs.incentives_only_cpi_is_capped_mint
/-- The receipt offsets read by the incentives program are the live vault and insurance layouts. -/
audit_alias incentives_receipt_layouts := TypedIncentivesSpecs.incentives_receipt_layout_parity
/-- Flagship: governance cannot mint, move funds, change the frozen curve or lift any epoch above it. A new value
    is not in force before `currentEpoch + delay`, the current epoch is unchanged, and settled past epochs are
    unchanged. -/
audit_alias incentives_gov_future_tail_only := TypedIncentivesSpecs.gov_at_best_future_tail_emissions_only
/-- Flagship: receipts cannot be faked or counted twice, queued shares do not score, and forfeiting needs the
    receipt owner. -/
audit_alias incentives_receipt_integrity := TypedIncentivesSpecs.incentives_receipt_no_fake_and_no_double_spend
/-- A past epoch whose pending value was not settled can read a different rate after a later governance write.
    The handlers never read such an epoch (`incentives_no_open_epoch_rewrite`, `incentives_pool_cap`). -/
audit_alias incentives_unsettled_past_epoch := TypedIncentivesSpecs.effValue_unsettled_past_epoch_can_change
/-- No sequence of timelocked writes lifts a rate or weight above `10_000`. -/
audit_alias incentives_schedule_trace_bounded := TypedIncentivesSpecs.schedTrace_bounded
/-- While all writes land within one delay window, every epoch before its end keeps its value. -/
audit_alias incentives_schedule_trace_timelocked := TypedIncentivesSpecs.schedTrace_timelocked

/-- The vault check is the destination check plus token owner, no delegate and no close authority. -/
audit_alias governance_unlock_destination := TypedGovernanceSpecs.gov_unlock_destination_only_adds_vault_checks
/-- `AllocVoteRecord` checks the canonical vote record address and invokes only the System program. -/
audit_alias governance_alloc_vote_record :=
  TypedGovernanceSpecs.gov_allocVoteRecord_system_only_and_canonical_pda
/-- Every invocation of a record allocation tail names the System program account. -/
audit_alias governance_alloc_tail_system_only := TypedGovernanceSpecs.allocTail_system_only
/-- No epoch that still accepts receipts has its weight or mint rate rewritten by `ApplyGovProposal`. -/
audit_alias incentives_no_open_epoch_rewrite := TypedIncentivesSpecs.incentives_no_open_epoch_rewrite
/-- At any slot the only epochs open for submission are the current one and, inside its grace window, the
    previous one. -/
audit_alias incentives_open_submission_epochs := TypedIncentivesSpecs.open_submission_epochs
/-- `AllocRecord` checks the canonical address of each of the four record kinds and invokes only the System
    program. -/
audit_alias incentives_alloc_record :=
  TypedIncentivesSpecs.incentives_allocRecord_system_only_and_canonical_pda
/-- `InitIncentives` needs `mint_authority = Some(["incm", cfg])` and `freeze_authority = None`, and stores that
    mint. -/
audit_alias incentives_init_mint_authority := TypedIncentivesSpecs.incentives_init_checks_mint_and_freeze_auth

/-! ## 7. User stories of the governance and incentives modules -/

/-- A voter cannot lose tokens: no confiscation, a full-reserve unfreezable vault, an exit to any initialized
    token account of the mint, no mint authority or treasury, and System-only record allocation. -/
audit_alias story_gov_voter_cannot_lose_tokens := TypedGovernanceSpecs.story_gov_voter_cannot_lose_tokens
/-- No vote counts twice: one canonical vote record per `(proposal, voter)`, used once. -/
audit_alias story_gov_no_vote_counts_twice := TypedGovernanceSpecs.story_gov_no_vote_counts_twice
/-- A proposal passes only with a strict coin majority inside the window, and voted coins stay locked until
    voting on it is closed. -/
audit_alias story_gov_majority_and_no_time_attack := TypedGovernanceSpecs.story_gov_majority_and_no_time_attack
/-- Governance reaches future emissions only, and never rewrites an epoch that still accepts receipts. -/
audit_alias story_gov_future_emissions_only := TypedIncentivesSpecs.story_gov_future_emissions_only
/-- Issuance never exceeds the birth-frozen schedule, per epoch and in total. -/
audit_alias story_incentives_issuance_strictly_capped :=
  TypedIncentivesSpecs.story_incentives_issuance_strictly_capped
/-- Earning needs no close or move of a position, and every claimant of an epoch shares one frozen split. -/
audit_alias story_incentives_no_close_and_fair_split :=
  TypedIncentivesSpecs.story_incentives_no_close_and_fair_split
/-- No fake receipt and no receipt spent twice. -/
audit_alias story_incentives_no_fake_or_double_spend_receipt :=
  TypedIncentivesSpecs.story_incentives_no_fake_or_double_spend_receipt

end Percolator.Verify.TypedAuditIndex
