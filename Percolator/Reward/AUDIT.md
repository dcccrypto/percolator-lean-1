# RewardModule audit guide

`Percolator.RewardModule` is the buy-and-burn reward program: each epoch it auctions a pot of quote
tokens (collected from Percolator through `ClaimReward`) for target tokens, burns the target tokens in
one CPI at settlement, and lets each bidder claim a pro-rata share of the pot.

The promises are stated over the real compiled `Percolator.RewardModule.dispatch` (the function whose
certified ELF is `build/reward_module.so`, 38720 B, sha256 `db6e906d...`, unchanged by this split).

- Program: [`Impl/RewardModule.lean`](Impl/RewardModule.lean) (5 handlers + dispatch + entrypoint)
- Promises (read this): [`Audit/Reward.lean`](Audit/Reward.lean)
- Kernel-checked proofs (no human read needed): [`Proofs/`](Proofs/) — `audit_complete` in [`Proofs/Reward.lean`](Proofs/Reward.lean)
- Fixtures and `#guard` cases on the real dispatch: [`Abi/Fixtures.lean`](Abi/Fixtures.lean), [`Abi/Cases.lean`](Abi/Cases.lean)
- Checker: [`Check.lean`](Check.lean) (`#core_audit_check Percolator.Reward` + hygiene on `Audit.` and `Proofs.`)

## Reading Lean as a Rust engineer

| Lean | Rust mental model |
|---|---|
| `def P : Prop := ∀ c pid ms sg ix cpiH, ...` | A claim about every chain, account list, signer set, instruction and token-program behaviour. |
| `theorem p_proved : P` | The kernel checked the claim for all inputs. |
| `A → B` | If `A` holds then `B` holds. |
| `∃ x, ...` | There is a concrete `x` (a test the kernel ran). |
| `rewardOk c pid ms sg ix cpiH = true` | `dispatch` returned `Ok` on the serialized transaction, with token-program behaviour `cpiH`. |
| `runReward c pid ms sg ix` | The chain after the transaction (equal to `c` when it errors). |
| `LocalTxSetup c ms sg ix pid` | The transaction fits Solana limits and lists each account once. |
| `*NV` | A non-vacuity witness: a concrete transaction that meets the promise's premise. |

## Promises

| # | Op | Promise | Witness | In plain terms |
|---|---|---|---|---|
| 1 | 4 `ClaimQuote` | `ClaimQuoteOwnerOnly` | `ClaimQuoteOwnerOnlyNV` | For any token program, a successful claim was signed by the bidder recorded in the receipt, the receipt is a live bid of this program for that config, epoch and epoch id, the epoch is settled, and the payout comes from the config's own quote vault and mint. |
| 2 | 4 `ClaimQuote` | `ClaimQuoteRejectsUnauthorized` | `ClaimQuoteRejectsUnauthorizedNV` | If the bidder did not sign, or the receipt names another bidder, or the receipt is not a live bid (already claimed), the claim fails under every token program and the chain is unchanged. The witness is one fixture that fails unsigned and succeeds signed. |
| 3 | 2 `SubmitBid` | `SubmitBidOpenEpochOnly` | `SubmitBidOpenEpochOnlyNV` | For any token program, a successful bid was signed by the bidder, went into the config's active, unsettled epoch strictly before its end slot, used the config's escrow, target mint and token program, did not pay from the escrow itself, and either created a fresh receipt that signed its own creation or added to the same bidder's receipt for the same epoch. |
| 4 | 3 `SettleEpoch` | `SettleEpochAfterEndOnly` | `SettleEpochAfterEndOnlyNV` | For any token program, a successful settle acted on the config's active, unsettled epoch at or after its end slot, and burned from the config's own escrow, mint and token program. |
| 5 | 2 `SubmitBid` | `SubmitBidRejectsUnsignedOrClosed` | `SubmitBidRejectsUnsignedOrClosedNV` | A bid the bidder did not sign, or sent at or after the end slot, or into a settled epoch, fails under every token program and the chain is unchanged. The witness is one bid that fails without the bidder's signature and succeeds with it. |
| 6 | 3 `SettleEpoch` | `SettleEpochRejectsEarly` | `SettleEpochRejectsEarlyNV` | A settle sent before the end slot fails under every token program and the chain is unchanged. The witness fails at slot 99 and succeeds at the end slot 100. |

The clearing formulas and their 14 `Nat` facts (paid quote never exceeds the pot and paid plus
rollover equals it, all bidders' payouts sum to at most the paid quote, the reserve-rate ratchet stays
within 2x and above its floor, ...) moved unchanged to [`Clearing.lean`](Clearing.lean). They are about
`Nat` formulas, not the `UInt64` handlers, and are outside `Audit/` and `Proofs/`.

## Named trust assumptions

1. `Clock`: the runtime's Clock sysvar returns the chain slot (`getSlot` is the `sol_get_clock_sysvar` syscall in the LeanSVM model).
2. `TokenProgram`: promises 1-6 hold for every `cpiH : VerifyCpiHandler`; the witnesses use the default SPL model (`defaultCpiHandler`).
3. `LocalTxSetup.keys`: universal promises assume each account key appears once in the transaction.

## Coverage and what is not audited here

- Ops 0 `InitReward` and 1 `StartEpoch` have no promise yet. Op 1 is the one most worth adding next
  (it pulls quote from Percolator by CPI and opens an epoch).
- Payout amounts and book updates of ops 2-4 (exact receipt amount, pot debit, receipt close and rent
  refund) are not stated; promises 1-6 are guard promises (who and when), not effect promises.
- The claim and settle witnesses take the no-CPI arms: the claim pays 0 (empty pot) and the settle has
  no bids (no burn). The bid witnesses run the SPL `TransferChecked` CPI (default SPL model).
- Token-2022 extension handling in `InitReward` (TLV walks) is not stated.

## DSL fit (lean-svm#128)

The program stays hand-written `SolanaM`; none of the five ops fits a current DSL shape. Gaps, by op:

| Op | What the op needs | Missing in the DSL |
|---|---|---|
| 0 `InitReward` | target mint / token program may alias the quote ones (dup markers); 12 or 13 accounts; Token-2022 mint TLV walk; SHA-256 PDA check of the authority; whole-record init | aliased accounts, variable account count, TLV guard, PDA-derivation guard |
| 1 `StartEpoch` | CPI to Percolator `ClaimReward`, then read the vault balance delta and write the epoch | read-after-CPI, PDA-signed callee call, variable-length writes |
| 2 `SubmitBid` | `TransferChecked` (SPL or Token-2022), then credit the escrow balance delta; fresh vs existing receipt | read-after-CPI, branch on account state, Token-2022 effect |
| 3 `SettleEpoch` | PDA-signed `Burn` (or transfer to a sink when `burnMode = 1`), no CPI when there are no bids, 7th account only in sink mode | `Burn` as a `CpiEffect`, token program chosen from config, optional CPI, optional account |
| 4 `ClaimQuote` | write 3 program-owned accounts, move rent lamports, close the receipt, PDA transfer only when payout > 0, dust sweep | 3 targets + lamport move, close alongside writes and CPI, optional CPI |

`SettleEpoch` is the closest: it would fit `Query.CpiUpdate2` (2 targets) if the burn CPI could be the
raw `after` step.

## How to check

```
lake build Percolator.Reward.Check          # prints AUDIT_SURFACE[Percolator.Reward] and both hygiene PASSED lines
lake env leanchecker --fresh Percolator.Reward.Proofs.Reward
scripts/build-and-test.sh                    # rebuilds build/reward_module.so (certified) and runs the LiteSVM reward suite
```
