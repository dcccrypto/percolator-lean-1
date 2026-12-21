# Percolator LimitMatcher — Audit Guide (`limit_matcher.so`, #247)

The personal limit-order matcher: each user binds one 896-byte book (`LimitBookCtx`, 8 order
slots) to their Percolator portfolio via `SetPortfolioMatcher`; Percolator Core calls it during
`TradeWithMatcher` (Op 23). It holds no funds and makes no CPI.

An auditor reads three things:

1. **`Impl/LimitMatcher.lean`** — the deployed program (6 handlers + `dispatch`), moved verbatim
   from `Percolator/LimitMatcher.lean` (now an import shim; namespace and `entrypoint` unchanged).
2. **`Audit/LimitMatcher.lean`** — 10 promises + 10 witnesses, stated over the real
   `Percolator.LimitMatcher.dispatch` run as one transaction (`executeChainTxn` /
   `serializeTx`). It imports only `Impl/`, `Percolator.Layout` and `LeanSVM.Svm.Decl`.
3. **This file.**

`Proofs/` (kernel-checked) and `Abi/` (`#guard` cases on the real dispatch) need no human read.
`Check.lean` runs `#core_audit_check Percolator.LimitMatcher` and the hygiene audit.

```bash
lake build Percolator.LimitMatcher.Check
lake env leanchecker --fresh Percolator.LimitMatcher.Check
```

## User story

Alice is long SOL on Percolator and rests a limit buy and a trailing stop in her book.

- Only Alice can place, cancel or cancel-all her orders (P1, P2).
- Nobody can take over her book: it is created once, co-signed by the book account and Alice,
  for a real Percolator DEX (P3, P4).
- Her orders fill only inside a Percolator `TradeWithMatcher` (the current top-level instruction is
  the book's pinned Percolator program, op 23, naming this DEX, her portfolio and this book), for
  her own portfolio bound to this book (P5, P6). A stranger who binds their own portfolio to
  Alice's book, or calls Op 2 directly, fails.
- The trailing-stop crank only ratchets from a fresh, `ACTIVE` market of the pinned DEX, and only
  on an active, untriggered trailing stop of that market (P7, P8).
- No matcher transaction, successful or not, changes any account owned by another program: her
  collateral, tokens, portfolio and markets are untouchable by this program (P9).
- Unknown instructions fail (P10).

## Promises (`Percolator.LimitMatcher.Audit.AllPromises`, proved by `Proofs.audit_complete`)

| # | Op | Promise | Witness | Says |
|---|---|---|---|---|
| 1 | 1, 3, 4 | `BookEditsOwnerOnly` | `BookEditsOwnerOnlyNV` | A successful place / cancel / cancel-all was signed by the owner recorded in a live book (`pid`-owned, 896 B, `MRET`). Witness: all three succeed on one book. |
| 2 | 1, 3, 4 | `BookEditsRejectNonOwner` | `BookEditsRejectNonOwnerNV` | Unsigned, or a book recorded for someone else: fails, accounts unchanged. Witness: same place fails unsigned, succeeds signed. |
| 3 | 0 | `InitBookFreshAndSigned` | `InitBookFreshAndSignedNV` | A successful `InitBook` was co-signed by book and owner, on a fresh (`magic = 0`) 896-byte `pid` account, for a `Dex` owned by the named Percolator program (exact size, `PDEX`). |
| 4 | 0 | `InitBookRejectsHijack` | `InitBookRejectsHijackNV` | Book or owner unsigned, or already initialised: fails, unchanged. Witness: fails without the book's signature, succeeds with it. |
| 5 | 2 | `FillOrdersOwnPortfolioOnly` | `FillOrdersOwnPortfolioOnlyNV` | A successful fill ran inside Percolator Op 23: the instructions sysvar's current top-level instruction (`currentTopIx`, decoded from the account bytes) is the book's pinned Percolator program, opcode 23, accounts 0 / 3 / 5 = book DEX / this portfolio / this book. It ran on a live unpaused book, for a portfolio owned by the book's pinned Percolator program (exact size, `PFLO`), on the book's DEX, owned by the book's owner, and bound to this book. Witness: a real fill (4 @ 100.0). |
| 6 | 2 | `FillOrdersRejectsForeign` | `FillOrdersRejectsForeignNV` | Portfolio of another owner, not bound to this book, paused book, or a fake sysvar: fails, unchanged. Witness: same fill fails with a stranger's portfolio, succeeds with Alice's. |
| 7 | 5 | `CrankTrailingFreshActiveOnly` | `CrankTrailingFreshActiveOnlyNV` | A successful crank read a market owned by the pinned Percolator program (exact size, `MKTP`) of the book's DEX, `ACTIVE`, with `lastOracleSlot ≤ slot ≤ lastOracleSlot + maxStaleness`, on an active, untriggered trailing stop of that market. |
| 8 | 5 | `CrankTrailingRejectsStale` | `CrankTrailingRejectsStaleNV` | Market not `ACTIVE`, or oracle older than `maxStaleness` (or in the future): fails, unchanged. Witness: fails at slot 111, succeeds at 110 (oracle 100, staleness 10). |
| 9 | all | `NeverTouchesForeignAccounts` | `NeverTouchesForeignAccountsNV` | Every funded account owned by another program is exactly as before, for any transaction. Witness: Alice's wallet after a real place. |
| 10 | — | `RejectsUnknownOpcode` | `RejectsUnknownOpcodeNV` | Empty data or opcode ≥ 6: fails, unchanged. Witness: opcode 6 fails where opcode 4 succeeds. |

All promises quantify over every chain state and every transaction meeting `LocalTxSetup`
(Agave size / count / packet bounds, distinct account keys). P9 uses `AgaveTxBounds` from the same
setup.

## Named trust assumptions

- **Clock:** the runtime supplies the transaction slot (P7, P8).
- **Instructions sysvar:** the account at `Sysvar1nstructions…` holds the real top-level
  instruction list (Agave layout, decoded by `Audit.currentTopIx`) (P5, P6).
- **Counterparty:** which order fills and at what price is the owner's resting order against the
  taker's offer; Percolator Core enforces the trade itself.
- **TCB:** Lean kernel (`[propext, Classical.choice, Quot.sound]`), the pinned lean-svm
  certified lowering, the Agave runtime.

## Certified binary

`lake build lean-svm:lean-svm` then
`lean-svm build Percolator.LimitMatcher Percolator.LimitMatcher.entrypoint -o build/limit_matcher.so --certify`:
CERTIFIED, 20,088 B, sha256 `d32d93141776af41de6a1aeaff27c6a511b5a935f0d73165c89cf4a55848b936`
= the pin in `Percolator/Verify/TypedCertifiedLimitMatcher.lean`. The bytes are unchanged by this
port, so the existing LiteSVM tests (19, 25, 28, 30, 43, 44) are unaffected.

## DSL status (#128)

No handler is moved onto the DSL in this change (bytes identical). Read, not tried:
- Op 0 `InitBook`, Op 5 `CrankTrailing`: one writable target; look like `VerifiedHandler` /
  `VerifiedHandlerEv` candidates (Op 5 compares the market's owner to a field of the book).
- Ops 1 / 3 / 4: write an order slot chosen by an instruction byte, plus a conditional OCO
  partner unlink at a second data-dependent slot; need indexed writes.
- Op 2 `FillOrders`: k offers × 8-slot scan with early exit, and a byte-level parse of the
  instructions sysvar; need a loop with early exit and a sysvar reader.

## Not covered

- Post-state of the book (which bytes each op writes) is not promised; P1–P8 are guard
  promises (+ unchanged-on-reject), P9 is the frame. The `#guard` cases check a fill writes quote
  `(100.0, 4)` and leaves 6, and a crank moves the watermark.
- Fill pricing (limit / trigger / TWAP / FOK / reduce-only / OCO) is not promised here.
- `Proofs/Model.lean` keeps the 12 model-level lemmas from the old file (layout, TWAP gate in
  `Nat`, OCO pairing model, trigger directions); `audit_complete` does not use them (checker
  `DEAD PROOFS`), `oco_sync_cancels_partner` is used by `Verify/PromiseRewardAndOracles`.
