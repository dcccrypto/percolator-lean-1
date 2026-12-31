import Percolator.Core.Audit.Exit

/-!
# Percolator.Core.Proofs.ExitForms

My own way out with every premise spelled out, for one state and for every history. The proofs are about these; the
page `Audit/Exit.lean` says the history form in fewer words.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Exit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact Percolator.Core.Audit.Exit

/-- **My own way out** does not depend on anybody else: at most 3 calls that nobody signs close my position in the dead
    market and free its lock (wind down, then refresh, or Op 12 if I am broke, then close). My money falls by no more
    than `lossNow` and `lockAtRisk`, and my gain there stays booked for me, to be claimed once the market is resolved.
    WARNING: each of my other markets that is active with an old price needs one more wind-down first.
    WARNING: if I am broke, the middle call is Op 12. It closes every broke position and every thin one, in other
    markets
    too, and leaves me no free money. -/
def OwnExit : Prop := ∀ (c : Chain) (pid dex mkt vault p : Pubkey),
  Sane c pid dex → ExactCounts c pid dex → VaultCovers c pid dex vault → vault = (Rec.Dex.readBytes
    (c.acctOrEmpty dex).data).vaultPda → (c.acctOrEmpty vault).data.size = 165 → tokens c vault < most →
  DexOf c pid dex →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  MarketOf c pid dex mkt →
  ((marketAt c mkt).status = STATUS_WINDDOWN ∨ ((marketAt c mkt).status = STATUS_ACTIVE ∧
    (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat)) →
  PortfolioOf c pid dex p →
  (∀ l ∈ positions c p, l.market ≠ mkt →
    (marketAt c l.market).status = STATUS_WINDDOWN ∨ (marketAt c l.market).status = STATUS_RESOLVED ∨
    ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market))) →
  ∃ calls c', calls ≤ 3 ∧ Unsigned pid c calls c' ∧
    (∀ l ∈ positions c' p, l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0) ∧
    Headline.money c p ≤ Headline.money c' p + lossNow c p + lockAtRisk c p ∧
    (NoGainCut c mkt [p] → gainKept c' mkt p = gainNow c mkt p)

/-- `OwnExit` in every history, with the assumptions of the exit page. -/
def OwnExitEver : Prop := ∀ (dep : Deployment) (c : Chain) (dex mkt p : Pubkey),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex →
  let vault := (dexAt c dex).vaultPda
  OnlyItSigns dep vault → tokens c vault < most →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  MarketOf c dep.progId dex mkt →
  ((marketAt c mkt).status = STATUS_WINDDOWN ∨ ((marketAt c mkt).status = STATUS_ACTIVE ∧
    (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat)) →
  PortfolioOf c dep.progId dex p →
  (∀ l ∈ positions c p, l.market ≠ mkt →
    (marketAt c l.market).status = STATUS_ACTIVE → Young c (marketAt c l.market)) →
  ∃ calls c', calls ≤ 3 ∧ Unsigned dep.progId c calls c' ∧
    (∀ l ∈ positions c' p, l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0) ∧
    Headline.money c p ≤ Headline.money c' p + lossNow c p + lockAtRisk c p ∧
    (NoGainCut c mkt [p] → gainKept c' mkt p = gainNow c mkt p)

end Percolator.Core.Proofs.Exit
