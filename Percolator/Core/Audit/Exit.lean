import Percolator.Core.Audit.ExactCounts
import Percolator.Core.Audit.Headline
import Percolator.Core.Audit.Never
import Percolator.Core.Audit.OwnerOps
import Percolator.Core.Audit.WithdrawCollateral
import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Program

/-! # Nobody's money gets stuck

A market is dead if it winds down or its price is older than it allows. Its money can still be released, whatever
anybody did before, without anybody's signature, and nobody loses to the release itself.
It takes two slots: the wind-down starts in one, and the market is resolved in a later one. If the wind-down started in
an earlier slot, one is enough. -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Exit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact
open Percolator.Core.Audit.Never (vaultOf)

/-! ### The premises -/

/-- `mkt` is a dead market of `dex`, on a chain that the program made. ASSUMED: nobody but the program can sign for the
vault (so on the real chain), the vault holds fewer than 2^64 - 1 tokens, and no account is larger than Solana
allows. -/
def DeadMarket (dep : Deployment) (c : Chain) (dex mkt : Pubkey) : Prop :=
  Reached Percolator.Core.program dep c ∧ DexOf c dep.progId dex ∧
  OnlyItSigns dep (dexAt c dex).vaultPda ∧ tokens c (dexAt c dex).vaultPda < most ∧
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) ∧ MarketOf c dep.progId dex mkt ∧
  ((marketAt c mkt).status = STATUS_WINDDOWN ∨ ((marketAt c mkt).status = STATUS_ACTIVE ∧
    (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat))

/-- `holders` are the portfolios that have a position in `mkt`: an open one, or a closed one with an unpaid gain. -/
def Holders (c : Chain) (pid dex mkt : Pubkey) (holders : List Pubkey) : Prop :=
  holders.Nodup ∧ (∀ p ∈ holders, PortfolioOf c pid dex p) ∧
  ∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = mkt) → p ∈ holders

/-- WARNING: `p`'s other markets that are still active have a young price. A second market with an old price needs to
be wound down first: anybody can, one more call for each. -/
def OthersAreYoung (c : Chain) (mkt p : Pubkey) : Prop :=
  ∀ l ∈ positions c p, l.market ≠ mkt → (marketAt c l.market).status = STATUS_ACTIVE → Young c (marketAt c l.market)

/-- The wind-down of `mkt` started in an earlier slot than this one. -/
def WoundDownBefore (c : Chain) (mkt : Pubkey) : Prop :=
  (marketAt c mkt).status = STATUS_WINDDOWN ∧ (marketAt c mkt).windDownSlot < c.slot

/-! ### The calls and the money -/

/-! Money is a portfolio's free and locked money (`Headline.money`). The last price of a market is the one that it
has now: winding down stops it. -/

/-- What `p`'s positions lose at the last price of each market, beyond their own unpaid gains. It is paid from the lock
    of that position and then from free money. The refresh settles every market, so losses in other markets are in it;
    money locked for one position never pays for another (`Portfolio.LocksAreSeparate`). -/
def lossNow (c : Chain) (p : Pubkey) : Nat := ((positions c p).map fun l => (-(Headline.booked c l)).toNat).sum
instance (c : Chain) (m : Rec.Market) : Decidable (Young c m) := by
  unfold Young
  infer_instance

/-! Op 12 closes a thin position, and its lock goes to the bankruptcy buffer of its market (`CloseThin`). It does so
only if the portfolio has no free money left. So a broke trader also loses what is left of the locks of thin positions,
each less than one price step. Anybody's Op 12 could take them already before.
What Op 12 really takes is less than one price step of what the position is worth at that moment (`Portfolio`,
sentence 3). The bound here counts its value before any cut, because rounding at other people's closes can raise my
contracts a little. -/

/-- The most that this can cost `p`. Nothing, if the free money covers what each loss exceeds its lock by: then `p` is
    not broke, and the way out needs no Op 12. Else, for each position in an active market with a young price, the
    smaller of the takeover fee and one price step of its value, counted before any cut. -/
def lockAtRisk (c : Chain) (p : Pubkey) : Nat :=
  if ((positions c p).map fun l => (-(Headline.booked c l)).toNat - l.lockedMm.toNat).sum ≤
      (portfolioAt c p).capital.toNat then 0
  else (((positions c p).filter fun l =>
      (marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market)).map fun l =>
    let m := marketAt c l.market
    l.rawBasis.toNat * m.markPrice.toNat / POS_SCALE.toNat * min m.liqFeeBps.toNat m.maxMoveBps.toNat /
      BPS_DEN.toNat).sum
/-- What `p` gains in this market: the unpaid gain with the result at the last price booked. -/
def gainNow (c : Chain) (mkt p : Pubkey) : Nat :=
  (((positions c p).filter (·.market = mkt)).map fun l => (Headline.booked c l).toNat).sum
/-- The unpaid gain of `p` in this market. -/
def gainKept (c : Chain) (mkt p : Pubkey) : Nat :=
  (((positions c p).filter (·.market = mkt)).map (·.posPnl.toNat)).sum

/-- A result before it is cut (`Portfolio.resultOf`). -/
def rawResult (m : Rec.Market) (l : Rec.Leg) : Int := if l.side = SIDE_FLAT then 0 else
  (l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat)
/-- No gain of these holders in this market is cut: what it owes, with all their gains booked, stays below 18 trillion
    dollars. Above that the program drops what does not fit. -/
def NoGainCut (c : Chain) (mkt : Pubkey) (holders : List Pubkey) : Prop :=
  (marketAt c mkt).totalPosPnl.toNat + (holders.map fun p =>
    (((positions c p).filter (·.market = mkt)).map fun l => (rawResult (marketAt c mkt) l).toNat).sum).sum
    ≤ most

/-- What the market owes once every holder's result is booked. -/
def owedThen (c : Chain) (mkt : Pubkey) (holders : List Pubkey) : Nat :=
  (marketAt c mkt).totalPosPnl.toNat + (holders.map (gainNow c mkt)).sum - (holders.map (gainKept c mkt)).sum

/-- The market is resolved and no portfolio has a position in it: every unpaid gain there was claimed into its owner's
free money. Taking money out of a portfolio needs its owner's signature. -/
def Released (c : Chain) (pid dex mkt : Pubkey) : Prop :=
  MarketOf c pid dex mkt ∧ (marketAt c mkt).status = STATUS_RESOLVED ∧
  ∀ p, PortfolioOf c pid dex p → ∀ l ∈ positions c p, l.market ≠ mkt

/-- Each holder has at least what they had, less `lossNow` and `also`, plus their gain at the market's payout ratio. The
ratio is what the market has left when it is resolved over all that it owes then (`owedThen`), at most 1. It has left at
least what its pool holds now: so a lower bound of the payout is known before the first call. -/
def PaidOut (c c' : Chain) (mkt : Pubkey) (holders : List Pubkey) (also : Pubkey → Nat) : Prop :=
  let m := marketAt c' mkt
  m.resolvedDen.toNat = owedThen c mkt holders ∧
  min (marketAt c mkt).realizedPool.toNat (owedThen c mkt holders) ≤ m.resolvedNum.toNat ∧
  m.resolvedNum ≤ m.resolvedDen ∧ ∀ p ∈ holders,
    Headline.money c p + gainNow c mkt p * m.resolvedNum.toNat / m.resolvedDen.toNat ≤
      Headline.money c' p + lossNow c p + also p

/-! ### The promises -/

/-- **Nobody's money gets stuck, and this much of it is theirs.** At most `2 + 3 * holders.length` calls release a dead
market: at most one now, which starts the wind-down, and the rest in any slot `later`. `later` may be this slot if the
wind-down started before it. They need no trader's help: a trader can hand their position over in between, which adds a
portfolio; nobody can open one. (A market without a price has no position.)
A holder who is broke is closed by Op 12, which can cost up to `lockAtRisk` besides the losses. -/
def NobodyStuckEver : Prop := ∀ (dep : Deployment) (c : Chain) (dex mkt : Pubkey) (holders : List Pubkey)
    (later : UInt64),
  DeadMarket dep c dex mkt → Holders c dep.progId dex mkt holders →
  c.slot ≤ later → (c.slot < later ∨ WoundDownBefore c mkt) →
  (∀ p ∈ holders, OthersAreYoung { c with slot := later } mkt p) →
  ∃ first calls c₀ c', first ≤ 1 ∧ first + calls ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c first c₀ ∧
    Unsigned dep.progId { c₀ with slot := later } calls c' ∧ Released c' dep.progId dex mkt ∧
    (NoGainCut c mkt holders → PaidOut c c' mkt holders (lockAtRisk c))

/-- **My own way out** does not depend on anybody else: at most 3 calls close my position in the dead market and free
its lock (wind down, then refresh, or Op 12 if I am broke, then close). My money falls by no more than `lossNow` and
`lockAtRisk`, the second only if I am broke. My gain there stays booked for me, to be claimed once the market is
resolved.
WARNING: if I am broke, the middle call is Op 12. It closes every broke position and every thin one, in other markets
too, and leaves me no free money. -/
def OwnExitEver : Prop := ∀ (dep : Deployment) (c : Chain) (dex mkt p : Pubkey),
  DeadMarket dep c dex mkt → PortfolioOf c dep.progId dex p → OthersAreYoung c mkt p →
  ∃ calls c', calls ≤ 3 ∧ Unsigned dep.progId c calls c' ∧
    (∀ l ∈ positions c' p, l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0) ∧
    Headline.money c p ≤ Headline.money c' p + lossNow c p + lockAtRisk c p ∧
    (NoGainCut c mkt [p] → gainKept c' mkt p = gainNow c mkt p)

/-! ### A market that ran out of contracts -/

/-- An active market in which nobody has a contract. Holders can still have units there. -/
def NoContracts (m : Rec.Market) : Prop := m.status = STATUS_ACTIVE ∧ m.oiLong = 0 ∧ m.oiShort = 0

/-- `holders` are all portfolios with units in `mkt`. -/
def UnitHolders (c : Chain) (pid dex mkt : Pubkey) (holders : List Pubkey) : Prop :=
  holders.Nodup ∧ (∀ p ∈ holders, PortfolioOf c pid dex p) ∧
  ∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = mkt ∧ l.side ≠ SIDE_FLAT) → p ∈ holders

/-- Positions can be opened in `mkt` again: it is active, its price is young and neither side has units. -/
def Reopened (c : Chain) (mkt : Pubkey) : Prop :=
  let m := marketAt c mkt
  m.status = STATUS_ACTIVE ∧ Young c m ∧ m.rawBasisLong = 0 ∧ m.rawBasisShort = 0

/-- `mkt` winds down because its bankruptcy buffer is empty. -/
def WindsDown (c : Chain) (mkt : Pubkey) : Prop :=
  (marketAt c mkt).status = STATUS_WINDDOWN ∧ (marketAt c mkt).bankruptcyBuffer = 0

/-- **A market without contracts opens again.** While units are left with no contract behind them, no trade can open a
position there. At most two calls per holder, in one slot, signed by nobody, clear these units, and positions can be
opened again; or a loss on the way empties the bankruptcy buffer and the market winds down. No holder's money falls by
more than `lossNow` and, if they are broke, `lockAtRisk`; unpaid gains are not spoken of here.
ASSUMED: nobody but the program can sign for the vault, it holds fewer than 2^64 - 1 tokens, no account is larger than
Solana allows, and the price of this market and of the holders' other active markets is young.
WARNING: a holder who is broke is closed by Op 12, in other markets too, and that can wind those down. -/
def MarketOpensAgain : Prop := ∀ (dep : Deployment) (c : Chain) (dex mkt : Pubkey) (holders : List Pubkey),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex →
  let vault := (dexAt c dex).vaultPda
  OnlyItSigns dep vault → tokens c vault < most →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  MarketOf c dep.progId dex mkt → NoContracts (marketAt c mkt) → Young c (marketAt c mkt) →
  UnitHolders c dep.progId dex mkt holders → (∀ p ∈ holders, OthersAreYoung c mkt p) →
  ∃ calls c', calls ≤ 2 * holders.length ∧ Unsigned dep.progId c calls c' ∧
    (Reopened c' mkt ∨ WindsDown c' mkt) ∧
    ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p + lockAtRisk c p

/-! ### Everybody takes their money out -/

/-- The free money of a portfolio. -/
def free (c : Chain) (p : Pubkey) : Nat := (portfolioAt c p).capital.toNat
/-- No position is open. An unpaid gain of a closed one may be left; it stays booked. -/
def NoOpenPosition (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p, l.side = SIDE_FLAT

/-- Portfolios, each with the token account that its owner names for the money. -/
abbrev Leavers := List (Pubkey × Pubkey)
/-- Those who have free money. The program refuses to pay out 0. -/
def asking (c : Chain) (leavers : Leavers) : Leavers := leavers.filter fun l => decide (free c l.1 ≠ 0)
/-- The free money of all those of them who name the account `k`. -/
def paidTo (c : Chain) (leavers : Leavers) (k : Pubkey) : Nat :=
  ((leavers.filter fun l => decide (l.2 = k)).map fun l => free c l.1).sum

/-- One successful withdrawal after the other, in one slot, each the only instruction of its transaction: for each
portfolio of the list its owner, and nobody else, signs for all of its free money, to the account next to it. -/
inductive Leave (pid dex : Pubkey) : Chain → Leavers → Chain → Prop where
  | done (c : Chain) : Leave pid dex c [] c
  | step {p to : Pubkey} {rest : Leavers} {c' : Chain} (d : Withdraw.Call) (mine : d.pid = pid) (here : d.dex.key = dex)
      (whose : d.pfl.key = p) (into : d.dest.key = to) (signs : d.sg = [(portfolioAt d.c p).owner])
      (all : d.amount = (portfolioAt d.c p).capital) (ok : d.ok) (more : Leave pid dex d.after rest c') :
      Leave pid dex d.c ((p, to) :: rest) c'

/-- ASSUMED of the token of the DEX, as it is on Solana: the mint is a mint with the decimals that the DEX noted when
it was made, the vault is no program, and no account is larger than Solana allows. And the vault is not frozen now:
while it is frozen nobody is paid. The claims stay (`Headline.StaysSane` says so without this premise).
WARNING: whoever holds the freeze authority of the mint (Circle, for USDC) can stop all payments for as long as it
wants. -/
structure TokenInOrder (c : Chain) (dex : Pubkey) : Prop where
  mint : let m := c.acctOrEmpty (dexAt c dex).quoteMint
    m.owner = splTokenProgId ∧ m.data.size = 82 ∧ byteArrayRead m.data 45 = 1 ∧
    byteArrayRead m.data 44 = (dexAt c dex).decimals
  vault : (c.acctOrEmpty (vaultOf c dex)).executable = false
  unfrozen : (c.acctOrEmpty (vaultOf c dex)).splState = 1
  sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH

/-- The account `to` can receive the money of the portfolio `p`: a token account of the DEX's mint that is not frozen,
not the vault and no wrapped SOL account. It need not belong to the owner, and several owners can name the same one.
The withdrawal names seven accounts, and they must differ.
WARNING: so a withdrawal is always refused for a portfolio whose owner is the key of the mint itself. -/
structure CanReceive (c : Chain) (dex p to : Pubkey) : Prop where
  token : (c.acctOrEmpty to).isInitSplTokenV1 ∧ (c.acctOrEmpty to).splMint = (dexAt c dex).quoteMint ∧
    (c.acctOrEmpty to).splIsNative = 0
  lives : (c.acctOrEmpty to).lamports ≠ 0 ∧ (c.acctOrEmpty to).executable = false
  differ : [dex, p, (portfolioAt c p).owner, to, (dexAt c dex).quoteMint, vaultOf c dex, splTokenProgId].Nodup

/-- **Everybody can take their money out at the same time.** Whatever anybody did before: take any portfolios of one
DEX without an open position, in any order. If each owner signs one withdrawal of all their free money, every one of
them succeeds, also the last. Each account gets exactly the free money of those who named it, the vault pays exactly
that, no free and no locked money is left in these portfolios, and no other account changes. A withdrawal also takes
off the mark of a bankruptcy (`CloseEmptied`); who makes no call keeps it.
Who has no free money needs no call, and nothing is asked of the account that they name.
ASSUMED: only the program signs for the vault; `TokenInOrder`; `CanReceive`; and each account has room for the sum that
it gets. (On Solana it always has: all tokens of a mint together are a 64 bit number.) -/
def EverybodyCanLeave : Prop := ∀ (dep : Deployment) (c : Chain) (dex : Pubkey) (leavers : Leavers),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex → OnlyItSigns dep (vaultOf c dex) →
  TokenInOrder c dex → (leavers.map (·.1)).Nodup →
  (∀ l ∈ leavers, PortfolioOf c dep.progId dex l.1 ∧ NoOpenPosition c l.1) →
  (∀ l ∈ asking c leavers, CanReceive c dex l.1 l.2 ∧ tokens c l.2 + paidTo c (asking c leavers) l.2 < 2 ^ 64) →
  ∃ c', Leave dep.progId dex c (asking c leavers) c' ∧ c'.slot = c.slot ∧
    (∀ l ∈ asking c leavers, tokens c' l.2 = tokens c l.2 + paidTo c (asking c leavers) l.2) ∧
    tokens c' (vaultOf c dex) + (leavers.map fun l => free c l.1).sum = tokens c (vaultOf c dex) ∧
    (∀ l ∈ leavers, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions c l.1 ∧
      portfolioAt c' l.1 = { portfolioAt c l.1 with
        capital := 0, bankrupt := if free c l.1 = 0 then (portfolioAt c l.1).bankrupt else 0 }) ∧
    ∀ k, k ∉ leavers.map (·.1) → k ∉ (asking c leavers).map (·.2) → k ≠ vaultOf c dex →
      c'.acctOrEmpty k = c.acctOrEmpty k

/-! ### The account goes too -/

/-- The data of a withdrawal of all free money: Op 7 with the number 0. -/
def takeAll : ByteArray := ⟨⟨IxOp.withdrawCollateral :: List.replicate 8 0⟩⟩
/-- The data of Op 19. -/
def closeIt : ByteArray := ⟨⟨[IxOp.closeAccount]⟩⟩

/-- `p` is emptied by one call of its owner, who signs alone. Without free money there is no call. -/
def Emptied (c c₁ : Chain) (pid dex p to : Pubkey) : Prop := (free c p = 0 ∧ c₁ = c) ∨
  ∃ d : Withdraw.Call, d.c = c ∧ d.pid = pid ∧ d.dex.key = dex ∧ d.pfl.key = p ∧ d.dest.key = to ∧
    d.sg = [(portfolioAt c p).owner] ∧ d.ix = takeAll ∧ d.ok ∧ d.after = c₁
/-- `p` is closed by one call of its owner, who signs alone. -/
def ClosedBy (c₁ c' : Chain) (pid p owner : Pubkey) : Prop := ∃ d : OwnerOps.ClosePfl, d.c = c₁ ∧ d.pid = pid ∧
  d.pfl.key = p ∧ d.owner.key = owner ∧ d.sg = [owner] ∧ d.ix = closeIt ∧ d.ok ∧ d.after = c'

/-- **Nobody can keep my empty portfolio open.** Anybody may pay a small amount into it (Op 6), and Op 19 closes only a
portfolio without money. But the two calls, take out everything and close, name no amount: their data is the same
whatever was paid in before. So on every chain that the program reached, a portfolio without positions is closed by
them, one after the other in one slot. All its free money is then at `to`, and all its SOL is the owner's.
ASSUMED: as at `EverybodyCanLeave`, and the owner's account has room for the SOL (on Solana it always has). -/
def OwnerCanAlwaysClose : Prop := ∀ (dep : Deployment) (c : Chain) (dex p to : Pubkey),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex → OnlyItSigns dep (vaultOf c dex) →
  TokenInOrder c dex → PortfolioOf c dep.progId dex p → positions c p = [] → CanReceive c dex p to →
  tokens c to + free c p < 2 ^ 64 →
  let owner := (portfolioAt c p).owner
  (c.acctOrEmpty owner).lamports.toNat + (c.acctOrEmpty p).lamports.toNat < 2 ^ 64 →
  ∃ c₁ c', Emptied c c₁ dep.progId dex p to ∧ ClosedBy c₁ c' dep.progId p owner ∧ c'.slot = c.slot ∧
    tokens c' to = tokens c to + free c p ∧ (c'.acctOrEmpty p).lamports = 0 ∧ ¬ PortfolioOf c' dep.progId dex p ∧
    (c'.acctOrEmpty owner).lamports.toNat = (c.acctOrEmpty owner).lamports.toNat + (c.acctOrEmpty p).lamports.toNat

/-- **Everybody gets out of a dead market.** If the holders of a dead market hold no positions in other markets, then
after calls that nobody has to sign (`NobodyStuckEver`, in the same two slots) all of them can take out all their money,
each with one withdrawal, in any order, in the slot `later`.
If no gain is cut (`NoGainCut`), all their money is then at least what they had, less `lossNow`, plus their gain here at
the market's fixed ratio, rounded down (`PaidOut`). A gain that the market cannot pay in full is paid only at that
ratio: the rest of it does not stay booked. `into` is the token account that each holder names.
ASSUMED: as at `NobodyStuckEver` and `EverybodyCanLeave`, with `CanReceive` asked of every holder, also of one who has
no money to take out; each account has room for all that is in the vault (on Solana it always has).
WARNING: who has an open position in another market too keeps money there as its margin: they can take out what
`Withdraw.Works` allows.
`Proofs/EverybodyOutDeadExample.lean` meets the premises on a chain that the program reached, with two holders. -/
def EverybodyLeavesADeadMarket : Prop := ∀ (dep : Deployment) (c : Chain) (dex mkt : Pubkey) (holders : List Pubkey)
    (into : Pubkey → Pubkey) (later : UInt64),
  DeadMarket dep c dex mkt → Holders c dep.progId dex mkt holders →
  c.slot ≤ later → (c.slot < later ∨ WoundDownBefore c mkt) →
  (∀ p ∈ holders, ∀ l ∈ positions c p, l.market = mkt) →
  TokenInOrder c dex → (∀ p ∈ holders, CanReceive c dex p (into p) ∧
    tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64) →
  let leavers := holders.map fun p => (p, into p)
  ∃ first calls c₀ c₁ c', first ≤ 1 ∧ first + calls ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c first c₀ ∧
    Unsigned dep.progId { c₀ with slot := later } calls c₁ ∧ Released c₁ dep.progId dex mkt ∧
    (NoGainCut c mkt holders → PaidOut c c₁ mkt holders fun _ => 0) ∧
    Leave dep.progId dex c₁ (asking c₁ leavers) c' ∧ c'.slot = later ∧
    ∀ p ∈ holders, positions c' p = [] ∧ Headline.money c' p = 0 ∧ free c₁ p = Headline.money c₁ p ∧
      tokens c' (into p) = tokens c (into p) + paidTo c₁ leavers (into p)

/-! ### A whole DEX -/

/-- `markets` are over: each is dead, or resolved already. -/
def AllOver (dep : Deployment) (c : Chain) (dex : Pubkey) (markets : List Pubkey) : Prop :=
  markets.Nodup ∧ ∀ m ∈ markets, DeadMarket dep c dex m ∨
    (MarketOf c dep.progId dex m ∧ (marketAt c m).status = STATUS_RESOLVED)

/-- `holders` are portfolios of the DEX, among them everybody with a position, and all their positions are in
`markets`. -/
def AllHolders (c : Chain) (pid dex : Pubkey) (markets holders : List Pubkey) : Prop :=
  holders.Nodup ∧ (∀ p ∈ holders, PortfolioOf c pid dex p) ∧
  (∀ p, PortfolioOf c pid dex p → positions c p ≠ [] → p ∈ holders) ∧
  ∀ p ∈ holders, ∀ l ∈ positions c p, l.market ∈ markets

/-- What `p` is paid for the gains in these markets, each at the ratio that its market has in `c'`. -/
def gainsPaid (c c' : Chain) (markets : List Pubkey) (p : Pubkey) : Nat :=
  (markets.map fun m => gainNow c m p * (marketAt c' m).resolvedNum.toNat / (marketAt c' m).resolvedDen.toNat).sum

/-- **Everybody gets out of a DEX whose markets are over**, also who has positions in several of them. First, calls that
nobody has to sign resolve every market and close every position: now they start the wind-downs, at most one for each
market, and everything else happens in any slot `later` (this one, if every wind-down started before it). Then each
holder takes out all their money with one withdrawal, in any order, in that slot, and the last one is still paid.
If no gain is cut in any market (`NoGainCut`), all their money is then at least what they had, less `lossNow`, plus their
gain in each market at that market's fixed ratio, rounded down. For a market that is not resolved yet, the ratio is at
least what its pool holds now over all that it owes (`owedThen`), so a lower bound is known before the first call. A
market that is resolved already keeps the ratio that it has.
ASSUMED: nobody but the program can sign for the vault, the vault holds fewer than 2^64 - 1 tokens, no account is larger
than Solana allows, and every holder can receive the money at `into` (as at `EverybodyLeavesADeadMarket`).
`Proofs/EverybodyOutDexExample.lean` meets the premises on a chain that the program reached: two dead markets, three
holders, two of them with a position in both. -/
def EverybodyLeavesTheDex : Prop := ∀ (dep : Deployment) (c : Chain) (dex : Pubkey) (markets holders : List Pubkey)
    (into : Pubkey → Pubkey) (later : UInt64),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex → OnlyItSigns dep (vaultOf c dex) →
  tokens c (vaultOf c dex) < most → TokenInOrder c dex →
  AllOver dep c dex markets → AllHolders c dep.progId dex markets holders →
  (∀ p ∈ holders, CanReceive c dex p (into p) ∧
    tokens c (into p) + tokens c (vaultOf c dex) < 2 ^ 64) →
  c.slot ≤ later →
  (c.slot < later ∨ ∀ m ∈ markets, (marketAt c m).status = STATUS_RESOLVED ∨ WoundDownBefore c m) →
  let leavers := holders.map fun p => (p, into p)
  ∃ first calls c₀ c₁ c', first ≤ markets.length ∧ first + calls ≤ 2 * markets.length + 18 * holders.length ∧
    Unsigned dep.progId c first c₀ ∧ Unsigned dep.progId { c₀ with slot := later } calls c₁ ∧
    (∀ m ∈ markets, Released c₁ dep.progId dex m) ∧
    ((∀ m ∈ markets, NoGainCut c m holders) →
      (∀ m ∈ markets, (marketAt c m).status ≠ STATUS_RESOLVED →
        (marketAt c₁ m).resolvedDen.toNat = owedThen c m holders ∧
        min (marketAt c m).realizedPool.toNat (owedThen c m holders) ≤ (marketAt c₁ m).resolvedNum.toNat) ∧
      ∀ p ∈ holders, Headline.money c p + gainsPaid c c₁ markets p ≤ Headline.money c₁ p + lossNow c p) ∧
    Leave dep.progId dex c₁ (asking c₁ leavers) c' ∧ c'.slot = later ∧
    ∀ p ∈ holders, positions c' p = [] ∧ Headline.money c' p = 0 ∧ free c₁ p = Headline.money c₁ p ∧
      tokens c' (into p) = tokens c (into p) + paidTo c₁ leavers (into p)

end Percolator.Core.Audit.Exit
