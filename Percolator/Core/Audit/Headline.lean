import LeanSVM.Verify.PromiseHistory
import Percolator.Core.Audit.CreateMarket
import Percolator.Core.Audit.Cranks
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Program
import Percolator.OnlyItSigns

/-! # Read this first: what Core promises

The sentences written out as a `def` are proved in `Proofs`. Where a point is proved only in part, it says so.

Every market is paid for by its own capital. Its CROSS-MARGIN BUFFER pays winners before the losers have paid, its
BANKRUPTCY BUFFER pays what a loser cannot. Anybody may open a market; it is as good as the capital behind it.

**NO RUG.** While a position is open, nobody can withdraw the money it needs: not its owner, not another trader, and not
whoever funded the cross-margin buffer or the bankruptcy buffer. That money can only go through price moves, trades and
fees, or when a market ends. (`NoRug`, on the page `Audit/NoRug.lean`.)
NOT PROMISED: that the bankruptcy buffer is large enough. Its key cannot take it below the share of the open positions'
worth that the market's creator chose (0 protects nothing). It can start below the share, and positions can open or the
price can rise while it is below: they are not refused.
NOT COVERED: the part above the maintenance margin can be lost through price moves in another market, also one that the
trader runs.

1. CAPITAL, cross margin. Paid money (free money and all locks) is shared by all my positions.
   a) Book every result at the current prices. If my paid money then covers all my maintenance margins, nobody takes
      over or closes a position of mine, whatever each single market did.
   b) Unpaid gains count too. Take my paid money and add the result of every position at the current prices: a loss
      always, a gain only in an active market with a young price. While that covers all my maintenance margins, a
      call that I did not sign can take or close a live position of mine only if the position's own money is below
      three fifths of its margin. Its own money: my free money after my other losses, its lock and its own result
      (`CoveredByGains`).
   c) A new position asks for the initial margins, nothing more: my money and my credit must cover them.
   d) If every position is in an active market and every trader's paid money covers that trader's losses, anybody
      can turn every gain into cash, over all markets together (`EveryGainBecomesCash`).
   A gain is paid at once and in full, and then counts like any money, if the market is active and (fields of the
   market):
       totalPosPnl <= realizedPool + min(crossMarginBuffer, (crossMarginBuffer + crossMarginLent) * maxFrontBps /
       10000 - crossMarginLent)
   Otherwise an active market pays what its pool holds beyond what it owes everybody else:
       my gain - (totalPosPnl - realizedPool), or nothing if that is not above 0
   What is not paid stays booked for me (`PortfolioText.GainsPaidOrKept`). Until it is paid it counts as credit for
   opening, up to what its market can pay now, and never for a withdrawal.
2. ISOLATION. A market pays only out of its own money. When a loser cannot pay, its bankruptcy buffer pays; a bankruptcy
   ends the market only if its bankruptcy buffer is empty afterwards: then it winds down. A portfolio with no position
   in it is not touched, except one that a bankruptcy emptied: anybody may close it and keep its rent (`CloseEmptied`).
NO FREE RIDE. Below its required margin, anybody can take a position over. Once less than one price step is left at
   stake, anybody can close it (`Takeover.Works`, sentence 2, with `CanBeTaken`; `CloseThin.NoFreeRide`).
   A takeover needs a lock that is not full, and too little money and unpaid gain behind it (`CanBeTaken`); money or a
   gain elsewhere cannot hold it off once free money, the lock and the position's own unpaid gain are below three fifths
   of its margin. It also needs somebody with the money for it.
   A close (Op 12) needs no money. It happens only if no money is left free and the position has no unpaid gain. "One
   price step" is the smaller of one price step and the takeover fee, of the position's value. The price is young, and
   the close does not leave the bankruptcy buffer empty. The lock goes to that bankruptcy buffer and the other side
   gives up as many contracts, as at a bankruptcy. A lock this small is far below three fifths of the margin, so 1a and
   1b stay true.
3. PERMISSIONLESS. Anybody can create a market, whatever markets exist already (`CreateMarket.Works`: the call succeeds
   exactly when allowed, and what is allowed asks nothing about any other market or any admin's key).
4. SAFE POOLS. Only price risk costs a market's capital, no trader's trick. The bankruptcy buffer pays only the part of
   a loss that is larger than the position's unpaid gain and locked money, and a lock shrinks only by its own loss or
   with its units. Lent cross-margin buffer is back once every position is settled, while the market is active (with one
   exception, 4b). And when every portfolio is up to date, no active market owes a gain (4g). The loser's own money pays
   first. The bankruptcy buffer pays only for the price moves after that money is gone, and each price update adds at
   most one step of the market's larger side (4a, 4h). So the later the keeper, the more it can cost. (An update moves
   price and funding together at most `maxMoveBps`, half of it in the slot after the last one.)
   The cross-margin buffer is lent against the limit above only, whoever owes the money. It is lost only if the market
   winds down with debts beyond its bankruptcy buffer.
   WARNING: a market's losers may not be able to pay its winners in full. What a loser cannot pay from their own
   money, the bankruptcy buffer pays first, as far as it reaches. While the market is active, cross-margin buffer may
   also be lent, up to the market's limit, so that winners are paid early, in full. No cross-margin buffer is lent to
   pay a part. When a market is resolved, every unpaid gain gets the same share of what is in the pool. The pool holds
   what losers and the bankruptcy buffer paid in and no winner has got yet, less what repaid the loan. Cross-margin
   buffer that was not lent is not shared out.

FUNDING HAS A CEILING (4j). Example: a position of $10,000, a funding cap of 0.1%. Over 72,000 slots (8 hours at 400 ms
a slot) funding costs at most $10, or a little more if the price rises on the way, plus what the market already owed
when I started. The rule: over any time, funding costs a contract at most the market's cap for that time, on the highest
price of that time, plus what was owed at the start. The cap is the smaller of the funding cap and `maxMoveBps`. NOT
COVERED: a market in which a bankruptcy has cut a side.

A PORTFOLIO WITH A MATCHER: only its own matcher can trade for it without its owner's signature, in Op 23. In every
other call 1a, 1b and 2a hold for it too (`CallWithout`). 2b and 4 hold for every portfolio.
What Op 23 can cost a user of the PropAMM: `Matchers/Audit/PropAmmWithCore`.
NOT OURS: whether settings, fees and capital are enough for a real asset, including a price that runs away faster than
`maxMoveBps` lets the market follow.
LEAVING: a market's settings never change. Its bankruptcy buffer key may take out the bankruptcy buffer at any time,
above the market's share of the open positions' worth, and all of it once no position is open. Its cross-margin buffer
key may take out cross-margin buffer at any time, as far as the market does not need it for the gains it owes (NO RUG),
and all that is not lent once the market is resolved.
A trader reduces at the mark at any time if somebody takes the other side, or claims after the wind-down, or,
when every market is over, with everything at once (`Exit.EverybodyLeavesTheDex`).

WHAT IS LEFT, and is not a bug:
* A market that cannot pay everybody pays in the order of the refreshes, and anybody may refresh any winner. Who is
  refreshed early is paid a part at once if they are owed more than what is missing; who is owed less is paid
  nothing for now. A winner whose gain is not booked yet is not counted at all: who is refreshed
  first can take the whole pool. All of them can get less for it if the market is resolved without having collected
  enough for everybody. If it collects enough, everybody is paid in full.
* Cross margin covers FREE money only. A loss larger than my free money, that position's own lock and its own unpaid
  gain closes that position, even if other locks hold more. Those locks stay with their markets. So I keep the money
  locked in A, while B's bankruptcy buffer, or its other traders if the bankruptcy buffer is empty, bear the rest of my
  loss in B. This happens only while my paid money does not cover my margins (1a).
* For when a position can be taken or closed, the one difference to one account for everything is the three fifths
  floor of 1b, and that an unpaid gain elsewhere
  pays no loss: it can hold off a takeover, not the closing of a broke position. Both matter only while a gain is
  unpaid.
* So who trades in A and B and goes broke through B has less free money for A. A scam market can take all free money of
  those who trade in it, and that position's lock. Never another lock. Older markets are paid from free money first.
* An unpaid gain in any active market with a young price (my own market too) holds off a takeover of my other positions
  until that position has less than three fifths of its margin. Traders of that other market carry this.
* The first time somebody else's closed position cuts my side of a market, my maintenance margin there can rise, by at
  most a millionth of a dollar per started 2 coins (2,000,000 contracts). Covered to the last unit, I am short at the
  next call.
* If a closed broke position held every contract of its side, the other side is out too: its units are worth nothing,
  and the market takes no new position until every one of them is cleared. Anybody may clear them, after a refresh.
  Each clearing takes its units off, and a side on which nobody holds a position has none left.
* A market whose oracle stops blocks my new positions until someone starts its wind-down (its `maxStaleness`).
* At most 8 positions. -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Exit
open LeanSVM LeanSVM.Verify

/-- So many successful calls of the program in one slot, each the only instruction of its transaction, and NOBODY signs
    any of them. (A transaction has a fee payer who signs for the fee; the program does not look at that signature
    here.) -/
inductive Unsigned (pid : Pubkey) : Chain → Nat → Chain → Prop where
  | done (c : Chain) : Unsigned pid c 0 c
  | step {op : UInt8} {n : Nat} {c' : Chain} (d : Attempt Percolator.Core.program op 0) (mine : d.pid = pid)
      (nobody : d.sg = []) (ok : d.ok) (rest : Unsigned pid d.after n c') : Unsigned pid d.c (n + 1) c'

end Percolator.Core.Audit.Exit

namespace Percolator.Core.Audit.Headline

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText (resultOf)

/-- One instruction of Core that succeeded, in a sane DEX. Any accounts, signers and data, matchers included. -/
def Call (dep : Deployment) (dex : Pubkey) (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (c' : Chain) :
    Prop :=
  dep.entrypoint = Percolator.Core.program ∧ Sane c dep.progId dex ∧
  ∃ data calls, EntryStep dep c (.ours metas sg data calls) c'

/-- `Call`, and `p` had no part in it: `p`'s owner did not sign, and if `p` names a matcher, it is not a trade with a
    matcher (Op 23). -/
def CallWithout (dep : Deployment) (dex p : Pubkey) (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (c' : Chain) : Prop :=
  dep.entrypoint = Percolator.Core.program ∧ Sane c dep.progId dex ∧ (portfolioAt c p).owner ∉ sg ∧
  ∃ data calls, EntryStep dep c (.ours metas sg data calls) c' ∧
    (byteArrayRead data 0 = IxOp.tradeWithMatcher → (portfolioAt c p).matcherCtx = Pubkey.zero)

/-- The DEX's vault is there, and nobody but the program can take out of it: a token account of the DEX's mint that
    owns itself, with no allowance and no close authority, and not a wrapped SOL account. The mint's freeze authority
    may have frozen it: then nothing can be paid in or out until it is thawed, and nothing is lost. -/
def VaultIsThere (c : Chain) (dex : Pubkey) : Prop :=
  let d := dexAt c dex
  let v := c.acctOrEmpty d.vaultPda
  IsLiveSplAccount v ∧ v.splMint = d.quoteMint ∧ v.splOwner = d.vaultPda ∧ v.splDelegateOpt = 0 ∧ v.splCloseAuthOpt
    = 0 ∧
  v.splIsNative = 0

/-- 0. In every history, whatever anybody does, every DEX is sane. Where no outsider can sign for its vault, the vault
    also stays usable and holds what the DEX owes. -/
def StaysSane : Prop := ∀ (dep : Deployment) (c : Chain) (dex : Pubkey), Reached Percolator.Core.program dep c →
  DexOf c dep.progId dex →
  let vault := (dexAt c dex).vaultPda
  Sane c dep.progId dex ∧ (OnlyItSigns dep vault → VaultIsThere c dex ∧ VaultCovers c dep.progId dex vault)

/-- 0b. One call at a time, on any chain: no operation spoils a sane DEX, not even with records of a DEX that is not
    sane. Op 13 needs more: it takes the market that the position names, and does not look which DEX that market is of.
    So for Op 13 every DEX must be sane before, as sentence 0 says they are. -/
def KeepsSane : Prop := ∀ (op : UInt8) (d : Attempt Percolator.Core.program op 0) (dex : Pubkey), d.ok →
  (op = IxOp.clearDeadLeg → ∀ other, Sane d.c d.pid other) → Sane d.c d.pid dex → Sane d.after d.pid dex

/-! ## 1. Capital -/

def money (c : Chain) (p : Pubkey) : Nat :=
  (portfolioAt c p).capital.toNat + (portfolioAt c p).totalLockedMm.toNat
def sided (c : Chain) (p : Pubkey) : List Rec.Leg := (positions c p).filter (·.side ≠ SIDE_FLAT)
/-- No position in market `k` has lost more, since it was last settled, than one booking can take. -/
def LossesFit (c : Chain) (pid dex k : Pubkey) : Prop := ∀ p, PortfolioOf c pid dex p →
  ∀ l ∈ sided c p, l.market = k →
    -(Impl.Settle.most.toNat : Int) ≤ (l.rawBasis.toNat : Int) *
      ((index (marketAt c k) l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat)

/-- `Reached`, on a way where before every step every loss in market `k` still fits (`LossesFit`). -/
def ReachedWithLossesInFull (dep : Deployment) (dex k : Pubkey) (c : Chain) : Prop :=
  dep.entrypoint = Percolator.Core.program ∧ dep.progId ≠ systemProgId ∧
  ∃ c₀ history, StartsNew dep.progId c₀ ∧
    HistoryPath (fun a e b => LossesFit a dep.progId dex k ∧ EntryStep dep a e b) c₀ history c

/-- A position's result at the current price, not yet booked. -/
def result (c : Chain) (l : Rec.Leg) : Int :=
  resultOf (marketAt c l.market) (marketAt c l.market).totalPosPnl.toNat l
/-- The gain of a position with its result booked, or what is left of a loss after it (negative). -/
def booked (c : Chain) (l : Rec.Leg) : Int := l.posPnl.toNat + result c l
def worthNow (c : Chain) (p : Pubkey) : Int := money c p + ((positions c p).map (booked c)).sum
def marginNow (c : Chain) (p : Pubkey) : Nat := ((sided c p).map fun l => mm l (marketAt c l.market)).sum
def NoGainWaits (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p, 0 < booked c l →
  let m := marketAt c l.market
  let owed := m.totalPosPnl.toNat - l.posPnl.toNat + (booked c l).toNat
  CanPay { m with totalPosPnl := UInt64.ofNat owed }

/-- **1a.** I am covered at the current prices and no gain waits: a call without me keeps every live position. -/
def NobodyTakesWhatIsCovered : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg,
  CallWithout dep dex p c metas sg c' → PortfolioOf c dep.progId dex p →
  NoGainWaits c p → (marginNow c p : Int) ≤ worthNow c p →
  ∀ l ∈ sided c p, (marketAt c l.market).status = STATUS_ACTIVE → contracts l (marketAt c l.market) ≠ 0 →
    ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis

/-! **1a** is proved (`nobodyTakesWhatIsCovered` in `Proofs/CoveredRows.lean`). **1b** is at the end of this page.

**1c.** What a trade asks of a trader over all markets, unpaid gains included as credit, is the sentence
`MoreNeedsAll` of the trade page (`Audit/Trade.lean`). -/

/-! ## 2. Isolation -/

def marketKeys (c : Chain) (p : Pubkey) : List Pubkey := (positions c p).map (·.market)

/-- **2a.** A call without me that names no market of mine leaves my positions and takes no money. -/
def Untouched : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg,
  CallWithout dep dex p c metas sg c' → PortfolioOf c dep.progId dex p →
  (∀ k ∈ marketKeys c p, ∀ m ∈ metas, m.key ≠ k) →
  positions c' p = positions c p ∧ money c p ≤ money c' p

/-- **2b.** A market's money (pool, cross-margin buffer, fees, bankruptcy buffer) falls only to pay somebody with a
    position in it, or at the request of its cross-margin buffer, bankruptcy buffer or reward key. -/
def PaysOnlyItsOwn : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → MarketOf c dep.progId dex k →
  owedBy c' dep.progId dex k < owedBy c dep.progId dex k →
  (∃ m ∈ metas, PortfolioOf c dep.progId dex m.key ∧ k ∈ marketKeys c m.key) ∨
  (marketAt c k).crossMarginBufferAuth ∈ sg ∨ (marketAt c k).bankruptcyBufferAuth ∈ sg ∨
      (marketAt c k).rewardRecipient ∈ sg

/-! ## 4. Safe pools -/

/-- What a position has lost beyond the money that only it can use: its unpaid gain and its lock. -/
def shortBy (c : Chain) (l : Rec.Leg) : Nat := (-(booked c l)).toNat - l.lockedMm.toNat
def shortIn (c : Chain) (k p : Pubkey) : Nat := (((positions c p).filter (·.market = k)).map (shortBy c)).sum

/-- **4a.** A bankruptcy buffer falls only by its key, or by no more than the positions in the call have lost beyond
    their own money, each portfolio counted once. Free money and other positions can only make that smaller. The same
    bound holds in the call that resolves a market, if the bankruptcy buffer has a key. Once a market is resolved, such
    a bankruptcy buffer falls only by its key. A bankruptcy buffer without a key goes to the cross-margin buffer or the
    rewards when a resolved market owes no gain any more. -/
def BankruptcyBufferPaysOnlyPriceRisk : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → MarketOf c dep.progId dex k → (marketAt c k).bankruptcyBufferAuth ∉ sg →
  (((marketAt c' k).status = STATUS_RESOLVED → (marketAt c k).bankruptcyBufferAuth ≠ Pubkey.zero) →
    (marketAt c k).bankruptcyBuffer.toNat - (marketAt c' k).bankruptcyBuffer.toNat ≤
      ((metas.map (·.key)).eraseDups.map fun p => if PortfolioOf c dep.progId dex p then shortIn c k p else 0).sum) ∧
  ((marketAt c k).status = STATUS_RESOLVED → (marketAt c k).bankruptcyBufferAuth ≠ Pubkey.zero →
    (marketAt c k).bankruptcyBuffer ≤ (marketAt c' k).bankruptcyBuffer)

/-- **4b.** Lent cross-margin buffer is back once every position of an active market is settled. Except in a market
    where one position once lost more than 18 trillion dollars (2^64 - 1 units) between two settlings; what is above
    that is dropped, see `resultOf`. -/
def LentCrossMarginBufferComesBack : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c : Chain),
  ReachedWithLossesInFull dep dex k c → MarketOf c dep.progId dex k → (marketAt c k).status = STATUS_ACTIVE →
  (∀ p, PortfolioOf c dep.progId dex p → ∀ l ∈ sided c p, l.market = k →
    l.entryK = index (marketAt c k) l.side) →
  (marketAt c k).crossMarginLent = 0

/-- **4c.** A lock shrinks only by its position's own loss, or together with its units (a takeover's fee comes out of
    the units taken). -/
def LockStaysWithUnits : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → PortfolioOf c dep.progId dex p →
  ∀ l ∈ sided c p, ∀ l' ∈ sided c' p, l'.market = l.market → l'.side = l.side →
    min ((l.lockedMm.toNat - (-(booked c l)).toNat) * l'.rawBasis.toNat / l.rawBasis.toNat) l'.cachedMm.toNat ≤
      l'.lockedMm.toNat

/-- What an update `gap` slots after the last one may move: half of `maxMoveBps` in the very next slot. -/
def limit (m : Rec.Market) (gap : Nat) : Nat :=
  if gap = 1 ∧ 1 < m.maxMoveBps.toNat then m.maxMoveBps.toNat / 2 else m.maxMoveBps.toNat
/-- What these updates may take from a position, from price `p` to price `q`. Update `i` moves the price by at most
    `limits[i]` parts in 10000, and the position loses at most as much, price move and funding together. `loss` is
    the sum, per unit. -/
def Takes : List Nat → Nat → Nat → Nat → Prop
  | [], p, q, loss => q = p ∧ loss = 0
  | e :: es, p, q, loss => ∃ p' now rest, (p' - p) + (p - p') ≤ p * e / 10000 ∧ now ≤ p * e / 10000 ∧
      loss = now + rest ∧ Takes es p' q rest
/-- A position outlasts these updates: whatever the price and the funding do within them, the margin that it needed at
    the start pays what they take and the liquidation fee at the end, rounding included. -/
def Outlasts (m : Rec.Market) (limits : List Nat) : Prop := ∀ p q loss units fee : Nat, Takes limits p q loss →
  fee ≤ units * q / POS_SCALE.toNat * m.liqFeeBps.toNat / 10000 →
  units * loss / POS_SCALE.toNat + fee ≤
    (units * p + POS_SCALE.toNat - 1) / POS_SCALE.toNat * m.mmBps.toNat / 10000
/-- A market's margin covers `slots` slots without anybody acting: the first update in them may move the price fully,
    and then any updates come, each `gap` slots after the one before. -/
def Covers (m : Rec.Market) (slots : Nat) : Prop := ∀ gaps : List Nat, (∀ g ∈ gaps, 0 < g) → gaps.sum < slots →
  Outlasts m (m.maxMoveBps.toNat :: gaps.map (limit m))

/-- A margin covers `slots` slots and not one more: with one slot more there is a price path on which loss and fee
    exceed the margin. -/
def CoversExactly (m : Rec.Market) (slots : Nat) : Prop := Covers m slots ∧ ¬ Covers m (slots + 1)

/-- **4d.** How long a margin lasts. (a) Every market that Op 2 creates outlasts five full price moves (updates with a
    pause between them), and three fifths of its margin covers three moves. (b) A margin covers `slots` slots, with an
    update in every one of them, whenever `slots + 1` half moves, enlarged by the room itself, fit into the room for the
    price that the margin leaves after the fee. (c) With 10% margin and 0.5% fee, a move limit of 0.25 / 0.20 / 0.12 /
    0.08% covers 71 / 89 / 149 / 224 slots. These windows cannot be longer: with one slot more there is a price path
    on which loss and fee exceed the margin. Funding is in all of this: `Takes` counts it within the limit. -/
def MarginCoversMoves : Prop := ∀ (m : Rec.Market),
  (MarginRule m → Outlasts m (List.replicate 5 m.maxMoveBps.toNat) ∧
    5 * (10000 + m.maxMoveBps.toNat) ^ 3 ≤ (50000 + 3 * m.mmBps.toNat) * 10000 ^ 2) ∧
  (∀ slots room : Nat, m.maxMoveBps.toNat ≠ 1 →
    (10000 + room) * (10000 + m.liqFeeBps.toNat) ≤ (10000 + m.mmBps.toNat) * 10000 →
    (slots + 1) * m.maxMoveBps.toNat * (10000 + room) ≤ room * 20000 → Covers m slots) ∧
  (m.mmBps = 1000 → m.liqFeeBps = 50 →
    (m.maxMoveBps = 25 → CoversExactly m 71) ∧ (m.maxMoveBps = 20 → CoversExactly m 89) ∧
    (m.maxMoveBps = 12 → CoversExactly m 149) ∧ (m.maxMoveBps = 8 → CoversExactly m 224))

/-- What a market's cross-margin buffer is worth to those who put it in: what lies there, and what it has lent. LENT
    money has already gone to winners. It comes back when their losers pay. -/
def crossMarginTotal (m : Rec.Market) : Nat := m.crossMarginBuffer.toNat + m.crossMarginLent.toNat
/-- Without the cross-margin buffer key, or in a market that has none: until a market is resolved, its cross-margin
    buffer with what it has lent does not fall. Resolving writes off what is still lent, because the losers never paid
    it back. That is the risk whoever funds the cross-margin buffer is paid for. The cross-margin buffer that lies there
    does not fall then either, nor later, if it has a key. Without a key it is nobody's, and goes to the rewards when
    the last gain of the resolved market is claimed. -/
def CrossMarginBufferStays (sg : List Pubkey) (m m' : Rec.Market) : Prop :=
  (m.crossMarginBufferAuth ≠ Pubkey.zero → m.crossMarginBufferAuth ∉ sg) →
  (m'.status ≠ STATUS_RESOLVED → crossMarginTotal m ≤ crossMarginTotal m') ∧
  (m'.status = STATUS_RESOLVED → m.crossMarginBufferAuth ≠ Pubkey.zero →
      m.crossMarginBuffer.toNat ≤ m'.crossMarginBuffer.toNat)

/-- **4e.** That holds in every call. So over every history without the key's signature, as long as the market is not
    resolved, lying and lent cross-margin buffer together do not fall
    (`Proofs.CrossMarginTotal.crossMarginBufferStays_ever`). A history with a resolving in it compares nothing: what was
    still lent is written off there. A market can only be closed with nothing in it. -/
def CrossMarginBufferFallsOnlyByItsKey : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg,
  Call dep dex c metas sg c' → MarketOf c dep.progId dex k → CrossMarginBufferStays sg (marketAt c k) (marketAt c' k)

/-- An update of the price of the market at `k`. -/
def UpdatesPrice (k : Pubkey) : TxEntry → Bool
  | .ours metas _ data _ => byteArrayRead data 0 = IxOp.updateOracle ∧ ∃ m ∈ metas, m.key = k
  | _ => false
/-- Between two settlings: the portfolio `p` of the DEX has a position with the market, side, units and settled index
    of `l`. -/
def Unsettled (c : Chain) (pid dex p : Pubkey) (l : Rec.Leg) : Prop := PortfolioOf c pid dex p ∧ ∃ l' ∈ sided c p,
  l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis ∧ l'.entryK = l.entryK

/-- **4f.** A position that is settled at least once within 1229 price updates never loses more than 2^64 - 1 units
    between two settlings. So the exception in 4b needs a market where nobody refreshed a position for that long. The
    number is for the largest market: 100 billion dollars, moved by 15% in every update, always against the position.
    A price that makes the open contracts worth more is refused, so a rising price does not raise the loss per update.
    With a smaller `maxMoveBps` the number is larger in proportion. -/
def SettledInTimeLosesInFull : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) (es : List TxEntry),
  dep.entrypoint = Percolator.Core.program → Reached Percolator.Core.program dep c → PortfolioOf c dep.progId dex p →
  ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side →
  HistoryPath (fun a e b => EntryStep dep a e b ∧ Unsettled b dep.progId dex p l) c es c' →
  (es.filter (UpdatesPrice l.market)).length ≤ 1229 →
  -(Impl.Settle.most.toNat : Int) ≤ (l.rawBasis.toNat : Int) *
    ((index (marketAt c' l.market) l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat)

/-- The paid money of `p` alone pays all losses of `p` at the current prices: no gain elsewhere is needed. -/
def PaysOwnLosses (c : Chain) (p : Pubkey) : Prop :=
  ((positions c p).map (shortBy c)).sum ≤ (portfolioAt c p).capital.toNat

/-- **1d. Every gain becomes cash.** All positions are in active markets, and every trader's own paid money covers
    that trader's losses. Then at most two refreshes per trader, in one slot, which nobody has to sign, pay every gain
    in full. After them each trader's cash is all that the trader is worth, over all markets together: gains in one
    market have paid losses and margins in the others. The positions stay.
    Asked of every market where one of them has a position: what it owes its winners and all tokens in the vault
    together are at most 2^64 - 1. Close to 2^64-1 a market caps the gains it books; below that no gain is cut. -/
def EveryGainBecomesCash : Prop := ∀ (dep : Deployment) (c : Chain) (dex : Pubkey) (traders : List Pubkey),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex →
  let vault := (dexAt c dex).vaultPda
  OnlyItSigns dep vault → tokens c vault < most →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  traders.Nodup → (∀ p ∈ traders, PortfolioOf c dep.progId dex p) →
  (∀ p, PortfolioOf c dep.progId dex p → positions c p ≠ [] → p ∈ traders) →
  (∀ p ∈ traders, PaysOwnLosses c p ∧ ∀ l ∈ positions c p, (marketAt c l.market).status = STATUS_ACTIVE ∧
    ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market) →
  (∀ p ∈ traders, ∀ l ∈ positions c p, (marketAt c l.market).totalPosPnl.toNat + tokens c vault ≤ most) →
  ∃ calls c', calls ≤ 2 * traders.length ∧ Exit.Unsigned dep.progId c calls c' ∧ ∀ p ∈ traders,
    UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧ (money c' p : Int) = worthNow c p ∧
    ∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis

/-- **4g. Once every portfolio is up to date, no active market owes a gain.** A portfolio is up to date when a refresh
    now would change nothing (`UpToDate`). So when EVERY portfolio of the DEX is, the losers' too, everybody's losses
    are booked, and every gain of an active market has been paid: nobody's profit waits there.
    ASSUMED: a chain that the program can reach (`Reached`), and, as in 4b, no market where one position once lost
    more than 18 trillion dollars (2^64 - 1 units) between two settlings; what is above that is dropped, see
    `resultOf`.
    It says nothing while one portfolio is not up to date, and nothing about markets that wind down or are resolved.
    An example where all premises hold, after a gain was paid with lent cross-margin buffer: `Proofs.Story.shown4g`. -/
def AllUpToDateOwesNoGain : Prop := ∀ (dep : Deployment) (dex : Pubkey) (c : Chain),
  Reached Percolator.Core.program dep c →
  (∀ k, MarketOf c dep.progId dex k → ReachedWithLossesInFull dep dex k c) →
  (∀ p, PortfolioOf c dep.progId dex p → UpToDate c p) →
  ∀ p, PortfolioOf c dep.progId dex p → ∀ l ∈ positions c p,
    (marketAt c l.market).status = STATUS_ACTIVE → l.posPnl = 0

/-- The bankruptcy buffer's key signs nothing in this history. -/
def KeySignsNothing (key : Pubkey) (es : List TxEntry) : Prop :=
  ∀ metas sg data calls, .ours metas sg data calls ∈ es → key ∉ sg

/-- What the larger side of the market is worth at the mark. -/
def sideValue (m : Rec.Market) : Nat :=
  max m.rawBasisLong.toNat m.rawBasisShort.toNat * m.markPrice.toNat / POS_SCALE.toNat + 1

/-- One step; whenever the market `k` gets a price, its larger side is worth at most `value`. -/
def StepWithin (dep : Deployment) (k : Pubkey) (value : Nat) (a : Chain) (e : TxEntry) (b : Chain) : Prop :=
  EntryStep dep a e b ∧ (UpdatesPrice k e → sideValue (marketAt a k) ≤ value)

/-- The most that one price update takes from a side that is worth `value`. -/
def oneStep (value : Nat) (m : Rec.Market) : Nat := value * m.maxMoveBps.toNat / 10000 + 1

/-- **4h. Each price update costs the bankruptcy buffer at most one step.** Start where no position of the market owes
    more than its unpaid gain and locked money: for example right after every position was refreshed, or in a new
    market. From there, whatever anybody does or leaves undone, the bankruptcy buffer pays at most, per price update,
    `maxMoveBps` of what the larger side is worth at the mark, plus one smallest unit per instruction. A market takes
    one update per slot. So with $1M a side at the mark and 5 bps, an update costs the bankruptcy buffer at most $500,
    and $10,000 in it last about 20 updates.
    `value` is a bound on the larger side at every update in the history.
    What a keeper saves the bankruptcy buffer is 4i.
    ASSUMED: the bankruptcy buffer's key signs nothing, and the market is not resolved.
    An example where all premises hold, with a price update: `Proofs.Story.shown4h`. -/
def OneStepPerUpdate : Prop :=
  ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (es : List TxEntry) (value : Nat),
  Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k →
  (∀ p, PortfolioOf c dep.progId dex p → shortIn c k p = 0) →
  let m := marketAt c k
  HistoryPath (StepWithin dep k value) c es c' → KeySignsNothing m.bankruptcyBufferAuth es →
  MarketOf c' dep.progId dex k → (marketAt c' k).marketId = m.marketId → (marketAt c' k).status ≠ STATUS_RESOLVED →
  m.bankruptcyBuffer.toNat ≤ (marketAt c' k).bankruptcyBuffer.toNat + (es.filter (UpdatesPrice k)).length * oneStep
      value m + es.length

/-- A margin pays for `n` updates: `n` full moves of the price, each on top of the one before, take at most the
maintenance margin. With 2.5% margin and moves of at most 0.05%, that is 49 updates. -/
def MarginPays (m : Rec.Market) (n : Nat) : Prop :=
  10000 * (10000 + m.maxMoveBps.toNat) ^ n ≤ (10000 + m.mmBps.toNat) * 10000 ^ n

/-- Every position of the market is settled, and its lock is full. -/
def LocksFull (c : Chain) (pid dex k : Pubkey) : Prop := ∀ p, PortfolioOf c pid dex p →
  ∀ l ∈ sided c p, l.market = k → l.entryK = index (marketAt c k) l.side ∧ mm l (marketAt c k) ≤ l.lockedMm.toNat

/-- No side of the market is cut: every unit stands for a contract. -/
def Uncut (m : Rec.Market) : Prop := m.oiLong = m.rawBasisLong ∧ m.oiShort = m.rawBasisShort

/-- **4i. The first updates after a keeper's visit cost the bankruptcy buffer nothing.** A keeper refreshed everybody
    and took over every position whose lock was not full, so all locks are full. `quick` is what happens next: at most
    `free` price updates, as many as a margin pays for, and no side of the market is cut before any of its steps. `late`
    is all that happens after that, whatever it is. Then only the updates in `late` can cost the bankruptcy buffer
    something, each at most one step as in 4h. Rounding can add eight of the smallest units for each instruction.
    For who creates a market: after a visit, keepers have this many updates to come back before the bankruptcy buffer
    can lose, apart from the rounding. With 2.5% margin and moves of at most 0.05% that is 49, so at least 49 slots.
    Funding is in it: an update takes at most `maxMoveBps`, price move and funding together.
    If a side is cut early, `quick` ends there, and all later updates count as late.
    ASSUMED: as in 4h, the bankruptcy buffer's key signs nothing, and the market is not resolved.
    An example where all premises hold, with a price update: `Proofs.Story.shown4i`. -/
def AQuickKeeperSavesTheBankruptcyBuffer : Prop :=
  ∀ (dep : Deployment) (dex k : Pubkey) (c c₁ c' : Chain) (quick late : List TxEntry) (free value : Nat),
  Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k → LocksFull c dep.progId dex k →
  let m := marketAt c k
  let updates (es : List TxEntry) := (es.filter (UpdatesPrice k)).length
  MarginPays m free →
  HistoryPath (fun a e b => StepWithin dep k value a e b ∧ Uncut (marketAt a k)) c quick c₁ → updates quick ≤ free →
  HistoryPath (StepWithin dep k value) c₁ late c' → KeySignsNothing m.bankruptcyBufferAuth (quick ++ late) →
  MarketOf c' dep.progId dex k → (marketAt c' k).marketId = m.marketId → (marketAt c' k).status ≠ STATUS_RESOLVED →
  m.bankruptcyBuffer.toNat ≤ (marketAt c' k).bankruptcyBuffer.toNat + updates late * oneStep value m + 8 * (quick ++
      late).length

open Classical in
/-- What the positions of `p` add to the money or take from it, with every result booked at the current prices. A gain
counts only in an active market with a young price, a loss always. -/
noncomputable def resultsThatCount (c : Chain) (p : Pubkey) : Int := ((positions c p).map fun l =>
  if booked c l < 0 ∨ ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market))
  then booked c l else 0).sum

/-- What pays for the position `l` of `p`: its lock, its own result, and the free money that the losses of the other
positions leave. Negative if that is not enough for its loss. -/
def ownMoney (c : Chain) (p : Pubkey) (l : Rec.Leg) : Int :=
  (portfolioAt c p).capital.toNat - (((positions c p).map (shortBy c)).sum - shortBy c l : Nat) + l.lockedMm.toNat +
    booked c l

/-- 1 for the long side, -1 for the short side: above 0, what is owed in funding is paid by the longs. -/
def sideSign (side : UInt8) : Int := if side = SIDE_LONG then 1 else -1
/-- What funding has taken from one contract of this side, in index units (10,000 are one unit of price), plus a
    number that stays the same all the market's life: only the change from one time to a later one says something. Below
    0 it has given. While no side is cut, the index of a side moves with the price and with funding only (`Cranks`,
    `Price.gain`), so this is the price minus the index. -/
def fundingTaken (m : Rec.Market) (side : UInt8) : Int :=
  sideSign side * (K_SCALE.toNat * m.markPrice.toNat : Nat) - (index m side).toNat
/-- What this side owes at `slot` and has not been charged yet, in premium-slots (`Funding.owedAt`). It is what the
    price moves of earlier updates left no room for, and the premium of every slot since the last price. -/
def fundingOwedBy (m : Rec.Market) (side : UInt8) (slot : Nat) : Int := max (sideSign side * Funding.owedAt m slot) 0

/-- **4j. Funding has a ceiling.** Over any history, with whatever trades and however many or few price updates: what
    funding takes from a contract is at most the highest price of that time, times what was owed at the start plus the
    largest premium (`Funding.top`: the smaller of the funding cap and `maxMoveBps`) for every slot that passed.
    `Cranks.Price.perUnit` turns premium-slots times a price into index units.
    What is owed at the start is paid on top. It is what to look at before opening: all four numbers for it are in the
    market's account. After a price update whose move left room for all of it, what stays owed is worth less than one
    index unit per contract. A price update needs the market's price key; where that key is an oracle program of this
    repository, anybody can send one. After a long time without a price, what is owed can be up to twenty times what the
    cap charges in 8 hours (`Positions.Limits`).
    This is about what funding takes through the index. What a position is charged when it is settled is rounded to the
    smallest units of money, which this sentence does not count.
    ASSUMED: no side is cut. After a bankruptcy has cut one, a unit on it is charged less at each update (`Cranks`,
    `Price.exact`), and this sentence says nothing about the market any more. -/
def FundingUnderTheCap : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (es : List TxEntry)
  (highest : Nat) (side : UInt8), Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k →
  HistoryPath (fun a e b => EntryStep dep a e b ∧ Uncut (marketAt a k) ∧ (marketAt a k).markPrice.toNat ≤ highest)
    c es c' →
  MarketOf c' dep.progId dex k → (marketAt c' k).marketId = (marketAt c k).marketId →
  (fundingTaken (marketAt c' k) side - fundingTaken (marketAt c k) side) * (Cranks.Price.perUnit : Int) ≤
    highest * (fundingOwedBy (marketAt c k) side c.slot.toNat +
      (Funding.top (marketAt c k) * (c'.slot.toNat - c.slot.toNat) : Nat))

/-- **1b.** A call without me succeeds, and my paid money with the results that count covers all my maintenance
    margins. Then each position of mine that holds contracts in an active market is still there
    afterwards, or what paid for it before the call was less than three fifths of its margin. Proved: `coveredByGains`
    in `Proofs/CoveredByGains.lean`;
    example: `premises` in `Proofs/CoveredByGains.lean`; there paid money alone covers the margins. -/
def CoveredByGains : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg,
  CallWithout dep dex p c metas sg c' → PortfolioOf c dep.progId dex p →
  (marginNow c p : Int) ≤ money c p + resultsThatCount c p →
  ∀ l ∈ sided c p, (marketAt c l.market).status = STATUS_ACTIVE → contracts l (marketAt c l.market) ≠ 0 →
    (∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∨
    ownMoney c p l * 5 < mm l (marketAt c l.market) * 3

end Percolator.Core.Audit.Headline
