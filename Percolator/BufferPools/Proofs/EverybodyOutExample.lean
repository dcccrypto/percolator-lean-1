import Percolator.BufferPools.Proofs.EverybodyOutPool
import Percolator.BufferPools.Proofs.ShareStorySteps

/-!
# `ShareValue` 10 has a case: two depositors leave one pool

The history of `ShareStory` up to `bankruptcyBacked`, where `saver` has a receipt in the cross-margin buffer pool. The
System program gives the BufferPools program one more account, `cleo` pays 500 into the same pool, and then both leave.
-/
set_option autoImplicit false
set_option maxRecDepth 4000

namespace Percolator.BufferPools.Proofs.EverybodyOutExample
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.BufferPools.Audit
open Percolator.BufferPoolsModule (PoolKind)
open Percolator.BufferPoolsModule.Rec (Pool Receipt)
open Percolator.Core.Proofs.Story Percolator.BufferPools.Proofs.ShareStory
open Percolator.BufferPools.Audit.ShareValue

/-- The account for `cleo`'s receipt. -/
def second : Pubkey := ⟨121, 122, 123, 127⟩

/-- `c` with the account `a`. -/
def put (c : Chain) (a : ChainAcct) : Chain :=
  { c with
    accts := fun k => if k = a.key then some a else c.accts k
    keysConsistent := fun k b found => by
      change (if k = a.key then some a else c.accts k) = some b at found
      split at found
      · next same =>
        obtain rfl := Option.some.inj found
        exact same.symm
      · exact c.keysConsistent k b found }

theorem put_other {c : Chain} {a : ChainAcct} {k : Pubkey} (no : k ≠ a.key) : (put c a).accts k = c.accts k :=
  ite_eq_right no

/-- A step of another program `p`, in which the accounts `keys'` change: each was `p`'s or not there, and is now
    `p`'s or all zeros. -/
theorem rewrites (d : Deployment) (p : Pubkey) (a b : Chain) (notOurs : p ≠ d.progId) (notToken : p ≠ splTokenProgId)
    (slot : b.slot = a.slot) (keys' : List Pubkey) (same : ∀ k, k ∉ keys' → b.accts k = a.accts k)
    (mine : ∀ k ∈ keys', (∀ x, a.accts k = some x → x.owner = p) ∧
      ∀ y, b.accts k = some y → y.owner = p ∨ ∀ i, i < y.data.size → byteArrayRead y.data i = 0)
    (clock : b = { a with accts := b.accts, keysConsistent := b.keysConsistent }) : EntryStep d a (.other p) b := by
  refine .other notOurs ⟨Nat.le_of_eq (congrArg UInt64.toNat slot.symm), ?_, ?_, fun no => absurd no notToken⟩ clock
  · intro k x found other
    have out : k ∉ keys' := fun member => other ((mine k member).1 x found)
    exact ⟨x.lamports, Nat.le_refl _, (same k out).trans found⟩
  · intro target k y foreign changed found owned i inside
    by_cases member : k ∈ keys'
    · exact ((mine k member).2 y found |>.resolve_left fun is => foreign (owned.symm.trans is)) i inside
    · rw [same k member] at found
      rcases changed with none_ | ⟨x, was, moved⟩
      · rw [found] at none_
        cases none_
      · obtain rfl := Option.some.inj (was.symm.trans found)
        exact absurd owned moved

theorem chain_ext {a b : Chain} (accts : a.accts = b.accts) (slot : a.slot = b.slot)
    (e₁ : a.epochStartTimestamp = b.epochStartTimestamp) (e₂ : a.epoch = b.epoch)
    (e₃ : a.leaderScheduleEpoch = b.leaderScheduleEpoch) (e₄ : a.unixTimestamp = b.unixTimestamp)
    (rent : a.rent = b.rent) : a = b := by
  cases a
  cases b
  simp only at accts slot e₁ e₂ e₃ e₄ rent
  subst accts slot e₁ e₂ e₃ e₄ rent
  rfl

def blankAcct : ChainAcct := ⟨second, crossMarginFunder, 10000000, words 128 [], false⟩
def before : Chain := put (chain bankruptcyBacked) blankAcct

/-! ### Core's part: `cleo` pays 500 into the cross-margin buffer of the market -/

def paidW : World := { bankruptcyBacked with
    market := Percolator.Core.Proofs.Story.marketOf 1 [
      (288, 1000), (296, 4611686018427387904), (304, 4611686018427387904), (312, 4611686018427387904),
      (368, 2100000000), (392, 100000000)]
    vault := tokensOf vault 5810000000
    cleoHas := 2500000000 }

theorem small_bankruptcyBacked' : Small bankruptcyBacked := small_of (by decide +kernel)
theorem small_paid : Small paidW := small_of (by decide +kernel)

theorem paid_record : moreCrossMarginBuffer 500000000 (Percolator.Rec.Market.readBytes bankruptcyBacked.market.data) =
    Percolator.Rec.Market.readBytes paidW.market.data := by
  simp only [paidW, bankruptcyBacked, bankruptcyBufferShared, crossMarginBacked, Percolator.Core.Proofs.Story.marketOf,
      marketWith]
  rw [market_read, market_read]
  exact of_numbers (by decide +kernel)

theorem paid_allowed : (payCall small_bankruptcyBacked' .crossMarginBuffer market cleoKey cleoTokens 500000000
    (by decide +kernel)).Allowed := by may_pay

def changed : List ChainAcct :=
  [paidW.market.at_ market, (tokensOf cleoKey 2500000000).at_ cleoTokens, (tokensOf vault 5810000000).at_ vault]

theorem kept : ∀ a ∈ allAccounts paidW, a ∈ allAccounts bankruptcyBacked ∨ a ∈ changed := by
  have all (w : World) (m v : Body) (n : UInt64) :
      ∀ a ∈ allAccounts { w with market := m, vault := v, cleoHas := n },
        a ∈ allAccounts w ∨ a ∈ [m.at_ market, (tokensOf cleoKey n).at_ cleoTokens, v.at_ vault] := by others
  exact all bankruptcyBacked _ _ _

theorem to_paid : Leads bankruptcyBacked (payMetas market cleoKey cleoTokens) [cleoKey]
    (amountData Percolator.Core.Audit.PayIn.Goal.crossMarginBuffer.op 500000000) paidW := by
  refine pay_step small_bankruptcyBacked' .crossMarginBuffer market cleoKey cleoTokens 500000000 (by decide +kernel)
    bankruptcyBacked.market paidW.market 3000000000 2500000000 5310000000 5810000000 market_in cleoTokens_in vault_in
    paid_allowed (by has_tokens) ⟨rfl, rfl, by decide⟩
    (paid_crossMarginBuffer ⟨by decide +kernel, by decide +kernel⟩ paid_record)
    (by decide) rfl (by decide +kernel) (by decide +kernel) kept ?_
  simp only [List.forall_mem_cons]
  exact ⟨market_in, cleoTokens_in, vault_in, fun _ no => absurd no List.not_mem_nil⟩

def asked' : List (Pubkey × Bool × Bool) :=
  [(dex, true, false), (market, true, false), (cleoKey, false, true), (cleoTokens, true, false), (mint, false, false),
    (vault, true, false), (splTokenProgId, false, false)]
def request' : List UInt8 := (DepositArrives.goalOf .crossMarginBuffer).op :: u64ToLeBytes 500000000

theorem paid_ran : CalleeRan program Percolator.Core.program request' asked' (chain bankruptcyBacked) (chain paidW) :=
    by
  obtain ⟨calls, step⟩ := to_paid
  generalize same : chain paidW = c' at step
  cases step with
  | ours policy signed bounds unlinked ok recorded accepted =>
    refine ⟨_, _, _, _, _, _, policy, unlinked, ?_, fun k => ?_, bounds, ok, accepted, rfl⟩
    · decide +kernel
    · simp [asked']

noncomputable def real' : Percolator.Core.Proofs.RealCall where
  program := program
  entry := Percolator.Core.program
  data := request'
  accounts := asked'
  start := chain bankruptcyBacked
  left := chain paidW
  ran := paid_ran
  kept := by decide +kernel
  small := by decide +kernel

/-! ### The second deposit -/

def metas' : List TxAccMeta :=
  [⟨crossMarginBufferKey, true⟩, ⟨second, true⟩, ⟨cleoKey, false⟩, ⟨dex, true⟩, ⟨market, true⟩, ⟨cleoTokens, true⟩,
    ⟨mint, false⟩, ⟨vault, true⟩, ⟨splTokenProgId, false⟩, ⟨program, false⟩]

theorem sizes_before : ∀ m ∈ metas', (before.acctOrEmpty m.key).data.size ≤ 1024 := by decide +kernel

noncomputable def pays' : Audit.Deposit where
  c := before
  pid := crossMarginFunder
  sg := [cleoKey, second]
  ix := ⟨⟨1 :: (u64ToLeBytes 500000000 ++ u64ToLeBytes 1)⟩⟩
  metas := metas'
  cpi := real'.cpi
  linked := [pubkeyToBytes program]
  returns := fun _ _ => none
  enough := Nat.le_refl 10
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 10 ≤ _ by decide) (by decide +kernel)
    fun m member => Nat.le_trans (sizes_before m member) (by decide)
  opcode := by decide +kernel
  policy := by
    refine real'.policy (show program ≠ splTokenProgId by decide) (show program ≠ systemProgId by decide) ?_
    change ∀ a ∈ asked', a.2.1 = true → ((chain bankruptcyBacked).acctOrEmpty a.1).owner ≠ crossMarginFunder
    decide +kernel
  unlinked := by
    unfold PinnedUnlinked
    decide +kernel

theorem allowed' : pays'.Allowed := by
  have fresh : pays'.FirstUse := by
    unfold Deposit.FirstUse
    exact ⟨by decide +kernel, .tail _ (.head _), by decide +kernel⟩
  have once : pays'.Distinct := show (metas'.map TxAccMeta.key).Nodup by decide +kernel
  unfold Deposit.Allowed Deposit.WellFormed Deposit.MarketTakesMoney IsMarketOf IsRecord
  exact ⟨⟨rfl, by decide +kernel, once, .head _, by decide +kernel, .inl fresh, by decide +kernel,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- But for `cleo`'s receipt, the accounts are those of `bankruptcyBacked`. -/
theorem old_at (k : Pubkey) (no : k ≠ second) : before.acctOrEmpty k = (chain bankruptcyBacked).acctOrEmpty k := by
  unfold Chain.acctOrEmpty before
  rw [put_other (show k ≠ blankAcct.key from no)]

theorem accepted' : pays'.CoreAccepts := by
  have request_ : pays'.request = request' := by
    have kind_ : pays'.pool.before.poolKind = 0 := by decide +kernel
    have amount_ : byteArrayReadU64 pays'.ix 1 = 500000000 := by decide +kernel
    unfold Deposit.request
    rw [kind_, amount_]
    rfl
  refine ⟨?_, fun c₁ ⟨clock, others, _⟩ => ?_⟩
  · change ∀ a ∈ [before.acctOrEmpty dex, before.acctOrEmpty market, before.acctOrEmpty cleoTokens,
      before.acctOrEmpty vault], a.executable = false
    decide +kernel
  · rw [request_]
    refine real'.accepts (fun a member => ?_) clock
    have away : ∀ a ∈ asked', a.1 ≠ crossMarginBufferKey ∧ a.1 ≠ second := by decide +kernel
    obtain ⟨notPool, notReceipt⟩ := away a member
    exact (others a.1 notPool notReceipt).trans (old_at a.1 notReceipt)

theorem ok' : pays'.ok := DepositPromises.works_if _ allowed' accepted'

/-! ### What is there then -/

/- The new numbers are written out, so that the kernel works them out once and not for every byte that it reads. -/
theorem plan_is : DepositPromises.plan pays' = ⟨500000000, 2100000000, 500000000⟩ := by
  have minted : (DepositPromises.plan pays').minted = 500000000 := by decide +kernel
  have total : (DepositPromises.plan pays').newTotal = 2100000000 := by decide +kernel
  have shares : (DepositPromises.plan pays').newShares = 500000000 := by decide +kernel
  refine Eq.trans (b := ⟨(DepositPromises.plan pays').minted, (DepositPromises.plan pays').newTotal,
    (DepositPromises.plan pays').newShares⟩) rfl ?_
  rw [minted, total, shares]

def receiptPuts : List Receipt.Put :=
  [.header, .shares 500000000, .pool crossMarginBufferKey, .owner cleoKey, .lastDepositSlot bankruptcyBacked.slot,
    .startSlot bankruptcyBacked.slot, .minShares 500000000]

theorem puts_are : DepositPromises.receiptFields pays' = receiptPuts := by
  have pool : pays'.pool.key = crossMarginBufferKey := rfl
  have owner : pays'.owner.key = cleoKey := rfl
  have slot : pays'.c.slot = bankruptcyBacked.slot := rfl
  have first : pays'.receipt.before.shares = 0 := by decide +kernel
  unfold DepositPromises.receiptFields receiptPuts
  rw [plan_is, pool, owner, slot, first]
  rfl

/- The two accounts are written out as words, so that the kernel works their bytes out once, here, and not again
in every premise that reads them. -/
def poolNow : ChainAcct := (crossMarginBufferPoolOf 2100000000).at_ crossMarginBufferKey
def receiptNow : ChainAcct := (⟨crossMarginFunder, 10000000, words 128 [(0, 1381191241), (8, 500000000),
  (16, 2519544817045158905), (24, 7500280602427027394), (32, 15521518179844873505), (40, 15478295245594853938),
  (48, 23), (80, 1000), (104, 1000), (120, 500000000)]⟩ : Body).at_ second

theorem pool_is : DepositPromises.withWords (before.acctOrEmpty crossMarginBufferKey)
    (Pool.set [.totalShares 2100000000]).words = poolNow :=
  accounts_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem receipt_is : DepositPromises.withWords blankAcct (Receipt.set receiptPuts).words = receiptNow :=
  accounts_eq rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The chain of Core after the payment, with the two accounts of the BufferPools program. -/
def after : Chain := put (put (chain paidW) poolNow) receiptNow

theorem written : pays'.committed.acctOrEmpty crossMarginBufferKey = poolNow ∧
    pays'.committed.acctOrEmpty second = receiptNow := by
  obtain ⟨pool, receipt⟩ := DepositPromises.records pays' ok'
  obtain ⟨-, -, -, isPool⟩ := DepositPromises.pool_has_more pays' ok'
  obtain ⟨-, -, -, isReceipt⟩ := DepositPromises.receipt_has_more pays' ok'
  have first : pays'.pool.new = pays'.pool.committed := pays'.after_survivor ok' isPool.1
  have other : pays'.receipt.new = pays'.receipt.committed := pays'.after_survivor ok' isReceipt.1
  rw [plan_is] at pool
  rw [puts_are] at receipt
  exact ⟨first.symm.trans (pool.trans pool_is), other.symm.trans (receipt.trans receipt_is)⟩

theorem keys_apart : poolNow.key = crossMarginBufferKey ∧ receiptNow.key = second := ⟨by decide +kernel, rfl⟩

theorem after_at (k : Pubkey) : after.accts k =
    if k = second then some receiptNow else if k =
        crossMarginBufferKey then some poolNow else (chain paidW).accts k := by
  change (if k = receiptNow.key then _ else if k = poolNow.key then _ else _) = _
  rw [keys_apart.1, keys_apart.2]

/-- What Core changed, the deposit leaves as Core left it. -/
theorem same_core : ∀ k ∈ [dex, market, cleoTokens, vault],
    pays'.committed.acctOrEmpty k = (chain paidW).acctOrEmpty k := by
  obtain ⟨-, moved, cash, rest⟩ := DepositArrives.moneyArrives pays' ok' real'.deployed
  change Transferred _ _ _ cleoTokens vault cleoKey _ at moved
  have source : pays'.c.acctOrEmpty cleoTokens = (tokensOf cleoKey 3000000000).at_ cleoTokens :=
    (old_at cleoTokens (by decide)).trans (holds (w := bankruptcyBacked) cleoTokens_in)
  have pot : pays'.c.acctOrEmpty vault = (tokensOf vault 5310000000).at_ vault :=
    (old_at vault (by decide)).trans (holds (w := bankruptcyBacked) vault_in)
  have plain := token_plain cleoKey 3000000000 cleoTokens
  rw [← source] at plain
  have left_ := moved.left
  have arrived := moved.arrived
  rw [source, show ((tokensOf cleoKey 3000000000).at_ cleoTokens).splAmount = _ from token_amount _ _] at left_
  rw [pot, show ((tokensOf vault 5310000000).at_ vault).splAmount = _ from token_amount _ _] at arrived
  have amount_ : pays'.amount = 500000000 := by decide +kernel
  have kind_ : pays'.kind = .crossMarginBuffer := by
    unfold Deposit.kind
    exact ite_eq_left (by decide +kernel)
  have sums : (UInt64.ofNat pays'.amount).toNat = 500000000 := by rw [amount_]; decide
  have three : (3000000000 : UInt64).toNat = 3000000000 ∧ (5310000000 : UInt64).toNat = 5310000000 ∧
      (2500000000 : UInt64).toNat = 2500000000 ∧ (5810000000 : UInt64).toNat = 5810000000 := by decide
  have first := token_now source (moved.sourceByOwner plain.2) (show _ = (2500000000 : UInt64) from
    UInt64.toNat_inj.mp (by omega))
  have last := token_now pot moved.destinationBytes (show _ = (5810000000 : UInt64) from UInt64.toNat_inj.mp (by omega))
  obtain ⟨dexStays, owner, lamports⟩ := core_accounts pays' ok' real'.deployed
    (sizes_before ⟨dex, true⟩ (.tail _ (.tail _ (.tail _ (.head _)))))
  have was : pays'.c.acctOrEmpty market = bankruptcyBacked.market.at_ market :=
    (old_at market (by decide)).trans (holds (w := bankruptcyBacked) market_in)
  have is := DepositArrives.marketStays pays' ok' real'.deployed
  change Percolator.Core.Audit.MarketOf pays'.committed program dex market at is
  change (pays'.committed.acctOrEmpty market).owner = (pays'.c.acctOrEmpty market).owner at owner
  change (pays'.committed.acctOrEmpty market).lamports = (pays'.c.acctOrEmpty market).lamports at lamports
  rw [was] at owner lamports
  have data : (pays'.committed.acctOrEmpty market).data = paidW.market.data := by
    refine market_is ⟨?_, is.1, is.2.1, is.2.2.1⟩ ⟨by decide +kernel, by decide +kernel⟩ ?_
    · rw [lamports]
      decide
    have before_ : pays'.mkt.before = Percolator.Rec.Market.readBytes bankruptcyBacked.market.data :=
      congrArg (fun a : ChainAcct => Percolator.Rec.Market.readBytes a.data) was
    unfold Deposit.cash at cash
    rw [kind_] at rest cash
    rw [before_] at rest cash
    rw [amount_] at cash
    change _ = { Percolator.Rec.Market.readBytes bankruptcyBacked.market.data with
      crossMarginBuffer := (Percolator.Core.Audit.marketAt pays'.committed market).crossMarginBuffer } at rest
    have more : (Percolator.Core.Audit.marketAt pays'.committed market).crossMarginBuffer =
        (Percolator.Rec.Market.readBytes bankruptcyBacked.market.data).crossMarginBuffer + 500000000 := by
      refine UInt64.toNat_inj.mp (Eq.trans cash ?_)
      decide +kernel
    exact (rest.trans (congrArg (fun n => { Percolator.Rec.Market.readBytes bankruptcyBacked.market.data with
        crossMarginBuffer := n })
      more)).trans paid_record
  intro k member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact dexStays.trans (old_at dex (by decide))
  · refine Eq.trans ?_ (holds (w := paidW) market_in).symm
    have shell := Core.Proofs.Committed.shell pays' market
    rw [was] at shell
    exact accounts_eq shell.1 (owner.trans (by decide +kernel)) (lamports.trans (by decide +kernel)) data shell.2
  · exact first.trans (holds (w := paidW) cleoTokens_in).symm
  · exact last.trans (holds (w := paidW) vault_in).symm

theorem committed_after_of (d : Audit.Deposit) (ok : d.ok) (on : d.c = before) (listed : d.metas = metas')
    (mine : d.committed.acctOrEmpty crossMarginBufferKey = poolNow ∧ d.committed.acctOrEmpty second = receiptNow)
    (core_ : ∀ k ∈ [dex, market, cleoTokens, vault], d.committed.acctOrEmpty k = (chain paidW).acctOrEmpty k) :
    d.committed = after := by
  obtain ⟨post, run, accepted⟩ := ok
  have is : d.committed = commitIx before metas' d.sg post := by
    unfold Attempt.committed
    rw [d.result_of_run run accepted, on, listed]
  have writable : ∀ m ∈ metas', m.isWritable = true →
      m.key ∈ [crossMarginBufferKey, second, dex, market, cleoTokens, vault] := by
    decide +kernel
  have there (k : Pubkey) (some_ : ∃ x, before.accts k = some x) : ∃ x, d.committed.accts k = some x := by
    rw [is]
    rcases commitIx_accts_cases before metas' d.sg post k with kept | ⟨_, _, _, _, _, new⟩
    · obtain ⟨x, found⟩ := some_
      exact ⟨x, kept.trans found⟩
    · exact ⟨_, new⟩
  have full {k : Pubkey} {a : ChainAcct} (found : ∃ x, d.committed.accts k = some x)
      (holds_ : d.committed.acctOrEmpty k = a) : d.committed.accts k = some a := by
    obtain ⟨x, found⟩ := found
    unfold Chain.acctOrEmpty at holds_
    rw [found] at holds_
    exact found.trans (congrArg some holds_)
  have accts : d.committed.accts = after.accts := by
    funext k
    rw [after_at]
    by_cases isSecond : k = second
    · rw [ite_eq_left isSecond, isSecond]
      exact full (there _ ⟨blankAcct, rfl⟩) mine.2
    rw [ite_eq_right isSecond]
    by_cases isPool : k = crossMarginBufferKey
    · rw [ite_eq_left isPool, isPool]
      exact full (there _ ⟨_, (put_other (show crossMarginBufferKey ≠ second by decide)).trans (accts_of
        (pool_in bankruptcyBacked .crossMarginBuffer))⟩) mine.1
    rw [ite_eq_right isPool]
    have old : before.accts k = (chain bankruptcyBacked).accts k := put_other isSecond
    by_cases core : k ∈ [dex, market, cleoTokens, vault]
    · have inside : k ∈ keys :=
        (show ∀ a ∈ [dex, market, cleoTokens, vault], a ∈ keys by decide +kernel) k core
      obtain ⟨x, member, rfl⟩ := exists_of (w := paidW) inside
      obtain ⟨y, member', key⟩ := exists_of (w := bankruptcyBacked) inside
      rw [accts_of member]
      exact full (there _ ⟨y, old.trans (key ▸ accts_of member')⟩) ((core_ _ core).trans (holds member))
    have untouched : d.committed.accts k = before.accts k := by
      rw [is]
      rcases commitIx_accts_cases before metas' d.sg post k with kept | ⟨_, _, _, may, _⟩
      · exact kept
      · obtain ⟨m, member, both⟩ := List.any_eq_true.mp may
        rw [Bool.and_eq_true] at both
        have inside := writable m member both.2
        rw [eq_of_beq both.1] at inside
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inside core
        rcases inside with h | h | h
        · exact absurd h isPool
        · exact absurd h isSecond
        · exact absurd h core
    rw [untouched, old]
    by_cases in_ : k ∈ keys
    · obtain ⟨a, member, rfl⟩ := exists_of (w := paidW) in_
      have was : a ∈ allAccounts bankruptcyBacked := (kept a member).resolve_right fun is => core (.tail _ (by
        simp only [changed, List.mem_cons, List.not_mem_nil, or_false] at is
        rcases is with rfl | rfl | rfl
        all_goals first
          | exact .head _
          | exact .tail _ (.head _)
          | exact .tail _ (.tail _ (.head _))))
      rw [accts_of member, accts_of was]
    · rw [nothing in_, nothing in_]
  exact chain_ext accts (by rw [is]; rfl) (by rw [is]; rfl) (by rw [is]; rfl) (by rw [is]; rfl) (by rw [is]; rfl)
    (by rw [is]; rfl)

theorem committed_after : pays'.committed = after :=
  committed_after_of pays' ok' rfl rfl written same_core

/-! ### The two histories -/

/-- A successful deposit, signed by keys, as a step. -/
theorem step_of_deposit (d : Audit.Deposit) (mine : d.pid = crossMarginFunder) (ok : d.ok)
    (signers : ∀ k ∈ d.sg, ed25519IsOffCurve k = false) :
    EntryStep poolsDep d.c (.ours d.metas d.sg d.ix d.calls) d.committed := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  have calls : post.cpiCalls = d.calls := by
    unfold Attempt.calls
    rw [Attempt.result_of_run _ run accepted]
  rw [committed]
  refine .ours (cpi := d.cpi) (linked := d.linked) (returns := d.returns) ?_
    (fun k signs => .inl ⟨trivial, fun off => ?_⟩) d.fits d.unlinked ?_ calls
    (by rw [show poolsDep.progId = d.pid from mine.symm]; exact accepted)
  · change CpiPolicyNested crossMarginFunder d.cpi
    rw [← mine]
    exact d.policy
  · change ed25519IsOffCurve k = true at off
    rw [signers k signs] at off
    cases off
  · change BufferPoolsModule.dispatch ACC_MEM_LO { serializeTxWithCpi d.c d.metas d.sg d.ix crossMarginFunder d.cpi with
      linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns } = _
    rw [← mine]
    exact run

theorem bufferPools_history : Reached BufferPoolsModule.dispatch poolsDep after := by
  obtain ⟨es, path⟩ := pools_bankruptcyBacked
  have first : EntryStep poolsDep (chain bankruptcyBacked) (.other systemProgId) before := by
    refine rewrites poolsDep systemProgId _ _ (show systemProgId ≠ crossMarginFunder by decide) (by decide) rfl [second]
      (fun k no => put_other fun is => no (List.mem_singleton.mpr is)) (fun k member => ?_) rfl
    obtain rfl := List.mem_singleton.mp member
    refine ⟨fun x found => ?_, fun y found => .inr ?_⟩
    · rw [nothing (show second ∉ keys by decide +kernel)] at found
      cases found
    · obtain rfl : blankAcct = y := Option.some.inj found
      have zeros : ∀ i < 128, byteArrayRead (words 128 []) i = 0 := by decide +kernel
      have size : blankAcct.data.size = 128 := by decide +kernel
      exact fun i inside => zeros i (size ▸ inside)
  have deposit : EntryStep poolsDep before (.ours pays'.metas pays'.sg pays'.ix pays'.calls) after :=
    committed_after ▸ step_of_deposit pays' rfl ok' (by decide +kernel)
  exact ⟨rfl, show crossMarginFunder ≠ systemProgId by decide, _, _, ShareStory.pools_starts,
    path_append path (.entry first (.entry deposit (.nil _)))⟩

theorem core_history : Reached Percolator.Core.program dep after := by
  obtain ⟨same, notSystem, c₀, es, fresh, path⟩ := reached (way_withMarket.trans way_bankruptcyBacked)
  obtain ⟨calls, pay⟩ := to_paid
  have second_ : EntryStep dep (chain paidW) (.other crossMarginFunder) after := by
    refine rewrites dep crossMarginFunder _ _ (show crossMarginFunder ≠ program by decide) (by decide) rfl
        [crossMarginBufferKey, second]
      (fun k no => ?_) (fun k member => ?_) rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
      rw [after_at, ite_eq_right no.2, ite_eq_right no.1]
    have owners : poolNow.owner = crossMarginFunder ∧ receiptNow.owner = crossMarginFunder := ⟨by decide +kernel, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · refine ⟨fun x found => ?_, fun y found => .inl ?_⟩
      · have was : (chain paidW).accts crossMarginBufferKey =
          some (paidW.crossMarginBufferPool.at_ crossMarginBufferKey) :=
          accts_of (pool_in paidW .crossMarginBuffer)
        obtain rfl := Option.some.inj (was.symm.trans found)
        decide +kernel
      · rw [after_at, ite_eq_right (show crossMarginBufferKey ≠ second by decide), ite_eq_left rfl] at found
        exact Option.some.inj found ▸ owners.1
    · refine ⟨fun x found => ?_, fun y found => .inl ?_⟩
      · rw [nothing (show second ∉ keys by decide +kernel)] at found
        cases found
      · rw [after_at, ite_eq_left rfl] at found
        exact Option.some.inj found ▸ owners.2
  exact ⟨same, notSystem, c₀, _, fresh, path_append path (.entry pay (.entry second_ (.nil _)))⟩

/-! ### Both leave -/

def both : Leavers := [(crossMarginBufferShares, poolTokens), (second, cleoTokens)]

/-- **The premises of `ShareValue` 10 hold together for two depositors with the real Core, and both get out.** -/
theorem two_leave : ∃ c', Leave .crossMarginBuffer crossMarginFunder program crossMarginBufferKey after both c' ∧
    c'.slot = after.slot ∧
    (∀ b ∈ both, held c' b.1 = 0) ∧ (receiptAt after crossMarginBufferShares).owner ≠ (receiptAt after second).owner :=
        by
  have at_ (k : Pubkey) : after.acctOrEmpty k =
      if k = second then receiptNow else if k = crossMarginBufferKey then poolNow else (chain paidW).acctOrEmpty k := by
    unfold Chain.acctOrEmpty
    rw [after_at]
    by_cases a : k = second
    · simp only [ite_eq_left a]
    by_cases b : k = crossMarginBufferKey
    · simp only [ite_eq_right a, ite_eq_left b]
    simp only [ite_eq_right a, ite_eq_right b]
  have sizes (k : Pubkey) : (after.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
    rw [at_]
    split
    · exact (show receiptNow.data.size ≤ MAX_PERMITTED_DATA_LENGTH by decide +kernel)
    split
    · exact (show poolNow.data.size ≤ MAX_PERMITTED_DATA_LENGTH by decide +kernel)
    exact Nat.le_trans (size_le small_paid k) (by decide)
  have pooled : Pooled poolsDep dep after crossMarginBufferKey := by
    refine ⟨bufferPools_history, core_history, show crossMarginFunder ≠ program by decide, ?_, ?_,
      ShareStory.onlyItSigns .crossMarginBuffer, ?_⟩
    · unfold IsRecord
      decide +kernel
    · decide +kernel
    · decide +kernel
  have paired : Paired dep after crossMarginBufferKey := by
    unfold Paired PairedWith Percolator.Core.Audit.MarketOf
    decide +kernel
  have order : Percolator.Core.Audit.Exit.TokenInOrder after (poolAt after crossMarginBufferKey).dex :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, sizes⟩
  have inOrder : InOrder after program crossMarginBufferKey both := by
    refine ⟨by decide +kernel, fun b member => ?_, fun b member => ?_⟩
    all_goals
      simp only [both, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
    · change List.Nodup _
      decide +kernel
    · change List.Nodup _
      decide +kernel
    all_goals
      refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      unfold ChainAcct.isInitSplTokenV1
      decide +kernel
  have one : ∀ r, IsReceipt after crossMarginFunder r → (receiptAt after r).pool = crossMarginBufferKey →
      0 < due .crossMarginBuffer after crossMarginBufferKey r →
          MayLeave .crossMarginBuffer after crossMarginFunder crossMarginBufferKey r := by
    intro r record here worth
    have cooldown : (poolAt after crossMarginBufferKey).cooldownSlots = 0 := by decide +kernel
    have delay : (poolAt after crossMarginBufferKey).withdrawDelaySlots = 0 := by decide +kernel
    exact ⟨⟨record, here⟩, worth, fun waits => absurd cooldown waits, fun waits => absurd delay waits⟩
  have first : MayLeave .crossMarginBuffer after crossMarginFunder crossMarginBufferKey crossMarginBufferShares := by
    refine one _ ?_ ?_ ?_
    · unfold IsReceipt IsRecord
      decide +kernel
    · decide +kernel
    · decide +kernel
  have other : MayLeave .crossMarginBuffer after crossMarginFunder crossMarginBufferKey second := by
    refine one _ ?_ ?_ ?_
    · unfold IsReceipt IsRecord
      decide +kernel
    · decide +kernel
    · decide +kernel
  have may : ∀ b ∈ both, MayLeave .crossMarginBuffer after crossMarginFunder crossMarginBufferKey b.1 :=
    List.forall_mem_cons.mpr ⟨first, List.forall_mem_cons.mpr ⟨other, fun _ no => absurd no List.not_mem_nil⟩⟩
  have only : OnlyItSigns dep (Percolator.Core.Audit.Never.vaultOf after (poolAt after crossMarginBufferKey).dex) := by
    have is : Percolator.Core.Audit.Never.vaultOf after (poolAt after crossMarginBufferKey).dex = vault :=
        by decide +kernel
    rw [is]
    exact Percolator.Core.Proofs.Story.onlyItSigns.1
  obtain ⟨c', leave, slot, out, -⟩ := EverybodyOutPool.everybodyLeavesThePool .crossMarginBuffer poolsDep dep after
      crossMarginBufferKey
    both pooled paired (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) only order inOrder may (fun _ => .inr (by decide +kernel)) (fun no => nomatch no)
  exact ⟨c', leave, slot, fun b member => (out b member).1, by decide +kernel⟩

end Percolator.BufferPools.Proofs.EverybodyOutExample

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.EverybodyOutExample."
