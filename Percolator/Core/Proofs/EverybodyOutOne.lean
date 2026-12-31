import Percolator.Core.Audit.Exit
import Percolator.Core.Proofs.Committed
import Percolator.Core.Proofs.HistoryOps

/-!
# Everybody can take their money out (1): one withdrawal

The sentence is `EverybodyCanLeave` (`Audit/Exit.lean`). `Payable` is what a withdrawal needs of the chain. A reached
chain has it (`payable`), and after one owner's withdrawal of all free money the next one finds it again
(`one_leaves`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.EverybodyOut

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Never (vaultOf)
open Percolator.Core.Audit.Exit (free NoOpenPosition TokenInOrder CanReceive)

/-! ### The chain -/

/-- What a withdrawal needs of the chain, and keeps. It does not ask for `Reached`: a withdrawal is signed, and the
signer of an `Attempt` need not be one that `dep` allows. -/
structure Payable (c : Chain) (pid dex vault : Pubkey) : Prop where
  dexIs : DexOf c pid dex
  named : vaultOf c dex = vault
  sane : Sane c pid dex
  backed : VaultCovers c pid dex vault
  usable : Headline.VaultIsThere c dex
  lives : (c.acctOrEmpty vault).lamports ≠ 0
  address : CanonicalBump (InitDex.vaultSeeds dex) pid vault (dexAt c dex).vaultBump
  order : TokenInOrder c dex

theorem payable {dep : Deployment} {c : Chain} {dex : Pubkey} (reached : Reached Percolator.Core.program dep c)
    (is : DexOf c dep.progId dex) (only : OnlyItSigns dep (vaultOf c dex)) (order : TokenInOrder c dex) :
    Payable c dep.progId dex (vaultOf c dex) := by
  have money := HistoryMoneyAll.vaults_cover Never.opsStep reached
  obtain ⟨usable, lives, backed⟩ := money.safe dex is only
  exact ⟨is, rfl, (Never.staysSane dep c dex reached is).1, backed, usable, lives, money.address dex is, order⟩

/-- What `Payment.VaultReady` asks of the address. -/
theorem address_ready {pid dex vault : Pubkey} {bump : UInt8}
    (at_ : CanonicalBump (InitDex.vaultSeeds dex) pid vault bump) :
    ConcreteIsOffCurvePda vault ∧
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dex bump) (pubkeyToBytes pid) = pubkeyToBytes vault := by
  have spec := tryFindPda_some_spec _ _ (show tryFindPda (InitDex.vaultSeeds dex) (pubkeyToBytes pid) = _ from at_)
  refine ⟨?_, spec.2.2.1.symm⟩
  have off := spec.2.2.2.2.1
  change (!ed25519IsOnCurve vault) = true
  rw [ed25519IsOnCurve_eq_isOnCurveBytes]
  exact off

/-- Without an open position nothing is locked and no margin is needed. -/
theorem nothing_locked {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (closed : NoOpenPosition c p) : (portfolioAt c p).totalLockedMm = 0 ∧ (portfolioAt c p).totalIm = 0 := by
  obtain ⟨locked, -, margin, flat⟩ := (sane.2.1 p is).1
  have none_ : ∀ j < 8, let l := positionIn (c.acctOrEmpty p).data j
      l.lockedMm = 0 ∧ l.cachedMm = 0 ∧ l.cachedIm = 0 := fun j small => by
    refine flat j small (Decidable.or_iff_not_imp_left.mpr fun active => closed _ ?_)
    exact List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_range.mpr small), decide_eq_true active⟩
  have zero (f : Rec.Leg → UInt64) (each : ∀ j < 8, f (positionIn (c.acctOrEmpty p).data j) = 0) :
      sumOf f (c.acctOrEmpty p).data = 0 := by
    unfold sumOf
    rw [List.map_congr_left (g := fun _ => 0) fun j small => by
      dsimp only
      rw [each j (List.mem_range.mp small)]
      exact ite_self _]
    decide
  exact ⟨UInt64.toNat_inj.mp (locked.trans (zero _ fun j small => (none_ j small).1)),
    UInt64.toNat_inj.mp (margin.trans (zero _ fun j small => (none_ j small).2.2))⟩

/-! ### The call -/

/-- The owner of `p` asks for all of its free money, to `to`. -/
private def withdrawal {c : Chain} {dex p to : Pubkey} (pid : Pubkey) (order : TokenInOrder c dex)
    (can : CanReceive c dex p to) : Withdraw.Call where
  c := c
  pid := pid
  sg := [(portfolioAt c p).owner]
  ix := ⟨⟨IxOp.withdrawCollateral :: u64ToLeBytes (portfolioAt c p).capital⟩⟩
  metas := [⟨dex, false⟩, ⟨p, true⟩, ⟨(portfolioAt c p).owner, false⟩, ⟨to, true⟩, ⟨(dexAt c dex).quoteMint, false⟩,
    ⟨vaultOf c dex, true⟩, ⟨splTokenProgId, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl _
  fits := ConstructiveChainAuto.LocalTxSetup.bounds (progId := pid) ⟨fun _ _ => order.sizes _, by
    change 7 ≤ MAX_TX_ACCOUNTS
    decide, by
    change 9 ≤ PACKET_DATA_SIZE
    decide, can.differ⟩
  opcode := ⟨by
    change 0 < 9
    decide, rfl⟩
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

private theorem amount_is {c : Chain} {pid dex p to : Pubkey} (order : TokenInOrder c dex)
    (can : CanReceive c dex p to) : (withdrawal pid order can).amount = (portfolioAt c p).capital :=
  InitDex.word_back (withdrawal pid order can).start _ _ _ fun i small => match i, small with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- The vault holds the free money of each portfolio. -/
private theorem covered {c : Chain} {pid dex vault p : Pubkey} (ready : Payable c pid dex vault)
    (is : PortfolioOf c pid dex p) : free c p ≤ tokens c vault := by
  have all := ready.backed [p] (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
  simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Booked.owedBy_portfolio is,
    ite_true] at all
  unfold free
  omega

private theorem works {c : Chain} {pid dex vault p to : Pubkey} (ready : Payable c pid dex vault)
    (is : PortfolioOf c pid dex p) (closed : NoOpenPosition c p) (some_ : free c p ≠ 0)
    (can : CanReceive c dex p to) (room : tokens c to + free c p < 2 ^ 64) :
    (withdrawal pid ready.order can).ok := by
  have covered := covered ready is
  obtain ⟨dexIs, rfl, sane, -, usable, lives, address, order⟩ := ready
  obtain ⟨locked, margin⟩ := nothing_locked sane is closed
  have amount := amount_is (pid := pid) order can
  have writable : ∀ k ∈ [p, to, vaultOf c dex], metaIsWritable (withdrawal pid order can).metas k = true := by
    intro k member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals simp [metaIsWritable, withdrawal]
  have positive : 0 < (portfolioAt c p).capital := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero some_)
  refine Withdraw.worksWithoutPositions _ ⟨can.differ, Nat.le_refl 9, writable p (by simp), writable to (by simp),
    writable (vaultOf c dex) (by simp), ⟨sane.2.2.2 dex (.inl ⟨rfl, dexIs⟩), dexIs⟩,
    ⟨sane.2.2.2 p (.inr (.inr is)), is.1, is.2.1, is.2.2.1⟩, is.2.2.2, rfl, List.mem_singleton.mpr rfl, rfl, rfl, rfl,
    can.lives.1, lives, amount ▸ positive, amount ▸ UInt64.le_refl _, ?_⟩ ⟨?_, address_ready address⟩ ?_ margin
  · unfold Withdraw.Call.stays
    rw [amount]
    change (portfolioAt c p).capital.toNat - (portfolioAt c p).capital.toNat +
      (portfolioAt c p).totalLockedMm.toNat < 2 ^ 64
    rw [Nat.sub_self, Nat.zero_add]
    exact UInt64.toNat_lt _
  · rw [amount]
    unfold vaultOf at covered
    rw [Booked.tokens_eq (.inl usable.1.1)] at covered
    rw [Booked.tokens_eq (.inl can.token.1.1)] at room
    obtain ⟨⟨owner, size, -⟩, mint, authority, delegate, -, plain⟩ := usable
    obtain ⟨⟨owner', size', state'⟩, mint', plain'⟩ := can.token
    obtain ⟨mintOwner, mintSize, mintState, decimals⟩ := order.mint
    exact {
      srcOwner := owner, mintOwner, dstOwner := owner', srcSize := size, mintSize, dstSize := size'
      mintInit := mintState, mintDecimals := decimals, srcInit := order.unfrozen, dstInit := state', srcMint := mint
      dstMint := mint', srcNative := plain, dstNative := plain', srcAuthority := authority
      noMatchingDelegate := .inl fun one => absurd (delegate.symm.trans one) (by decide)
      debit := covered, credit := room, srcNonExec := order.vault, dstNonExec := can.lives.2 }
  · exact List.filter_eq_nil_iff.mpr fun l member => by simpa using closed l member

/-! ### What it leaves -/

/-- The account that is paid stays the same token account. -/
theorem paid_same {d : Withdraw.Call} (ok : d.ok) (funded : FundedTransfer d.vault.old d.dest.old d.amount)
    (plain : d.dest.old.splIsNative = 0) :
    Never.SameVault d.dest.old (d.after.acctOrEmpty d.dest.key) :=
  HistoryMoneyPayments.sameVault_of (Withdraw.tokensArrive d ok funded).destinationBytes plain

/-- No call makes a program of an account that is none. -/
theorem no_program {d : Withdraw.Call} (ok : d.ok) {k : Pubkey} (none_ : (d.c.acctOrEmpty k).executable = false)
    (lives : (d.after.acctOrEmpty k).lamports ≠ 0) : (d.after.acctOrEmpty k).executable = false := by
  rw [d.after_survivor ok lives]
  exact (Committed.shell d k).2.trans none_

/-- No account grows. -/
private theorem sizes_stay {d : Withdraw.Call} (ok : d.ok)
    (moved : Transferred d.c d.after d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key d.amount)
    (others : ∀ k, k ≠ d.pfl.key → k ≠ d.dest.key → k ≠ d.vault.key → d.after.acctOrEmpty k = d.c.acctOrEmpty k)
    (k : Pubkey) : (d.after.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size := by
  by_cases pfl : k = d.pfl.key
  · exact pfl ▸ (Withdraw.yourFreeMoneyPays d ok).2.1.2.2
  by_cases dest : k = d.dest.key
  · exact dest ▸ moved.destinationBytes.2.1
  by_cases vault : k = d.vault.key
  · exact vault ▸ moved.sourceBytes.2.1
  rw [others k pfl dest vault]

/-- One owner leaves, and the chain is as ready for the next one as before. -/
theorem one_leaves {c : Chain} {pid dex vault p to : Pubkey} (ready : Payable c pid dex vault)
    (is : PortfolioOf c pid dex p) (closed : NoOpenPosition c p) (some_ : free c p ≠ 0)
    (can : CanReceive c dex p to) (room : tokens c to + free c p < 2 ^ 64) :
    ∃ d : Withdraw.Call, d.c = c ∧ d.pid = pid ∧ d.dex.key = dex ∧ d.pfl.key = p ∧ d.dest.key = to ∧
      d.sg = [(portfolioAt c p).owner] ∧ d.amount = (portfolioAt c p).capital ∧ d.ok ∧
      Payable d.after pid dex vault ∧ d.after.slot = c.slot ∧
      tokens d.after to = tokens c to + free c p ∧ tokens d.after vault + free c p = tokens c vault ∧
      portfolioAt d.after p = { portfolioAt c p with capital := 0, bankrupt := 0 } ∧ positions d.after p = positions c
          p ∧
      ∀ k, k ≠ p → k ≠ to → k ≠ vault → d.after.acctOrEmpty k = c.acctOrEmpty k := by
  have ok := works ready is closed some_ can room
  have amount := amount_is (pid := pid) ready.order can
  obtain ⟨dexIs, rfl, sane, backed, usable, lives, address, order⟩ := ready
  generalize same : withdrawal pid order can = d at ok amount
  have onChain : d.c = c ∧ d.pid = pid ∧ d.sg = [(portfolioAt c p).owner] := by
    subst same
    exact ⟨rfl, rfl, rfl⟩
  have named : d.dex.key = dex ∧ d.pfl.key = p ∧ d.dest.key = to ∧ d.vault.key = vaultOf c dex := by
    subst same
    exact ⟨rfl, rfl, rfl, rfl⟩
  clear same
  obtain ⟨rfl, rfl, signs⟩ := onChain
  obtain ⟨rfl, rfl, rfl, vaultIs⟩ := named
  rw [← vaultIs] at lives backed address ⊢
  have usable_ := usable
  obtain ⟨init, -, -, delegate, -, plain⟩ := usable
  change IsLiveSplAccount (d.c.acctOrEmpty (vaultOf d.c d.dex.key)) at init
  change (d.c.acctOrEmpty (vaultOf d.c d.dex.key)).splDelegateOpt = 0 at delegate
  change (d.c.acctOrEmpty (vaultOf d.c d.dex.key)).splIsNative = 0 at plain
  rw [← vaultIs] at init delegate plain
  have funded : FundedTransfer d.vault.old d.dest.old d.amount :=
    ⟨lives, can.lives.1, fun native => absurd plain native⟩
  have moved := Withdraw.tokensArrive d ok funded
  obtain ⟨paid, -, legs, -⟩ := Withdraw.yourFreeMoneyPays d ok
  have others : ∀ k, k ≠ d.pfl.key → k ≠ d.dest.key → k ≠ d.vault.key →
      d.after.acctOrEmpty k = d.c.acctOrEmpty k := fun k pfl dest vault =>
    d.after_of_onlyChanges ok (Withdraw.nothingElseChanges d ok).1 (by simp [pfl, dest, vault])
  have differ := can.differ
  rw [← vaultIs] at differ
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at differ
  have dexSame := others d.dex.key differ.1.1 differ.1.2.2.1 differ.1.2.2.2.2.1
  have mintSame := others (dexAt d.c d.dex.key).quoteMint (Ne.symm differ.2.1.2.2.1) (Ne.symm differ.2.2.2.1.1)
    differ.2.2.2.2.1.1
  have dexNow : dexAt d.after d.dex.key = dexAt d.c d.dex.key := by
    unfold dexAt
    rw [dexSame]
  have vaultNow : vaultOf d.after d.dex.key = d.vault.key := by
    unfold vaultOf at vaultIs ⊢
    rw [dexNow, vaultIs]
  have vault := HistoryMoneyPayments.sameVault_of (moved.sourceByOwner delegate) plain
  have livesNow := vault.funded lives
  refine ⟨d, rfl, rfl, rfl, rfl, rfl, signs, amount, ok, ⟨?_, vaultNow, Withdraw.keepsSane d ok _ sane,
    Booked.balanced_keeps (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩) (Withdraw.theMoneyIsThere d ok funded).1
      backed, ?_, livesNow, dexNow ▸ address, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, others⟩
  · unfold DexOf at dexIs ⊢
    rwa [dexSame]
  · unfold Headline.VaultIsThere at usable_ ⊢
    unfold vaultOf at vaultIs
    dsimp only at usable_ ⊢
    rw [dexNow]
    rw [← vaultIs] at usable_ ⊢
    obtain ⟨init, mint, owner, delegate, close, native⟩ := usable_
    exact ⟨vault.live init, vault.mint.trans mint, vault.owner.trans owner, vault.delegate.trans delegate,
      vault.close.trans close, vault.native.trans native⟩
  · dsimp only
    rw [dexNow, mintSame]
    exact order.mint
  · rw [vaultNow]
    exact no_program ok (vaultIs ▸ order.vault) livesNow
  · rw [vaultNow]
    exact ((moved.sourceByOwner delegate).2.2.2 108 (by omega)).trans (vaultIs ▸ order.unfrozen)
  · exact fun k => sizes_stay ok moved others k ▸ order.sizes k
  · rw [d.after_eq ok]
    unfold removeEmptied Attempt.committed
    split
    all_goals rfl
  · rw [Booked.tokens_eq (.inl (moved.destinationBytes.1.trans can.token.1.1)), Booked.tokens_eq (.inl can.token.1.1)]
    exact moved.arrived.trans (congrArg _ (congrArg UInt64.toNat amount))
  · rw [Booked.tokens_eq (.inl (moved.sourceBytes.1.trans init.1)), Booked.tokens_eq (.inl init.1)]
    exact (congrArg _ (congrArg UInt64.toNat amount.symm)).trans moved.left
  · refine Eq.trans (show portfolioAt d.after d.pfl.key = _ from paid) ?_
    rw [amount]
    change { portfolioAt d.c d.pfl.key with
      capital := (portfolioAt d.c d.pfl.key).capital - (portfolioAt d.c d.pfl.key).capital, bankrupt := 0 } = _
    rw [UInt64.sub_self]
  · unfold positions
    exact congrArg _ (List.map_congr_left fun j small => legs j (List.mem_range.mp small))

end Percolator.Core.Proofs.EverybodyOut
