import Percolator.Core.Proofs.TakeoverAttempts
import Percolator.Core.Proofs.TradeSignedAttempts
import Percolator.Core.Proofs.TradeWithMatcherAttempts
import Percolator.Core.Proofs.HistoryMoneyPortfolio
import Percolator.Core.Proofs.HistoryMoneyPayments
import Percolator.Core.Proofs.InitDex

/-!
# `OpMoney` for every operation

A new DEX starts with a vault of its own, and with it every operation that the program has owes nothing more
(`opMoney_all`). So with `OpsStep`, along every history the vaults that only the program signs for cover the records
(`vaults_cover`), which is the Headline's sentence 0 (`staysSane`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.HistoryMoneyAll

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.InitDex
open Percolator.Core.Audit.Headline (VaultIsThere)
open Percolator.Core.Proofs.Never Percolator.Core.Proofs.Booked Percolator.Core.Proofs.InitDex

/-- Bytes 0 to 31 of a new token account are its mint. -/
private theorem mint_bytes (mint authority : Pubkey) (j : Nat) (small : j < 32) :
    some (byteArrayRead (tokenAccountData mint authority) j) = (pubkeyToBytes mint)[j]? := by
  have long (k : Pubkey) : (pubkeyToBytes k).length = 32 := rfl
  have size : (tokenAccountData mint authority).size = 165 := rfl
  have inside : j < (tokenAccountData mint authority).size := by omega
  rw [byteArrayRead, dite_eq_left inside]
  change some ((tokenAccountData mint authority).data[j]'inside) = _
  rw [← Array.getElem?_eq_getElem]
  change (pubkeyToBytes mint ++ pubkeyToBytes authority ++ List.replicate 44 0 ++ [1] ++
    List.replicate 56 0).toArray[j]? = _
  rw [List.getElem?_toArray, List.getElem?_append_left, List.getElem?_append_left, List.getElem?_append_left,
    List.getElem?_append_left]
  all_goals
    simp only [List.length_append, List.length_replicate, List.length_singleton, long]
    omega

private theorem mint_back (s : SvmState) (mint authority : Pubkey) :
    byteArrayReadPubkey (tokenAccountData mint authority) 0 = mint := by
  have word : ∀ (at_ : Nat) (w : UInt64), (∀ i < 8, (pubkeyToBytes mint)[at_ + i]? = (u64ToLeBytes w)[i]?) →
      at_ + 8 ≤ 32 → byteArrayReadU64 (tokenAccountData mint authority) at_ = w := fun at_ w same fits => by
    refine word_back s _ _ w fun i small => ?_
    rw [← same i small, ← mint_bytes mint authority (at_ + i) (by omega)]
  have w0 : byteArrayReadU64 (tokenAccountData mint authority) 0 = mint.w0 :=
    word 0 mint.w0 (fun i small => match i, small with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl) (by decide)
  have w1 : byteArrayReadU64 (tokenAccountData mint authority) (0 + 8) = mint.w1 :=
    word 8 mint.w1 (fun i small => match i, small with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl) (by decide)
  have w2 : byteArrayReadU64 (tokenAccountData mint authority) (0 + 16) = mint.w2 :=
    word 16 mint.w2 (fun i small => match i, small with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl) (by decide)
  have w3 : byteArrayReadU64 (tokenAccountData mint authority) (0 + 24) = mint.w3 :=
    word 24 mint.w3 (fun i small => match i, small with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl) (by decide)
  unfold byteArrayReadPubkey
  rw [w0, w1, w2, w3]

/-- A new DEX: the DEXes that were there keep their vaults, and nothing names the new one. -/
theorem initDex : OpMoney IxOp.initDex := by
  refine opMoney_of_handler Percolator.Core.itself ?_
  intro dep run ran pid _ numbered _ absent money step
  let d : Audit.InitDex.Call := { run with enough := Nat.le_of_eq (exact_count run ran).symm }
  have ok : d.ok := ran
  change MoneyStep dep d.c d.committed
  change d.pid = dep.progId at pid
  change Numbered d.c d.pid at numbered
  obtain ⟨made, sameVault_, plainNew⟩ := vaultIsNew d ok
  obtain ⟨-, isNew, _, canonical, asked⟩ := dexAsAsked d ok
  have only : d.OnlyChanges [d.dex.key, d.payer.key, d.vault.key] := (nothingElse d ok).1
  have dexThere : d.committed.acctOrEmpty d.dex.key = d.after.acctOrEmpty d.dex.key :=
    (d.after_survivor ok isNew.1).symm
  have vaultNow : d.committed.acctOrEmpty d.vault.key = { d.c.acctOrEmpty d.vault.key with
      owner := splTokenProgId, lamports := (d.committed.acctOrEmpty d.vault.key).lamports,
      data := tokenAccountData d.mint.key d.vault.key } := by
    have there := made.there
    generalize (d.committed.acctOrEmpty d.vault.key).lamports = l at there
    unfold Chain.acctOrEmpty
    rw [there]
    rfl
  have newSize : (d.committed.acctOrEmpty d.vault.key).data.size = 165 := by
    rw [vaultNow]
    rfl
  have sizes : (0 : Nat) ≠ 165 ∧ (165 : Nat) ≠ Rec.Dex.size.toNat ∧ Rec.Dex.size.toNat ≠ 165 := by decide
  have unused : (d.c.acctOrEmpty d.vault.key).data.size = 0 := made.unused.2
  -- the accounts that change record nothing, before and after
  have owed : ∀ x k, owedBy d.committed d.pid x k = owedBy d.c d.pid x k := by
    intro x k
    rcases changed d ok k with eq | ⟨before, now, -⟩
    · exact owedBy_same eq
    rw [owedBy_size before.not_record.1 before.not_record.2, owedBy_size now.not_record.1 now.not_record.2]
  -- no other account becomes a DEX
  have news : ∀ x, DexOf d.committed d.pid x → x ≠ d.dex.key → DexOf d.c d.pid x := by
    intro x is dex
    unfold DexOf at is ⊢
    by_cases vault : x = d.vault.key
    · subst vault
      exact absurd (newSize.symm.trans is.2.1) sizes.2.1
    by_cases payer : x = d.payer.key
    · subst payer
      rw [made.payerKept] at is
      exact is
    rw [only x (by simp [dex, payer, vault])] at is
    exact is
  have fresh : ¬ DexOf d.c d.pid d.dex.key := fun is =>
    absurd ((wasBlank d ok).symm.trans is.2.2) (by decide)
  have both : ∀ x, DexOf d.c d.pid x → OnlyItSigns dep (vaultOf d.c x) → Safe d.c d.pid x →
      Safe d.committed d.pid x ∧ Booked d.pid x (vaultOf d.c x) d.c d.committed := by
    intro x was onlyIts old
    have init : IsLiveSplAccount (d.c.acctOrEmpty (vaultOf d.c x)) := old.1.1
    have notVault : vaultOf d.c x ≠ d.vault.key := fun same =>
      sizes.1 (unused.symm.trans (same ▸ init.2.1))
    have notDex : vaultOf d.c x ≠ d.dex.key := fun same => by
      have long := init.2.1
      rw [same] at long
      have dexLong : (d.c.acctOrEmpty d.dex.key).data.size = Rec.Dex.size.toNat := by
        obtain ⟨-, -, -, -, size, -⟩ := dexWritten d ok
        exact size
      exact sizes.2.2 (dexLong.symm.trans long)
    have notPayer : vaultOf d.c x ≠ d.payer.key := fun same => by
      refine absent _ onlyIts (same ▸ ?_)
      have allowed := onlyIfAllowed d ok
      exact allowed.2.2.2.2.2.2.2.1
    have kept : d.committed.acctOrEmpty (vaultOf d.c x) = d.c.acctOrEmpty (vaultOf d.c x) :=
      only _ (by simp [notDex, notPayer, notVault])
    have same : SameVault (d.c.acctOrEmpty (vaultOf d.c x)) (d.committed.acctOrEmpty (vaultOf d.c x)) :=
      sameVault_refl kept
    have booked : Booked d.pid x (vaultOf d.c x) d.c d.committed := by
      refine ⟨same, .inr ⟨owed x, Nat.le_of_eq ?_⟩⟩
      unfold tokens
      rw [kept]
    exact ⟨safe_of step numbered was old same (booked.covers old.2.2), booked⟩
  have view : dexAt d.committed d.dex.key = d.dex.after := by
    unfold dexAt
    rw [dexThere]
    rfl
  have vaultIs : vaultOf d.committed d.dex.key = d.vault.key := by
    unfold vaultOf
    rw [view, asked]
  have nothing : ∀ k, owedBy d.committed d.pid d.dex.key k = 0 := fun k => by
    rw [owed]
    have noMarket : ¬ MarketOf d.c d.pid d.dex.key k := fun m => fresh (numbered.markets _ _ m).1.1
    have noPortfolio : ¬ PortfolioOf d.c d.pid d.dex.key k := fun p => fresh (numbered.portfolios _ _ p).1
    exact (ite_eq_right noMarket).trans (ite_eq_right noPortfolio)
  refine ⟨fun x was only old => pid ▸ (both x (pid ▸ was) only (pid ▸ old)).1, fun x is new onlyIts => ?_,
    fun x is new => ?_, fun x was only old => pid ▸ (both x (pid ▸ was) only (pid ▸ old)).2, fun x is new => ?_⟩
  rotate_left 2
  · rw [← pid] at is new ⊢
    obtain rfl : x = d.dex.key := Decidable.byContradiction fun ne => new (news x is ne)
    unfold VaultAtItsAddress vaultOf
    rw [view, asked]
    exact canonical
  rotate_left
  · rw [← pid] at is new ⊢
    obtain rfl : x = d.dex.key := Decidable.byContradiction fun ne => new (news x is ne)
    refine ⟨?_, nothing⟩
    have amount : byteArrayReadU64 (tokenAccountData d.mint.key d.vault.key) 64 = 0 :=
      word_back d.start _ _ 0 fun i small => match i, small with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    unfold tokens
    rw [vaultIs, vaultNow]
    exact (ite_eq_left (.inl rfl)).trans (congrArg UInt64.toNat amount)
  rw [← pid] at is new ⊢
  have isDex : x = d.dex.key := Decidable.byContradiction fun ne => new (news x is ne)
  subst isDex
  have keys : (dexAt d.committed d.dex.key).vaultPda = d.vault.key ∧
      (dexAt d.committed d.dex.key).quoteMint = d.mint.key := by
    rw [view, asked]
    exact ⟨rfl, rfl⟩
  have usable : VaultIsThere d.committed d.dex.key := by
    change IsLiveSplAccount (d.committed.acctOrEmpty (vaultOf d.committed d.dex.key)) ∧
      (d.committed.acctOrEmpty (vaultOf d.committed d.dex.key)).splMint =
        (dexAt d.committed d.dex.key).quoteMint ∧
      (d.committed.acctOrEmpty (vaultOf d.committed d.dex.key)).splOwner = vaultOf d.committed d.dex.key ∧
      (d.committed.acctOrEmpty (vaultOf d.committed d.dex.key)).splDelegateOpt = 0 ∧
      (d.committed.acctOrEmpty (vaultOf d.committed d.dex.key)).splCloseAuthOpt = 0 ∧
      (d.committed.acctOrEmpty (vaultOf d.committed d.dex.key)).splIsNative = 0
    rw [vaultIs, keys.2, vaultNow]
    refine ⟨⟨rfl, rfl, .inl rfl⟩, mint_back d.start _ _, authority_back d.start _ _, (tokenOptions _ _).1, ?_,
      (tokenOptions _ _).2⟩
    change byteArrayReadU32 (tokenAccountData d.mint.key d.vault.key) 129 = 0
    have zero : ∀ i < 4, byteArrayRead (tokenAccountData d.mint.key d.vault.key) (129 + i) = 0 :=
      fun i small => match i, small with
        | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    unfold byteArrayReadU32
    rw [show byteArrayRead (tokenAccountData d.mint.key d.vault.key) 129 = 0 from zero 0 (by decide),
      zero 1 (by decide), zero 2 (by decide), zero 3 (by decide)]
    rfl
  refine ⟨⟨usable, ?_, fun ks unique => ?_⟩, fun e isE same => ?_⟩
  · rw [vaultIs]
    exact made.stays
  · have zero : owedByAll d.committed d.pid d.dex.key ks = 0 := by
      unfold owedByAll
      clear unique
      induction ks with
      | nil => rfl
      | cons k rest ih => rw [List.map_cons, List.sum_cons, nothing k, ih]
    omega
  · refine Decidable.byContradiction fun ne => ?_
    have was := news e isE ne
    have live : LiveDex d.c d.pid e := ⟨was, (numbered.dexes e was).1⟩
    have before : vaultOf d.committed e = vaultOf d.c e := by
      have kept : (dexAt d.committed e).vaultPda = (dexAt d.c e).vaultPda := by
        have keys : dexAt d.committed e =
            { dexAt d.c e with nextMarketId := (dexAt d.committed e).nextMarketId } := step.keys e live
        rw [keys]
      exact kept
    have eVault : vaultOf d.c e = d.vault.key := before.symm.trans (same.trans vaultIs)
    have onlyE : OnlyItSigns dep (vaultOf d.c e) := by
      rw [eVault, ← vaultIs]
      exact onlyIts
    have safe := money.safe e (pid ▸ was) onlyE
    have long := safe.1.1.2.1
    change (d.c.acctOrEmpty (vaultOf d.c e)).data.size = 165 at long
    rw [eVault] at long
    exact sizes.1 (unused.symm.trans long)

/-! ### All operations -/

theorem opMoney_all (op : UInt8) : OpMoney op := by
  by_cases listed : ∃ run, (op, run) ∈ Percolator.Core.rows
  · obtain ⟨run, member⟩ := listed
    simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    all_goals first
      | exact initDex
      | exact HistoryMoneyOps.createMarket
      | exact HistoryMoneyOps.price
      | exact HistoryMoneyOps.initPortfolio
      | exact HistoryMoneyPayments.payIn .portfolio
      | exact HistoryMoneyPayments.withdrawCollateral
      | exact HistoryMoneyPayments.payIn .crossMarginBuffer
      | exact HistoryMoneyPayments.potPayout .crossMarginBuffer
      | exact HistoryMoneyPortfolio.refresh
      | exact TradeSignedAttempts.firstRows.money
      | exact HistoryMoneyPortfolio.liquidate
      | exact HistoryMoneyPortfolio.clearDeadLeg
      | exact HistoryMoneyOps.windDown
      | exact TakeoverAttempts.firstRows.money
      | exact HistoryMoneyOps.resolve
      | exact HistoryMoneyOps.claimResolved
      | exact HistoryMoneyOps.closeAccount
      | exact HistoryMoneyOps.closeEmptied
      | exact HistoryMoneyPayments.potPayout .reward
      | exact HistoryMoneyOps.setPortfolioMatcher
      | exact TradeWithMatcherAttempts.firstRows.money
      | exact HistoryMoneyPayments.payIn .bankruptcyBuffer
      | exact HistoryMoneyPayments.potPayout .bankruptcyBuffer
      | exact HistoryMoneyOps.closeMarket
  -- no call with another first byte succeeds
  · intro dep c c' metas sg data calls reached _ _ _ byte one _
    have entry : dep.entrypoint = Percolator.Core.program := reached.1
    obtain ⟨bounds, ran⟩ := one.ran
    rw [entry] at ran
    have found := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
    rw [byte] at found
    obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp (show op ∈ Percolator.Core.rows.map Prod.fst from found)
    exact absurd ⟨run, member⟩ listed

/-- Along every history, the vault of a DEX that only the program signs for is usable and holds what the DEX owes. -/
theorem vaults_cover (ops : OpsStep) {dep : Deployment} {c : Chain}
    (reached : Reached Percolator.Core.program dep c) : Money dep c :=
  money_reached ops opMoney_all reached

/-- **Headline 0**, from the list of operations. -/
theorem staysSane (ops : OpsStep) : Audit.Headline.StaysSane := by
  intro dep c dex reached is
  refine ⟨(reached_sane ops reached).2 dex, fun only => ?_⟩
  have safe := (vaults_cover ops reached).safe dex is only
  exact ⟨safe.1, safe.2.2⟩

end Percolator.Core.Proofs.HistoryMoneyAll
