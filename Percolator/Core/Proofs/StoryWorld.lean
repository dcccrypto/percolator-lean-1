import LeanSVM.Verify.PromiseHistory
import Percolator.Core.Audit.InitDex
import Percolator.Core.Audit.Headline
import Percolator.Core.Proofs.StoryBytes

/-!
# One history of Core: the accounts in it

A `World` is what all accounts of the history hold at one moment, and `chain w` is the chain with these accounts. Every
operation of the history leads from `chain w` to `chain w'`, both given. So nothing has to be run twice, and
whatever is asked of a moment is asked of accounts that are written down.

Two DEXes of one token. The first has two markets and three traders, Ann, Bob and Cleo. A matcher has an account that
is used only in `StoryMatcher`. The addresses of the two vaults are the ones that the program derives, computed here.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Proofs.ClearPosition.Examples (key)

def program := key 1
def otherDex := key 9
def dex := key 10
def mint := key 12
def market := key 18
def second := key 19
def ann := key 14
def bob := key 15
def cleo := key 16
def annKey := key 21
def cleoKey := key 23
def priceKey := key 24
/-- The BufferPools program. The market's keys for the cross-margin buffer and the bankruptcy buffer are two of its
    pools, and each has a
receipt. `Percolator.BufferPools.Proofs` computes the addresses of the pools. -/
def crossMarginFunder := key 2
def crossMarginBufferKey : Pubkey := ⟨2519544817045158905, 7500280602427027394, 15521518179844873505,
    15478295245594853938⟩
def bankruptcyBufferKey : Pubkey := ⟨5261427106627307706, 15852235105872580425, 16721775761512611923,
    5205490661961606840⟩
def crossMarginBufferShares := key 35
def bankruptcyBufferShares := key 37
/-- Who pays into both pools. -/
def saver := key 39
/-- A matcher, and its account for the portfolio of Bob. -/
def matcher := key 40
def quotes := key 41
def rewardKey := key 27
def payer := key 28
def bobKey := key 29
def annTokens := key 31
def bobTokens := key 32
def cleoTokens := key 33
def poolTokens := key 34

/-- The address of the vault of `dex`, computed below. -/
def vault : Pubkey := ⟨3853522465869253987, 1531741390227436817, 1637157852193473385, 15752741216795655482⟩
def otherVault : Pubkey := ⟨13930739570492358708, 14295764848865634767, 11692332643263243353, 15841092175849057490⟩

theorem vault_is : InitDex.vaultSeeds dex = u32ToLeBytes TAG_DEX_VAULT ++ pubkeyToBytes dex ∧
    CanonicalBump (InitDex.vaultSeeds dex) program vault 255 := by
  refine ⟨rfl, ?_⟩
  unfold CanonicalBump
  decide +kernel

theorem otherVault_is : CanonicalBump (InitDex.vaultSeeds otherDex) program otherVault 253 := by
  unfold CanonicalBump
  decide +kernel

/-! ### The accounts -/

structure Body where
  (owner : Pubkey) (lamports : UInt64) (data : ByteArray)

def Body.at_ (b : Body) (k : Pubkey) : ChainAcct := ⟨k, b.owner, b.lamports, b.data, false⟩

/-- The data of a token account of the mint: `n` tokens of `owner`. -/
def tokenData (owner : Pubkey) (n : UInt64) : ByteArray :=
  ⟨⟨pubkeyToBytes mint ++ pubkeyToBytes owner ++ u64ToLeBytes n ++ List.replicate 36 0 ++ [1] ++ List.replicate 56 0⟩⟩

/-- What a token account needs to stay. -/
def tokenRent : UInt64 := UInt64.ofNat (rentExemptMinBalance ({} : RentSysvar) 165)

def tokensOf (owner : Pubkey) (n : UInt64) : Body := ⟨splTokenProgId, tokenRent, tokenData owner n⟩

/-- Somebody's wallet. -/
def wallet : Body := ⟨systemProgId, 1000000000, ByteArray.empty⟩

def mintBody : Body := ⟨splTokenProgId, 10000000, ⟨⟨List.replicate 44 0 ++ [6, 1] ++ List.replicate 36 0⟩⟩⟩

/-- The program of the matcher. -/
def matcherProgram : ChainAcct := ⟨matcher, key 3, 1000000, ByteArray.empty, true⟩

/-- What changes in the history. -/
structure World where
  slot : UInt64
  (dex otherDex market second ann bob cleo : Body)
  (vault otherVault payer : Body)
  (crossMarginBufferPool bankruptcyBufferPool crossMarginBufferReceipt bankruptcyBufferReceipt quotes : Body)
  (annHas bobHas cleoHas poolHas : UInt64)

def allAccounts (w : World) : List ChainAcct := [
  w.dex.at_ dex, w.otherDex.at_ otherDex, w.market.at_ market, w.second.at_ second, w.ann.at_ ann,
  w.bob.at_ bob, w.cleo.at_ cleo, w.vault.at_ vault, w.otherVault.at_ otherVault, w.payer.at_ payer, mintBody.at_ mint,
  (tokensOf annKey w.annHas).at_ annTokens, (tokensOf bobKey w.bobHas).at_ bobTokens,
  (tokensOf cleoKey w.cleoHas).at_ cleoTokens, (tokensOf saver w.poolHas).at_ poolTokens,
  wallet.at_ annKey, wallet.at_ bobKey, wallet.at_ cleoKey, wallet.at_ priceKey,
  w.crossMarginBufferPool.at_ crossMarginBufferKey, w.bankruptcyBufferPool.at_ bankruptcyBufferKey,
      wallet.at_ rewardKey,
  w.crossMarginBufferReceipt.at_ crossMarginBufferShares, w.bankruptcyBufferReceipt.at_ bankruptcyBufferShares,
      wallet.at_ saver,
  matcherProgram, w.quotes.at_ quotes]

def keys : List Pubkey := [dex, otherDex, market, second, ann, bob, cleo, vault, otherVault, payer, mint, annTokens,
  bobTokens, cleoTokens, poolTokens, annKey, bobKey, cleoKey, priceKey, crossMarginBufferKey, bankruptcyBufferKey,
      rewardKey,
  crossMarginBufferShares, bankruptcyBufferShares, saver, matcher, quotes]

def chain (w : World) : Chain := WitnessAuto.mkChain w.slot (allAccounts w)

theorem keys_are (w : World) : (allAccounts w).map (·.key) = keys := rfl
theorem keys_once : keys.Nodup := by decide +kernel

theorem found {l : List ChainAcct} : (l.map (·.key)).Nodup → ∀ a ∈ l, l.find? (fun b => b.key == a.key) = some a := by
  induction l with
  | nil => exact fun _ _ h => absurd h List.not_mem_nil
  | cons b l ih =>
    intro once a member
    rw [List.map_cons, List.nodup_cons] at once
    rcases List.mem_cons.mp member with rfl | later
    · exact List.find?_cons_of_pos (beq_self_eq_true _)
    · refine (List.find?_cons_of_neg ?_).trans (ih once.2 a later)
      exact fun same => once.1 (eq_of_beq same ▸ List.mem_map_of_mem later)

variable {w w' : World}

theorem accts_of {a : ChainAcct} (member : a ∈ allAccounts w) : (chain w).accts a.key = some a :=
  found (keys_are w ▸ keys_once) a member

theorem holds {a : ChainAcct} (member : a ∈ allAccounts w) : (chain w).acctOrEmpty a.key = a := by
  unfold Chain.acctOrEmpty
  rw [accts_of member]

theorem nothing {k : Pubkey} (no : k ∉ keys) : (chain w).accts k = none := by
  refine List.find?_eq_none.mpr fun a member same => no ?_
  rw [← keys_are w, ← eq_of_beq same]
  exact List.mem_map_of_mem member

theorem empty {k : Pubkey} (no : k ∉ keys) : (chain w).acctOrEmpty k = emptyChainAcct k := by
  unfold Chain.acctOrEmpty
  rw [nothing no]
  rfl

theorem exists_of {k : Pubkey} (is : k ∈ keys) : ∃ a ∈ allAccounts w, a.key = k := by
  rw [← keys_are w] at is
  obtain ⟨a, member, same⟩ := List.mem_map.mp is
  exact ⟨a, member, same⟩

/-! ### One operation -/

/-- Anybody may sign, except for the two vaults. Which addresses have no key is computed as Solana does. -/
def dep : Deployment :=
  .anyone program Percolator.Core.program ConcreteIsOffCurvePda fun k => k = vault ∨ k = otherVault

theorem onlyItSigns : OnlyItSigns dep vault ∧ OnlyItSigns dep otherVault := by
  have a : ConcreteIsOffCurvePda vault := by
    unfold ConcreteIsOffCurvePda
    decide +kernel
  have b : ConcreteIsOffCurvePda otherVault := by
    unfold ConcreteIsOffCurvePda
    decide +kernel
  exact ⟨⟨a, .inl rfl, fun no => no (.inl rfl), by decide, by decide⟩,
    ⟨b, .inr rfl, fun no => no (.inr rfl), by decide, by decide⟩⟩

variable {op : UInt8} {n : Nat}

/-- What a successful call leaves is the next chain, if every account is as the next world says. -/
theorem committed_is {entry : Ptr → SolanaM Unit} (d : Attempt entry op n) (from_ : d.c = chain w) (ok : d.ok)
    (slot : w'.slot = w.slot) (known : ∀ m ∈ d.metas, m.isWritable = true → m.key ∈ keys)
    (each : ∀ a ∈ allAccounts w', d.committed.acctOrEmpty a.key = a) : d.committed = chain w' := by
  obtain ⟨post, run, accepted⟩ := ok
  have is : d.committed = commitIx (chain w) d.metas d.sg post := by
    unfold Attempt.committed
    rw [d.result_of_run run accepted, ← from_]
  have accts : d.committed.accts = (chain w').accts := by
    funext k
    by_cases in_ : k ∈ keys
    · obtain ⟨a, member, rfl⟩ := exists_of (w := w') in_
      rw [accts_of member]
      have now := each a member
      obtain ⟨b, member', same⟩ := exists_of (w := w) in_
      have there : ∃ x, d.committed.accts a.key = some x := by
        rw [is]
        rcases commitIx_accts_cases (chain w) d.metas d.sg post a.key with kept | ⟨_, _, _, _, _, new⟩
        · exact ⟨b, kept.trans (same ▸ accts_of member')⟩
        · exact ⟨_, new⟩
      obtain ⟨x, some_⟩ := there
      unfold Chain.acctOrEmpty at now
      rw [some_] at now
      rw [some_]
      exact congrArg some now
    · rw [nothing in_, is]
      rcases commitIx_accts_cases (chain w) d.metas d.sg post k with kept | ⟨_, _, _, writable, _⟩
      · exact kept.trans (nothing in_)
      · obtain ⟨m, member, both⟩ := List.any_eq_true.mp writable
        rw [Bool.and_eq_true] at both
        exact absurd (eq_of_beq both.1 ▸ known m member both.2) in_
  rw [is] at accts ⊢
  unfold commitIx at accts ⊢
  dsimp only at accts
  simp only [chain, WitnessAuto.mkChain] at accts ⊢
  simp only [accts, slot]

/-- One successful call as a step of the history. -/
theorem step_of (d : Attempt Percolator.Core.program op n) (from_ : d.c = chain w) (mine : d.pid = program)
    (signers : ∀ k ∈ d.sg, ed25519IsOffCurve k = false) (ok : d.ok) (to : d.committed = chain w') :
    EntryStep dep (chain w) (.ours d.metas d.sg d.ix d.calls) (chain w') := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  have calls : post.cpiCalls = d.calls := by
    unfold Attempt.calls
    rw [Attempt.result_of_run _ run accepted]
  rw [← to, committed, ← from_]
  refine .ours (cpi := d.cpi) (linked := d.linked) (returns := d.returns) ?_
    (fun k signs => .inl ⟨trivial, ?_⟩) d.fits d.unlinked ?_ calls
    (by rw [show dep.progId = d.pid from mine.symm]; exact accepted)
  · change CpiPolicyNested program d.cpi
    rw [← mine]
    exact d.policy
  · intro off
    have on := signers k signs
    change ed25519IsOffCurve k = true at off
    rw [on] at off
    cases off
  · change Percolator.Core.program ACC_MEM_LO { serializeTxWithCpi d.c d.metas d.sg d.ix program d.cpi with
      linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns } = _
    rw [← mine]
    exact run

/-- Any successful call is a step of a deployment where no address is without a key. -/
theorem step_alone (d : Attempt Percolator.Core.program op n) (ok : d.ok) :
    EntryStep (.anyone d.pid Percolator.Core.program (fun _ => False) fun _ => False) d.c
      (.ours d.metas d.sg d.ix d.calls) d.committed := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  have calls : post.cpiCalls = d.calls := by
    unfold Attempt.calls
    rw [Attempt.result_of_run _ run accepted]
  rw [committed]
  exact .ours (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy
    (fun _ _ => .inl ⟨trivial, id⟩) d.fits d.unlinked run calls accepted

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
