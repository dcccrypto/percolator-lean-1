import Percolator.MintStays
import Percolator.Reward.Proofs.HistoryMoneyOps
import Percolator.Reward.Proofs.ClaimArrives

/-!
# Percolator.Reward.Proofs.HistoryMoney

`InitReward`, `StartEpoch`, what other programs do and the passing of time keep the money of every reward in order, so
histories do: `VaultCoversDebts` and `EscrowHoldsBids`, and with them all sentences about histories.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History

variable {cfg : Pubkey} {m : Nat}

/-! ### `InitReward` -/

theorem record_rest (bump q : UInt8) (core dex market quoteMint quoteVault targetMint targetEscrow : Pubkey)
    (epochSlots minBatch rate marketId minRate : UInt64) :
    let r := Reward.Rec.Reward.readBytes ⟨(Audit.InitReward.record bump q core dex market quoteMint quoteVault
      targetMint targetEscrow epochSlots minBatch rate marketId minRate).toArray⟩
    r.pdaBump = bump ∧ r.targetMint = targetMint ∧ r.activeQuote = 0 ∧ r.rollover = 0 ∧ r.pendingClaims = 0 := by
  intro r
  have l32 : ∀ v : UInt32, (u32ToLeBytes v).length = 4 := fun _ => rfl
  have l8 : ([bump, q, 0, 0] : List UInt8).length = 4 := rfl
  have lpk : ∀ p : Pubkey, (pubkeyToBytes p).length = 32 := fun _ => rfl
  have l64 : ∀ v : UInt64, (u64ToLeBytes v).length = 8 := fun _ => rfl
  have each : ∀ b : ByteArray, let r := Reward.Rec.Reward.readBytes b
      r.pdaBump = byteArrayRead b 4 ∧ r.targetMint = byteArrayReadPubkey b 168 ∧
      r.activeQuote = byteArrayReadU64 b 296 ∧ r.rollover = byteArrayReadU64 b 304 ∧
      r.pendingClaims = byteArrayReadU64 b 312 := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  have zero (l : List UInt8) (o : Nat) (zeros : ∀ i, i < 8 → l.getD (o + i) 0 = 0) :
      byteArrayReadU64 ⟨l.toArray⟩ o = 0 := by
    have at_ (i : Nat) (small : i < 8) : byteArrayRead ⟨l.toArray⟩ (o + i) = 0 :=
      (read_list l (o + i)).trans (zeros i small)
    unfold byteArrayReadU64 byteArrayReadU32
    rw [show byteArrayRead ⟨l.toArray⟩ o = 0 from at_ 0 (by omega), at_ 1 (by omega), at_ 2 (by omega),
      at_ 3 (by omega), show byteArrayRead ⟨l.toArray⟩ (o + 4) = 0 from at_ 4 (by omega),
      show byteArrayRead ⟨l.toArray⟩ (o + 4 + 1) = 0 from at_ 5 (by omega),
      show byteArrayRead ⟨l.toArray⟩ (o + 4 + 2) = 0 from at_ 6 (by omega),
      show byteArrayRead ⟨l.toArray⟩ (o + 4 + 3) = 0 from at_ 7 (by omega)]
    rfl
  obtain ⟨bumpAt, mintAt, activeAt, rolledAt, pendingAt⟩ := each ⟨(Audit.InitReward.record bump q core dex market
    quoteMint quoteVault targetMint targetEscrow epochSlots minBatch rate marketId minRate).toArray⟩
  dsimp only [r]
  rw [bumpAt, mintAt, activeAt, rolledAt, pendingAt]
  unfold Audit.InitReward.record
  simp only [List.append_assoc]
  refine ⟨rfl, ?_, zero _ _ fun i small => ?_, zero _ _ fun i small => ?_, zero _ _ fun i small => ?_⟩
  · simp (discharger := simp only [l32, l8, lpk, Nat.reduceSub, Nat.reduceLeDiff]) only
      [readPubkey_skip, l32, l8, lpk, Nat.reduceSub, readPubkey_head]
  all_goals
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp (discharger := simp only [l32, l8, lpk, l64, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff]) only
        [List.getD_eq_getElem?_getD, List.getElem?_append_right, l32, l8, lpk, l64, Nat.reduceAdd, Nat.reduceSub]
      rfl

theorem init_money (d : Audit.InitReward.Call) (ok : d.ok) (start : Before d.pid cfg m d.c)
    (zeroed : Blank d.pid d.c d.committed)
    (rent : SolRent m d.pid cfg d.c d.committed)
    (reward : IsReward d.committed d.pid cfg) :
    Funds d.pid cfg m d.committed := by
  have only := InitReward.nothingElseChanges d ok
  have once := (InitReward.onlyIf d ok).config
  have vaults := (InitReward.onlyIf d ok).vaults
  obtain ⟨bump, canonical, bytes⟩ := InitReward.configRecords d ok
  have new := init_record d ok bump bytes
  have books := books_init d ok start.books zeroed
  have blank : byteArrayReadU32 (d.c.acctOrEmpty d.config.key).data 0 = 0 := once.2.2.2.2
  have own : (d.c.acctOrEmpty d.config.key).owner = d.pid := once.2.2.1
  have notReward : ¬ IsReward d.c d.pid d.config.key := fun is => absurd (blank.symm.trans is.2.2.2) (by decide)
  have unchanged : ∀ k, k ≠ d.config.key → d.committed.acctOrEmpty k = d.c.acctOrEmpty k := fun k ne =>
    only.2.1 k fun h => ne (List.mem_singleton.mp h)
  have program : d.pid ≠ splTokenProgId := start.program
  -- the two token accounts are not the config
  have token (w : Pubkey) (mint : Pubkey)
      (empty : Audit.InitReward.EmptyVault (d.c.acctOrEmpty w) mint d.authority.key) :
      Held (d.committed.acctOrEmpty w) mint d.authority.key := by
    obtain ⟨live, owner, size, mint_, owned, -, delegate, state, close⟩ := empty
    have program_ : (d.c.acctOrEmpty w).owner = splTokenProgId := owner
    have other : w ≠ d.config.key := fun h => program (own.symm.trans (h ▸ program_))
    rw [unchanged w other]
    exact ⟨⟨program_, size, .inl state⟩, live, mint_, owned, delegate, close⟩
  by_cases mine : d.config.key = cfg
  case neg =>
    have notConfig : cfg ≠ d.config.key := Ne.symm mine
    have out : Outside d.pid d.c d.committed [d.config.key] := outside start.books zeroed fun k free _ =>
      .same (only.2.1 k free)
    have record := out.reward (k := cfg) fun h => notConfig (List.mem_singleton.mp h)
    have was := record.1.mp reward
    have funds := start.funds was
    obtain ⟨auth, -, heldV, heldE⟩ := funds.accounts
    have apart : ∀ k mint, Held (d.c.acctOrEmpty k) mint auth → d.committed.acctOrEmpty k = d.c.acctOrEmpty k :=
      fun k mint held => unchanged k (outside_keys held program own)
    refine funds.mono (record.2 was) (fun e isE _ _ => ?_) (.same (apart _ _ heldV)) (.same (apart _ _ heldE))
    have notConf : e ≠ d.config.key := fun h =>
      absurd (one_kind (h ▸ isE : IsEpoch d.committed d.pid d.config.key) new.1) (by decide)
    have at_ := out.epoch (k := e) fun h => notConf (List.mem_singleton.mp h)
    exact ⟨at_.1.mp isE, at_.2 (at_.1.mp isE)⟩
  subst mine
  have fields := record_fields bump (Audit.InitReward.decimals d.quoteMint.old)
    d.core.key d.dex.key d.market.key d.quoteMint.key d.quoteVault.key
    d.targetMint.key d.targetEscrow.key d.epochSlots d.minBatch d.rate d.market.before.marketId d.minRate
  have rest := record_rest bump (Audit.InitReward.decimals d.quoteMint.old)
    d.core.key d.dex.key d.market.key d.quoteMint.key d.quoteVault.key
    d.targetMint.key d.targetEscrow.key d.epochSlots d.minBatch d.rate d.market.before.marketId d.minRate
  have record : rewardAt d.committed d.config.key = Reward.Rec.Reward.readBytes ⟨(Audit.InitReward.record bump
      (Audit.InitReward.decimals d.quoteMint.old) d.core.key d.dex.key
      d.market.key d.quoteMint.key d.quoteVault.key d.targetMint.key d.targetEscrow.key d.epochSlots
      d.minBatch d.rate d.market.before.marketId d.minRate).toArray⟩ := by
    unfold rewardAt
    rw [new.2]
  rw [← record] at fields rest
  obtain ⟨-, -, -, quoteMint, quoteVault, escrow⟩ := fields
  obtain ⟨pdaBump, targetMint, active, rolled, pending⟩ := rest
  have isAuth : IsAuthority d.committed d.pid d.config.key d.authority.key := by
    unfold IsAuthority
    rw [pdaBump, LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes_eq_true_iff]
    have found : tryFindPda d.seeds (pubkeyToBytes d.pid) = some (pubkeyToBytes d.authority.key, bump) := canonical
    obtain ⟨-, -, digest, -, offCurve, -⟩ := tryFindPda_some_spec d.seeds (pubkeyToBytes d.pid) found
    refine ⟨?_, offCurve⟩
    rw [digest]
    simp [LeanSVM.Verify.DslPdaQuery.flattenSeedBytes, Audit.InitReward.Call.seeds, List.append_assoc]
  have own_ (w : Pubkey) (mint : Pubkey)
      (empty : Audit.InitReward.EmptyVault (d.c.acctOrEmpty w) mint d.authority.key) :
      d.committed.acctOrEmpty w = d.c.acctOrEmpty w :=
    unchanged w fun h => program (own.symm.trans (h ▸ empty.2.1))
  -- no epoch of this reward exists yet
  have noEpoch (e : Pubkey) (isE : IsEpoch d.committed d.pid e) (ofCfg : (epochAt d.committed e).cfg = d.config.key) :
      False := by
    have notConf : e ≠ d.config.key := fun h =>
      absurd (one_kind (h ▸ isE : IsEpoch d.committed d.pid d.config.key) new.1) (by decide)
    have same : d.committed.acctOrEmpty e = d.c.acctOrEmpty e := unchanged e notConf
    have was : IsEpoch d.c d.pid e := by
      unfold IsEpoch at isE ⊢
      rwa [same] at isE
    have at_ : epochAt d.committed e = epochAt d.c e := by
      unfold epochAt
      rw [same]
    have home := start.books.reward e was
    rw [← at_, ofCfg] at home
    exact notReward home
  refine ⟨⟨d.authority.key, isAuth, ?_, ?_⟩, ?_, ?_, ?_, fun e isE ofCfg _ => (noEpoch e isE ofCfg).elim,
    fun wrapped => (rent reward wrapped).2 notReward, fun e isE ofCfg _ _ => (noEpoch e isE ofCfg).elim⟩
  · rw [quoteVault, quoteMint]
    exact token _ _ vaults.2.2.1
  · rw [escrow, targetMint]
    exact token _ _ vaults.2.2.2.1
  · rw [quoteVault]
    exact (congrArg ChainAcct.splIsNative (own_ _ _ vaults.2.2.1)).trans vaults.2.2.2.2.1
  · rw [escrow, targetMint]
    exact (Iff.of_eq (congrArg (fun a : ChainAcct => a.splIsNative ≠ 0) (own_ _ _ vaults.2.2.2.1))).trans
      vaults.2.2.2.2.2
  · rw [pending, rolled, active]
    exact Nat.zero_le _

/-! ### `StartEpoch` -/

theorem start_linked (d : Audit.StartEpoch.Call) (ok : d.ok) :
    RanLinked d.linked d.cpi StartEpoch.startEntry d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [Attempt.result_of_run _ run accepted]
  rw [StartEpoch.dispatch_eq (st := d.start) d.fits rfl d.opcode.1 d.opcode.2] at run
  unfold startEpochEntry at run
  have inner := (CheckedDispatch.exactly_ok (st := d.start) d.fits rfl run (by decide)).2
  rw [StartEpoch.handle_eq] at inner
  exact ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, inner,
    committed, calls.symm⟩

/-- The two records written, the core called: `c₁` is the chain at the call. -/
theorem start_called {dep : Deployment} (d : Audit.StartEpoch.Call) (ok : d.ok) (inv : Inv d.pid d.c)
    (good : CalleeKeepsTokenRule dep d.c.rent d.cpi) : ∃ c₁ writes, Wrote d.c c₁ d.pid writes ∧
      (∀ p ∈ writes, p.1 = d.config.key ∨ p.1 = d.epoch.key) ∧
      ((∀ k, d.committed.acctOrEmpty k = c₁.acctOrEmpty k) ∨
        ∃ made, d.calls = [made] ∧ TokensRuled dep made c₁ d.committed) := by
  have allowed := StartEpoch.onlyIf.1 d ok
  have claims := StartEpoch.claimsWhatAccrued d ok
  have other : d.core.key ≠ d.pid := by
    rw [allowed.accounts.1]
    exact ((inv d.config.key).2 ⟨allowed.config.1.2.1, allowed.config.1.2.2⟩).core
  obtain ⟨x, a, b, r⟩ := StartEpoch.ran d ok
  obtain ⟨count, v, new, -, -, kept⟩ := Handler.ran_signed_tokens (d := dep) (fun _ => StartEpoch.startChecks)
    (fun _ => StartEpoch.start_safe _) (fun _ => StartEpoch.start_bounded _) StartEpoch.claim_sized
    (unsigned := fun _ _ _ => rfl) d.fits (start_linked d ok) good
  have inputs := r.isInputs count
  have slot : x.key claimCall.progSlot = d.core.key := r.named.core
  have builtin : ∀ made ∈ d.calls, ∃ op, made.data.head? = some op ∧ op ∉ modelledTokenOps ∧
      op.toUInt32 ∉ modelledSystemOps := fun made member => by
    split at claims
    · rw [claims] at member
      exact nomatch member
    obtain ⟨only, calls, -, -, data⟩ := claims
    rw [calls, List.mem_singleton] at member
    subst member
    exact ⟨IxOp.claimReward, by rw [data]; rfl, by decide, by decide⟩
  obtain ⟨c₁, wrote, done⟩ := kept (inputs ▸ slot.symm ▸ other) (fun _ => builtin)
  rw [← inputs] at wrote
  refine ⟨c₁, _, wrote, fun p member => ?_, done.imp And.right id⟩
  obtain ⟨i, rfl⟩ := (List.mem_ofFn ..).mp member
  match i with
  | 0 => exact .inl r.named.config
  | 1 => exact .inr r.named.epoch

/-- What a call for another reward does to an account that this reward's address holds: the callee gets the other
reward's signature, and nobody can give it this one's. -/
theorem start_call {dep : Deployment} {m : Nat} (d : Audit.StartEpoch.Call) (ok : d.ok) (inv : Inv d.pid d.c)
    (program : d.pid ≠ splTokenProgId) (good : CalleeKeepsTokenRule dep d.c.rent d.cpi) {auth mint : Pubkey}
    (notTheirs : d.authority.key ≠ auth) (external : ExternalCannotSign dep.isOffCurve dep.isProgPda dep.userSigns auth)
    (pda : dep.isOffCurve auth ∧ dep.isProgPda auth)
    (ours : auth ≠ systemProgId ∧ auth ≠ incineratorId) (noMultisig : ¬ MultisigShaped (d.c.acctOrEmpty auth))
    {k : Pubkey} (held : Held (d.c.acctOrEmpty k) mint auth) :
    (((d.c.acctOrEmpty k).splIsNative ≠ 0 → rentExemptMinBalance d.c.rent 165 ≤ m) →
      Grows m (d.c.acctOrEmpty k) (d.committed.acctOrEmpty k)) ∧
    (NobodyCanFreeze (d.c.acctOrEmpty mint) →
      (d.committed.acctOrEmpty k).splState = (d.c.acctOrEmpty k).splState) := by
  have allowed := StartEpoch.onlyIf.1 d ok
  have claims := StartEpoch.claimsWhatAccrued d ok
  obtain ⟨c₁, writes, wrote, named, done⟩ := start_called d ok inv good
  have records (k : Pubkey) (notConfig : k ≠ d.config.key) (notEpoch : k ≠ d.epoch.key) :
      c₁.acctOrEmpty k = d.c.acctOrEmpty k := by
    refine wrote.others k fun listed => ?_
    obtain ⟨p, member, rfl⟩ := List.mem_map.mp listed
    exact (named p member).elim notConfig notEpoch
  have free := records k (outside_keys held program allowed.config.1.2.1) (outside_keys held program allowed.blank.2.1)
  rcases done with same | ⟨made, calls, ⟨⟨signers, signs, rules⟩, -⟩⟩
  · rw [(same k).trans free]
    exact ⟨fun _ => .same rfl, fun _ => rfl⟩
  have rule := (rules k).account (free ▸ held.token)
  rw [free] at rule
  have rentSame : c₁.rent = d.c.rent := congrArg (·.2.2) wrote.sysvars
  rw [rentSame] at rule
  suffices unsigned : ¬ Authorizes c₁.acctOrEmpty signers (d.c.acctOrEmpty k).splOwner by
    refine ⟨fun low mint' _ held' => Grows.rule rule unsigned (held.owner.symm ▸ ours) low mint' _ held', fun none_ =>
      state_of_rule rule unsigned (held.owner.symm ▸ ours) held.noDelegate held.noClose ?_⟩
    rw [held.mint_, records mint (fun h => ?_) fun h => ?_]
    · exact none_
    · subst h
      exact program (allowed.config.1.2.1.symm.trans none_.1)
    · subst h
      exact program (allowed.blank.2.1.symm.trans none_.1)
  intro authorized
  rw [held.owner] at authorized
  rcases authorized with listed | multisig
  rotate_left
  · -- the handler writes only its config and epoch, which keep their sizes, and neither is a multisig's size
    refine noMultisig ?_
    have shaped := multisig
    have shape : (c₁.acctOrEmpty auth).owner = (d.c.acctOrEmpty auth).owner ∧
        (c₁.acctOrEmpty auth).data.size = (d.c.acctOrEmpty auth).data.size := by
      by_cases written : ∃ p ∈ writes, p.1 = auth
      rotate_left
      · have same : c₁.acctOrEmpty auth = d.c.acctOrEmpty auth := wrote.others auth fun listed => by
          obtain ⟨p, member, is⟩ := List.mem_map.mp listed
          exact written ⟨p, member, is⟩
        rw [same]
        exact ⟨rfl, rfl⟩
      obtain ⟨p, member, is⟩ := written
      have there : (d.c.acctOrEmpty auth).data.size ≠ 0 := by
        rcases named p member with h | h
        · rw [← is, h, show (d.c.acctOrEmpty d.config.key).data.size = _ from allowed.config.1.2.2.1]
          decide
        · rw [← is, h, show (d.c.acctOrEmpty d.epoch.key).data.size = _ from allowed.blank.2.2.1]
          decide
      cases get : d.c.accts auth with
      | none => exact absurd (by simp only [Chain.acctOrEmpty, get]; rfl) there
      | some a =>
        have after := wrote.written p member a (is ▸ get)
        rw [is] at after
        simp only [Chain.acctOrEmpty, get, after]
        exact ⟨trivial, (HandlerContract.Contract.metadata (HandlerContract.Contract.words Pubkey.zero p.2)
          (fun _ => a) Pubkey.zero).2.2.2⟩
    unfold MultisigShaped at shaped ⊢
    rwa [shape.1, shape.2] at shaped
  rcases signs _ listed with ⟨w, signer⟩ | can | ⟨-, notPda⟩
  · split at claims
    · rw [claims] at calls
      exact nomatch calls
    obtain ⟨only, calls_, -, accounts, -⟩ := claims
    rw [calls_] at calls
    obtain ⟨rfl, -⟩ := List.cons.inj calls
    rw [accounts] at signer
    obtain ⟨a, inList, same⟩ := List.mem_map.mp signer
    have key : a.1 = _ := pubkeyToBytes_injective (congrArg Prod.fst same)
    have flag : a.2.2 = true := congrArg (·.2.2) same
    simp only [Audit.StartEpoch.Call.coreAccounts, List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Bool.false_ne_true flag
      | exact notTheirs key
  · exact can external
  · exact notPda pda

theorem start_money {dep : Deployment} (d : Audit.StartEpoch.Call) (ok : d.ok) (start : Before d.pid cfg m d.c)
    (inv : Inv d.pid d.c) (zeroed : Blank d.pid d.c d.committed)
    (deployed : d.config.key = cfg → Audit.StartEpoch.CoreIsDeployed d) (good : CalleeKeepsTokenRule dep d.c.rent d.cpi)
    (external : ∀ auth, IsAuthority d.c d.pid cfg auth →
      ExternalCannotSign dep.isOffCurve dep.isProgPda dep.userSigns auth ∧
        dep.isOffCurve auth ∧ dep.isProgPda auth)
    (alone : AuthorityAlone d.c d.pid cfg) (rent : SolRent m d.pid cfg d.c d.committed)
    (reward : IsReward d.committed d.pid cfg) : Funds d.pid cfg m d.committed := by
  have allowed := StartEpoch.onlyIf.1 d ok
  have changes := StartEpoch.nothingElseChanges d ok
  have opened := StartEpoch.opensTheNextEpoch d ok
  have conserved := StartEpoch.potIsConserved d ok
  have configNow : d.committed.acctOrEmpty d.config.key = d.config.new := (d.after_survivor ok changes.2.2.1.1).symm
  have epochNow : d.committed.acctOrEmpty d.epoch.key = d.epoch.new := (d.after_survivor ok opened.2.1).symm
  have epochNew : IsEpoch d.committed d.pid d.epoch.key := by
    unfold IsEpoch
    rw [epochNow]
    exact opened.2
  have epochAfter : epochAt d.committed d.epoch.key = d.epoch.after := by
    unfold epochAt
    rw [epochNow]
    rfl
  have out : Outside d.pid d.c d.committed [d.config.key, d.epoch.key] :=
    outside start.books zeroed fun k free own => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
      exact start_rest d ok inv k own free.1 free.2
  have free : ∀ k, k ≠ d.config.key → k ≠ d.epoch.key → k ∉ [d.config.key, d.epoch.key] := fun k a b => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b⟩
  have notEpoch : cfg ≠ d.epoch.key := fun same =>
    absurd (one_kind (same ▸ reward : IsReward d.committed d.pid d.epoch.key) epochNew) (by decide)
  have was : IsReward d.c d.pid cfg := by
    by_cases isConfig : cfg = d.config.key
    · exact isConfig ▸ allowed.config.1
    exact (out.reward (free cfg isConfig notEpoch)).1.mp reward
  have funds := start.funds was
  obtain ⟨auth, isAuth, heldV, heldE⟩ := funds.accounts
  by_cases mine : d.config.key = cfg
  case neg =>
    have notConfig : cfg ≠ d.config.key := Ne.symm mine
    have record := out.reward (free cfg notConfig notEpoch)
    have notTheirs : d.authority.key ≠ auth := fun same =>
      mine (start.alone was _ _ allowed.config.1 (same ▸ allowed.authority) isAuth)
    obtain ⟨notSystem, notIncinerator, noMultisig⟩ := alone was auth isAuth
    have low : rewardAt d.committed cfg = rewardAt d.c cfg → (rewardAt d.c cfg).targetMint =
        Audit.InitReward.wrappedSol → rentExemptMinBalance d.c.rent 165 ≤ m := fun same wrapped =>
      (rent reward (same ▸ wrapped)).1 was
    refine funds.mono (record.2 was) (fun e isE ofCfg _ => ?_)
      ((start_call d ok inv start.program good notTheirs (external _ isAuth).1 (external _ isAuth).2
        ⟨notSystem, notIncinerator⟩ noMultisig heldV).1 fun native => absurd funds.vaultPlain native)
      ((start_call d ok inv start.program good notTheirs (external _ isAuth).1 (external _ isAuth).2
        ⟨notSystem, notIncinerator⟩ noMultisig heldE).1 fun native => low (record.2 was) (funds.escrowKind.mp native))
    by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      rw [epochAfter, opened.1] at ofCfg
      exact absurd ofCfg mine
    have notConf : e ≠ d.config.key := fun h => by
      have is : IsRecord (d.committed.acctOrEmpty d.config.key) d.pid Rec.Reward.size Rec.Reward.marker := by
        rw [configNow]
        exact changes.2.2.1
      exact absurd (one_kind (h ▸ isE : IsEpoch d.committed d.pid d.config.key) is) (by decide)
    have at_ := out.epoch (free e notConf isEpoch)
    exact ⟨at_.1.mp isE, at_.2 (at_.1.mp isE)⟩
  subst mine
  have sound := start.sound was
  have after : rewardAt d.committed d.config.key = d.config.after := by
    unfold rewardAt
    rw [configNow]
    rfl
  have before : rewardAt d.c d.config.key = d.config.before := rfl
  rw [before] at sound
  have accounts := allowed.accounts
  have vaultIs : (rewardAt d.c d.config.key).quoteVault = d.quoteVault.key := accounts.2.2.2.2.1.symm
  -- the escrow is not one of the accounts that change
  have escrowKept : d.committed.acctOrEmpty (rewardAt d.c d.config.key).targetEscrow =
      d.c.acctOrEmpty (rewardAt d.c d.config.key).targetEscrow := by
    refine changes.2.2.2.2 _ fun listed => ?_
    rcases List.mem_append.mp listed with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact outside_keys heldE start.program allowed.config.1.2.1 h
      · exact outside_keys heldE start.program allowed.blank.2.1 h
    split at h
    · exact nomatch h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · exact sound.market (h.trans accounts.2.2.1)
    · exact allowed.notEscrow h.symm
    · exact sound.quoteVault (h.trans accounts.2.2.2.2.1)
  have vault : Held (d.committed.acctOrEmpty (rewardAt d.c d.config.key).quoteVault)
        (rewardAt d.c d.config.key).quoteMint auth ∧
      (d.c.acctOrEmpty (rewardAt d.c d.config.key).quoteVault).splAmount.toNat + d.claim.toNat ≤
        (d.committed.acctOrEmpty (rewardAt d.c d.config.key).quoteVault).splAmount.toNat ∧
      (d.committed.acctOrEmpty (rewardAt d.c d.config.key).quoteVault).splIsNative = 0 := by
    have plain := funds.vaultPlain
    by_cases none : d.claim = 0
    · have same : d.committed.acctOrEmpty (rewardAt d.c d.config.key).quoteVault =
          d.c.acctOrEmpty (rewardAt d.c d.config.key).quoteVault := by
        refine changes.2.2.2.2 _ fun listed => ?_
        rw [ite_eq_left none, List.append_nil] at listed
        simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
        rcases listed with h | h
        · exact outside_keys heldV start.program allowed.config.1.2.1 h
        · exact outside_keys heldV start.program allowed.blank.2.1 h
      rw [same, none]
      exact ⟨heldV, Nat.le_refl _, plain⟩
    have arrives := StartEpoch.claimArrives d ok none (deployed rfl)
    rw [vaultIs] at heldV plain ⊢
    have lives : (d.committed.acctOrEmpty d.quoteVault.key).lamports ≠ 0 := fun zero =>
      heldV.live ((arrives.1.2.2.1 plain).symm.trans zero)
    have kept := heldV.balance arrives.1 lives
    exact ⟨kept.1, Nat.le_of_eq arrives.2.symm, kept.2.trans plain⟩
  have activeZero : d.config.before.activeQuote = 0 := allowed.config.2
  have targetSame : (rewardAt d.committed d.config.key).targetMint = (rewardAt d.c d.config.key).targetMint ∧
      (rewardAt d.committed d.config.key).targetEscrow = (rewardAt d.c d.config.key).targetEscrow := by
    rw [after, changes.1]
    exact ⟨rfl, rfl⟩
  have old (e : Pubkey) (isE : IsEpoch d.committed d.pid e) (notNew : e ≠ d.epoch.key)
      (ofCfg : (epochAt d.committed e).cfg = d.config.key) (open_ : (epochAt d.committed e).settled = 0) : False := by
    have notConf : e ≠ d.config.key := fun h => by
      have is : IsRecord (d.committed.acctOrEmpty d.config.key) d.pid Rec.Reward.size Rec.Reward.marker := by
        rw [configNow]
        exact changes.2.2.1
      exact absurd (one_kind (h ▸ isE : IsEpoch d.committed d.pid d.config.key) is) (by decide)
    have at_ := out.epoch (free e notConf notNew)
    have before_ := at_.1.mp isE
    rw [at_.2 before_] at ofCfg open_
    have running := (start.books.running e before_ open_).2.1
    rw [ofCfg, before] at running
    exact running activeZero
  refine ⟨⟨auth, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun e isE ofCfg open_ => ?_, fun wrapped => ?_,
    fun e isE ofCfg open_ wrapped => ?_⟩
  · unfold IsAuthority at isAuth ⊢
    rw [after, changes.1]
    exact isAuth
  · rw [after, changes.1]
    exact vault.1
  · rw [after, changes.1]
    change Held (d.committed.acctOrEmpty (rewardAt d.c d.config.key).targetEscrow)
      (rewardAt d.c d.config.key).targetMint auth
    rw [escrowKept]
    exact heldE
  · rw [after, changes.1]
    exact vault.2.2
  · rw [targetSame.1, targetSame.2, escrowKept]
    exact funds.escrowKind
  · have owed := funds.owed
    have more := vault.2.1
    unfold vaultHolds at owed ⊢
    have vaultSame : (rewardAt d.committed d.config.key).quoteVault = (rewardAt d.c d.config.key).quoteVault := by
      rw [after, changes.1]
      rfl
    have pending : d.config.after.pendingClaims = d.config.before.pendingClaims := by
      rw [changes.1]
    rw [vaultSame, after, pending, conserved.1]
    rw [before] at owed more ⊢
    have total : d.total = d.config.before.rollover.toNat + d.claim.toNat := rfl
    have split := conserved.2
    rw [activeZero] at owed
    change _ + _ + 0 ≤ _ at owed
    omega
  · by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      rw [epochAfter, opened.1, after, conserved.1]
      refine ⟨Nat.zero_le _, ?_⟩
      change (UInt64.ofNat d.pot).toNat ≤ _
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_le ..
    exact (old e isE isEpoch ofCfg open_).elim
  · rw [targetSame.1] at wrapped
    rw [targetSame.2, escrowKept]
    exact funds.backing wrapped
  · by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      rw [targetSame.1] at wrapped
      rw [epochAfter, opened.1, targetSame.2, escrowKept]
      change 0 < _ ∧ 0 + m ≤ _
      rw [Nat.zero_add]
      exact ⟨Nat.pos_of_ne_zero fun zero => heldE.live (UInt64.toNat_inj.mp zero), funds.backing wrapped⟩
    exact (old e isE isEpoch ofCfg open_).elim

end Percolator.Reward.Proofs.History
