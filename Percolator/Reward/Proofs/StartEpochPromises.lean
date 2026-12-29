import Percolator.Reward.Proofs.StartEpochRun
import Percolator.Reward.Proofs.SubmitBidWrites

/-!
# Percolator.Reward.Proofs.StartEpochPromises

Op 1 `StartEpoch`: proofs of the promises in `Audit/StartEpoch.lean`.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.StartEpoch

open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff)

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.Contract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerCpiWriteback
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.StartEpoch
open Percolator.Reward.Proofs.SubmitBid (patched afterWrites_eq patched_size byte_patched_outside word_patched)

variable {d : Call} {x : Query.Inputs (Fin 10)} {a : StartRead} {b : StartPlan}

theorem Ran.data (r : Ran d x a b) (i : Fin 10) : (x.acct i).data = (d.c.acctOrEmpty (x.key i)).data :=
  congrArg ChainAcct.data (r.saw.acct i)

theorem Ran.small (r : Ran d x a b) (i : Fin 10) : (d.c.acctOrEmpty (x.key i)).data.size < 2 ^ 64 :=
  d.key_eq r.saw i ▸ d.small i

theorem Ran.configSat (r : Ran d x a b) : AccountSpec.Sat x Start.config ((startChecks 0).specs[0]'(by decide)).2 :=
  r.sat ((startChecks 0).specs[0]'(by decide)) (List.getElem_mem (by
    show _ < (startChecks 0).specs.length
    decide))

theorem Ran.epochSat (r : Ran d x a b) : AccountSpec.Sat x Start.epoch ((startChecks 0).specs[1]'(by decide)).2 :=
  r.sat ((startChecks 0).specs[1]'(by decide)) (List.getElem_mem (by
    show _ < (startChecks 0).specs.length
    decide))

theorem Ran.vaultSat (r : Ran d x a b) :
    AccountSpec.Sat x Start.quoteVault ((startChecks 0).specs[2]'(by decide)).2 :=
  r.sat ((startChecks 0).specs[2]'(by decide)) (List.getElem_mem (by
    show _ < (startChecks 0).specs.length
    decide))

theorem Ran.marketData (r : Ran d x a b) : (x.acct Start.market).data = d.marketData := by
  rw [r.data, r.named.market]
  rfl

theorem Ran.configData (r : Ran d x a b) : (x.acct Start.config).data = d.cfgData d.c := by
  rw [r.data, r.named.config]
  rfl

theorem Ran.live (r : Ran d x a b) : Live x ↔ d.live := by
  have owner : (x.acct Start.market).owner = (d.c.acctOrEmpty d.market.key).owner := by
    rw [r.saw.acct, r.named.market]
  unfold Live Call.live
  rw [owner, r.named.core, r.marketData, r.named.dex, r.named.authority, r.configData]
  exact Iff.rfl

theorem Ran.claim (r : Ran d x a b) : a.claim = d.claim := by
  unfold Call.claim
  rw [r.read.claim, r.marketData]
  by_cases live : d.live
  · rw [ite_eq_left (r.live.mpr live), ite_eq_left live]
    rfl
  · rw [ite_eq_right (fun h => live (r.live.mp h)), ite_eq_right live]

theorem Ran.over (r : Ran d x a b) : a.over = true ↔ d.over := by
  unfold Call.over
  rw [r.read.over, r.marketData, r.live]
  exact Iff.rfl

theorem Ran.total (r : Ran d x a b) : a.rollover.toNat + a.claim.toNat = d.total := by
  unfold Call.total
  rw [r.read.rollover, r.claim, r.configData]
  rfl

theorem Ran.minBatch (r : Ran d x a b) : a.minBatch = rewMinBatch (d.cfgData d.c) := by
  rw [r.read.minBatch, r.configData]

theorem Ran.rate (r : Ran d x a b) : a.rate = rewRate (d.cfgData d.c) := by
  rw [r.read.rate, r.configData]

theorem Ran.dry (r : Ran d x a b) : (a.over = true ∧ (a.rollover.toNat + a.claim.toNat < a.minBatch.toNat ∨
    a.rollover.toNat + a.claim.toNat = 1)) ↔ d.dust := by
  unfold Call.dust
  rw [r.over, r.total, r.minBatch]
  exact Iff.rfl

theorem Ran.pot (r : Ran d x a b) : b.pot.toNat = d.pot := by
  have dry := r.dry
  rw [r.total] at dry
  rw [r.priced.pot, r.total, r.rate]
  unfold Call.pot
  simp only [dry]
  rfl

theorem Ran.virtBids (r : Ran d x a b) : b.virtBids.toNat = d.virtBids := by
  have dry := r.dry
  rw [r.total] at dry
  rw [r.priced.virt, r.total, r.pot, r.rate]
  unfold Call.virtBids
  simp only [dry]
  rfl

/-- What a successful run says about the accounts it was given. -/
theorem accountsChecked (d : Call) (ok : d.ok) :
  let cfg := d.cfgData d.c
  (d.c.acctOrEmpty d.config.key).owner = d.pid ∧ cfg.size = Rec.Reward.size.toNat ∧ rewMagic cfg = MAGIC_REWARD ∧
  rewActiveQuote cfg = 0 ∧ d.epoch.key ≠ d.config.key ∧
  (d.c.acctOrEmpty d.epoch.key).owner = d.pid ∧ (d.epochData d.c).size = Rec.Epoch.size.toNat ∧
  epMagic (d.epochData d.c) = 0 ∧
  d.core.key = rewPercProg cfg ∧ d.dex.key = rewDex cfg ∧ d.market.key = rewMarket cfg ∧
  d.quoteMint.key = rewQuoteMint cfg ∧ d.quoteVault.key = rewQuoteVault cfg ∧ d.token.key = splTokenProgId ∧
  (d.c.acctOrEmpty d.quoteVault.key).owner = splTokenProgId ∧
  (d.c.acctOrEmpty d.quoteVault.key).splOwner = d.authority.key ∧ d.dexVault.key ≠ rewTargetEscrow cfg := by
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨_, _, _, owner, _⟩ := r.saw.account r.configSat rfl
  obtain ⟨_, _, _, epochOwner, _⟩ := r.saw.account r.epochSat rfl
  have cfg : (x.acct Start.config).owner = d.pid := by simpa using (r.configSat.owner).trans r.saw.program
  have epoch : (x.acct Start.epoch).owner = d.pid := by simpa using (r.epochSat.owner).trans r.saw.program
  have vault : (x.acct Start.quoteVault).owner = x.key Start.token := r.vaultSat.owner
  have size := fun (i : Fin 10) (k : Pubkey) (named : x.key i = k) (n : UInt64)
      (exact_ : UInt64.ofNat (x.acct i).data.size = n) => show (d.c.acctOrEmpty k).data.size = n.toNat by
    rw [r.data] at exact_
    rw [← named]
    exact (ofNat_eq_iff (r.small i)).mp exact_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← r.named.config, ← r.saw.acct]
    exact cfg
  · exact size _ _ r.named.config Rec.Reward.size (r.configSat.exactSize _ rfl)
  · rw [← r.configData]
    exact r.configSat.tag _ _ rfl
  · rw [← r.configData]
    exact r.read.active
  · rw [← r.named.epoch, ← r.named.config]
    exact r.apart.symm
  · rw [← r.named.epoch, ← r.saw.acct]
    exact epoch
  · exact size _ _ r.named.epoch Rec.Epoch.size (r.epochSat.exactSize _ rfl)
  · unfold Call.epochData
    rw [← r.named.epoch, ← r.data]
    exact r.epochSat.tag _ _ rfl
  · rw [← r.named.core, ← r.configData]
    exact r.read.core
  · rw [← r.named.dex, ← r.configData]
    exact r.read.dex
  · rw [← r.named.market, ← r.configData]
    exact r.read.market
  · rw [← r.named.quoteMint, ← r.configData]
    exact r.read.quoteMint
  · rw [← r.named.quoteVault, ← r.configData]
    exact r.read.quoteVault
  · rw [← r.named.token]
    exact r.read.token
  · rw [← r.named.quoteVault, ← r.saw.acct, vault]
    exact r.read.token
  · rw [← r.named.quoteVault, ← r.named.authority]
    unfold ChainAcct.splOwner
    rw [← r.data]
    exact r.read.vaultOwner
  · rw [← r.named.dexVault, ← r.configData]
    exact r.read.notEscrow

theorem claimsWhatAccrued : ClaimsWhatAccrued := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  have called := r.called
  rw [r.claim] at called
  split
  · next none =>
    simp only [none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Handler.Called] at called
    exact called
  · next some_ =>
    have some' : (d.claim != 0) = true := bne_iff_ne.mpr some_
    simp only [some', ↓reduceIte, Handler.Called] at called
    obtain ⟨made, is, shape⟩ := called
    refine ⟨made, is, ?_⟩
    have program : x.key claimCall.progSlot = d.core.key := r.named.core
    have entries : Handler.calledWith x claimCall a d.c.slot b =
        [(d.dex.key, false, false), (d.market.key, true, false), (d.authority.key, false, true),
          (d.quoteVault.key, true, false), (d.quoteMint.key, false, false), (d.dexVault.key, true, false),
          (d.token.key, false, false)] := by
      rw [← r.named.dex, ← r.named.market, ← r.named.authority, ← r.named.quoteMint, ← r.named.dexVault,
        ← r.named.quoteVault, ← r.named.token]
      rfl
    have data : (claimCall.data a d.c.slot b).toBytes = IxOp.claimReward :: u64ToLeBytes d.claim := by
      rw [← r.claim]
      rfl
    rw [program, entries, data] at shape
    exact shape

/-- Bytes of the config that `StartEpoch` may change: the current epoch, its number, its pot and the rollover. -/
def cfgBytes (i : Nat) : Prop :=
  (Rec.Reward.activeEpochAccOff.toNat ≤ i ∧ i < Rec.Reward.activeEpochAccOff.toNat + 32) ∨
  (Rec.Reward.activeEpochIdOff.toNat ≤ i ∧ i < Rec.Reward.rolloverOff.toNat + 8 ∧
    ¬ (Rec.Reward.pendingClaimsOff.toNat ≤ i ∧ i < Rec.Reward.pendingClaimsOff.toNat + 8))

def configWords (a : StartRead) (b : StartPlan) : Contract.Words :=
  [(232, a.epochKey.w0), (240, a.epochKey.w1), (248, a.epochKey.w2), (256, a.epochKey.w3), (288, b.epochId),
    (296, b.pot), (304, b.rest)]

def epochWords (a : StartRead) (slot : UInt64) (b : StartPlan) : Contract.Words :=
  [(0, MAGIC_EPOCH.toUInt64), (8, a.configKey.w0), (16, a.configKey.w1), (24, a.configKey.w2),
    (32, a.configKey.w3), (40, b.epochId), (48, b.pot), (56, b.virtBids), (64, 0), (72, 0), (80, slot),
    (88, b.endSlot)]

theorem Ran.injective (r : Ran d x a b) : Function.Injective x.key := by
  have apart := List.pairwise_iff_getElem.mp r.distinct
  intro i j same
  rcases Nat.lt_trichotomy i.val j.val with less | equal | more
  · exact (apart i.val j.val (by simp) (by simp) less (by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact same)).elim
  · exact Fin.ext equal
  · exact (apart j.val i.val (by simp) (by simp) more (by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact same.symm)).elim

/-- The keys that the call may write. -/
theorem passed_eq (x : Query.Inputs (Fin 10)) (a : StartRead) (slot : UInt64) (b : StartPlan) :
    Handler.passedTo x (if a.claim != 0 then some claimCall else none) a slot b =
      if a.claim != 0 then [x.key Start.market, x.key Start.quoteVault, x.key Start.dexVault]
      else [] := by
  split
  · rfl
  · rfl

/-- A written record of the program: the same account, with the words in its data. -/
theorem Ran.written (r : Ran d x a b) {i : Fin 10} {spec : AccountSpec (Fin 10)} (sat : spec.Sat x i)
    (program : spec.owner = .program) {words : Contract.Words}
    (listed : (x.key i, words) ∈ [(x.key Start.config, (startConfigWrites a b).words),
      (x.key Start.epoch, (startEpochWrites a d.c.slot b).words)])
    (notCalled : i ∉ [Start.market, Start.quoteVault, Start.dexVault]) :
    ∃ old, d.c.accts (x.key i) = some old ∧ d.c.acctOrEmpty (x.key i) = old ∧
      d.committed.accts (x.key i) = some { old with data := patched old.data words } := by
  obtain ⟨old, found, same, _, _⟩ := r.saw.account sat program
  have free : x.key i ∉ Handler.passedTo x (if a.claim != 0 then some claimCall else none) a d.c.slot b := by
    rw [passed_eq]
    split
    · intro listed_
      apply notCalled
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed_ ⊢
      exact listed_.imp (fun h => r.injective h) (Or.imp (fun h => r.injective h) (fun h => r.injective h))
    · exact List.not_mem_nil
  have after := r.wrote.written _ listed free old found
  rw [afterWrites_eq] at after
  exact ⟨old, found, (r.saw.acct i).symm.trans same, after⟩

theorem Ran.configAfter (r : Ran d x a b) :
    d.cfgData d.committed = patched (d.cfgData d.c) (configWords a b) ∧ (d.cfgData d.c).size = 336 := by
  have words : (startConfigWrites a b).words = configWords a b := rfl
  obtain ⟨old, _, before, after⟩ := r.written r.configSat rfl
    (by
      rw [words]
      exact List.mem_cons_self ..) (by decide)
  rw [r.named.config] at before after
  have now : d.cfgData d.committed = patched old.data (configWords a b) := by
    unfold Call.cfgData Chain.acctOrEmpty
    rw [after]
  refine ⟨by rw [now, ← before]; rfl, ?_⟩
  have exact_ := r.configSat.exactSize Rec.Reward.size rfl
  rw [r.configData] at exact_
  exact (ofNat_eq_iff (by
    rw [← r.configData, r.data]
    exact r.small Start.config)).mp exact_

theorem Ran.epochAfter (r : Ran d x a b) : ∃ old : ByteArray, old.size = 96 ∧
    d.epochData d.committed = patched old (epochWords a d.c.slot b) := by
  have words : (startEpochWrites a d.c.slot b).words = epochWords a d.c.slot b := rfl
  obtain ⟨old, _, before, after⟩ := r.written r.epochSat rfl
    (by
      rw [words]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)
  have exact_ := r.epochSat.exactSize Rec.Epoch.size rfl
  rw [r.data] at exact_
  rw [r.named.epoch] at before after exact_
  refine ⟨old.data, ?_, ?_⟩
  · rw [← before]
    exact (ofNat_eq_iff (r.named.epoch ▸ r.small Start.epoch)).mp exact_
  · unfold Call.epochData Chain.acctOrEmpty
    rw [after]

theorem config_word (data : ByteArray) (size : data.size = 336) (a : StartRead) (b : StartPlan) :
    ∀ word ∈ configWords a b, byteArrayReadU64 (patched data (configWords a b)) word.1.toNat = word.2 := by
  refine word_patched data _ ?_ fun word listed => ?_
  · simp only [configWords, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, UInt64.toNat_ofNat]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ h => h.elim, List.Pairwise.nil⟩
  · simp only [configWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [size]
      dsimp only
      decide

theorem epoch_word (data : ByteArray) (size : data.size = 96) (a : StartRead) (slot : UInt64) (b : StartPlan) :
    ∀ word ∈ epochWords a slot b,
      byteArrayReadU64 (patched data (epochWords a slot b)) word.1.toNat = word.2 := by
  refine word_patched data _ ?_ fun word listed => ?_
  · simp only [epochWords, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, UInt64.toNat_ofNat]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, fun _ h => h.elim, List.Pairwise.nil⟩
  · simp only [epochWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [size]
      dsimp only
      decide

theorem potChecked (d : Call) (ok : d.ok) :
  0 < d.total ∧ ((rewMinBatch (d.cfgData d.c)).toNat ≤ d.total ∨ d.over) ∧ 0 < d.pot ∧
  (rewActiveQuote (d.cfgData d.committed)).toNat = d.pot ∧
  (rewRollover (d.cfgData d.committed)).toNat + d.pot = d.total := by
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨after, size⟩ := r.configAfter
  have word := config_word _ size a b
  have quote : rewActiveQuote (d.cfgData d.committed) = b.pot := by
    rw [after]
    exact word (296, b.pot) (by simp [configWords])
  have roll : rewRollover (d.cfgData d.committed) = b.rest := by
    rw [after]
    exact word (304, b.rest) (by simp [configWords])
  refine ⟨r.total ▸ r.priced.enough.1, ?_, r.pot ▸ r.priced.positive, ?_, ?_⟩
  · have enough := r.priced.enough.2
    rw [r.total, r.minBatch] at enough
    exact enough.imp id r.over.mp
  · rw [quote, r.pot]
  · rw [roll, ← r.pot, r.priced.rest, r.total]

theorem epochWritten (d : Call) (ok : d.ok) :
  let e := d.epochData d.committed
  let cfg := d.cfgData d.c
  e.size = Rec.Epoch.size.toNat ∧ epMagic e = MAGIC_EPOCH ∧ (∀ i, 4 ≤ i → i < 8 → byteArrayRead e i = 0) ∧
  epCfg e = d.config.key ∧ (epEpochId e).toNat = (rewActiveEpochId cfg).toNat + 1 ∧
  (epQuotePot e).toNat = d.pot ∧ (epVirtBids e).toNat = d.virtBids ∧ d.virtBids ≤ MAX_VIRT_BIDS.toNat ∧
  epTotalBids e = 0 ∧ epQuotePaid e = 0 ∧ epStartSlot e = d.c.slot ∧
  (epEndSlot e).toNat = d.c.slot.toNat + (rewEpochSlots cfg).toNat ∧ rewActiveEpochAcc (d.cfgData d.committed) = d.epoch.key ∧ rewActiveEpochId (d.cfgData d.committed) = epEpochId e := by
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨old, size, now⟩ := r.epochAfter
  have word := epoch_word old size a d.c.slot b
  obtain ⟨cfgAfter, cfgSize⟩ := r.configAfter
  have cfgWord := config_word _ cfgSize a b
  have at_ : ∀ (off v : UInt64), (off, v) ∈ epochWords a d.c.slot b →
      byteArrayReadU64 (d.epochData d.committed) off.toNat = v := fun off v listed => by
    rw [now]
    exact word (off, v) listed
  have cfgAt : ∀ (off v : UInt64), (off, v) ∈ configWords a b →
      byteArrayReadU64 (d.cfgData d.committed) off.toNat = v := fun off v listed => by
    rw [cfgAfter]
    exact cfgWord (off, v) listed
  have id : epEpochId (d.epochData d.committed) = b.epochId := at_ 40 _ (by simp [epochWords])
  have pot : epQuotePot (d.epochData d.committed) = b.pot := at_ 48 _ (by simp [epochWords])
  have virt : epVirtBids (d.epochData d.committed) = b.virtBids := at_ 56 _ (by simp [epochWords])
  have cfgKey : a.configKey = d.config.key := r.read.configKey.trans r.named.config
  have epochKey : a.epochKey = d.epoch.key := r.read.epochKey.trans r.named.epoch
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, at_ 64 _ (by simp [epochWords]), at_ 72 _ (by simp [epochWords]),
    at_ 80 _ (by simp [epochWords]), ?_, ?_, ?_⟩
  · rw [now, patched_size]
    exact size
  · refine (byteArrayReadU32_eq_u64_toUInt32 _ _).trans ((congrArg UInt64.toUInt32
      (at_ 0 MAGIC_EPOCH.toUInt64 (List.mem_cons_self ..))).trans ?_)
    rfl
  · intro i low high
    have split : epochWords a d.c.slot b = (0, MAGIC_EPOCH.toUInt64) :: (epochWords a d.c.slot b).tail := rfl
    have zeroOff : (0 : UInt64).toNat = 0 := UInt64.toNat_zero
    have step : ∀ (data : ByteArray) (off v : UInt64) (rest : Contract.Words),
        patched data ((off, v) :: rest) = patched (patch data off.toNat (u64ToLeBytes v)) rest := fun _ _ _ _ => rfl
    rw [now, split, step, zeroOff, byte_patched_outside]
    · have zero : (u64ToLeBytes MAGIC_EPOCH.toUInt64)[i - 0]? = some 0 := by
        have : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl
        all_goals decide
      rw [patch_byte (by omega), ite_eq_left (Nat.zero_le _), zero]
      rfl
    · intro w listed
      simp only [epochWords, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        left
        dsimp only
        exact Nat.lt_of_lt_of_le high (by decide)
  · have key : byteArrayReadPubkey (d.epochData d.committed) 8 = a.configKey := by
      unfold byteArrayReadPubkey
      rw [show byteArrayReadU64 (d.epochData d.committed) 8 = a.configKey.w0 from at_ 8 _ (by simp [epochWords]),
        show byteArrayReadU64 (d.epochData d.committed) (8 + 8) = a.configKey.w1 from at_ 16 _ (by simp [epochWords]),
        show byteArrayReadU64 (d.epochData d.committed) (8 + 16) = a.configKey.w2 from at_ 24 _ (by simp [epochWords]),
        show byteArrayReadU64 (d.epochData d.committed) (8 + 24) = a.configKey.w3 from at_ 32 _ (by simp [epochWords])]
    exact key.trans cfgKey
  · rw [id, r.priced.epochId, r.read.previous, r.configData]
  · rw [pot, r.pot]
  · rw [virt, r.virtBids]
  · exact r.virtBids ▸ r.priced.virtSmall
  · rw [show epEndSlot (d.epochData d.committed) = b.endSlot from at_ 88 _ (by simp [epochWords]), r.priced.endSlot,
      r.read.slots, r.configData]
  · have key : byteArrayReadPubkey (d.cfgData d.committed) 232 = a.epochKey := by
      unfold byteArrayReadPubkey
      rw [show byteArrayReadU64 (d.cfgData d.committed) 232 = a.epochKey.w0 from cfgAt 232 _ (by simp [configWords]),
        show byteArrayReadU64 (d.cfgData d.committed) (232 + 8) = a.epochKey.w1 from
          cfgAt 240 _ (by simp [configWords]),
        show byteArrayReadU64 (d.cfgData d.committed) (232 + 16) = a.epochKey.w2 from
          cfgAt 248 _ (by simp [configWords]),
        show byteArrayReadU64 (d.cfgData d.committed) (232 + 24) = a.epochKey.w3 from
          cfgAt 256 _ (by simp [configWords])]
    exact key.trans epochKey
  · rw [id]
    exact cfgAt 288 _ (by simp [configWords])

/-- A written record keeps its lamports, owner and size. -/
theorem Ran.kept (r : Ran d x a b) {i : Fin 10} {spec : AccountSpec (Fin 10)} (sat : spec.Sat x i)
    (program : spec.owner = .program) {words : Contract.Words}
    (listed : (x.key i, words) ∈ [(x.key Start.config, (startConfigWrites a b).words),
      (x.key Start.epoch, (startEpochWrites a d.c.slot b).words)])
    (notCalled : i ∉ [Start.market, Start.quoteVault, Start.dexVault]) :
    d.committed.acctOrEmpty (x.key i) =
        { d.c.acctOrEmpty (x.key i) with data := (d.committed.acctOrEmpty (x.key i)).data } ∧
      (d.committed.acctOrEmpty (x.key i)).data.size = (d.c.acctOrEmpty (x.key i)).data.size := by
  obtain ⟨old, _, before, after⟩ := r.written sat program listed notCalled
  have now : d.committed.acctOrEmpty (x.key i) = { old with data := patched old.data words } := by
    unfold Chain.acctOrEmpty
    rw [after]
  rw [now, before]
  exact ⟨rfl, patched_size ..⟩

/-- What the run left as it was. -/
theorem framed (d : Call) (ok : d.ok) :
  (∀ i, ¬ cfgBytes i → byteArrayRead (d.cfgData d.committed) i = byteArrayRead (d.cfgData d.c) i) ∧
  d.committed.acctOrEmpty d.config.key = { d.c.acctOrEmpty d.config.key with data := d.cfgData d.committed } ∧
  d.committed.acctOrEmpty d.epoch.key = { d.c.acctOrEmpty d.epoch.key with data := d.epochData d.committed } ∧
  (d.cfgData d.committed).size = (d.cfgData d.c).size ∧ (d.epochData d.committed).size = (d.epochData d.c).size ∧
  ∀ k, k ≠ d.config.key → k ≠ d.epoch.key →
    (d.claim ≠ 0 → k ∉ [d.market.key, d.dexVault.key, d.quoteVault.key]) →
    d.committed.acctOrEmpty k = d.c.acctOrEmpty k := by
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨cfgAfter, _⟩ := r.configAfter
  have config := r.kept r.configSat rfl (List.mem_cons_self ..) (by decide)
  have epoch := r.kept r.epochSat rfl (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)
  rw [r.named.config] at config
  rw [r.named.epoch] at epoch
  refine ⟨fun i out => ?_, config.1, epoch.1, config.2, epoch.2, fun k notConfig notEpoch notCalled => ?_⟩
  · rw [cfgAfter, byte_patched_outside]
    intro w listed
    have bounds : Rec.Reward.activeEpochAccOff.toNat = 232 ∧ Rec.Reward.activeEpochIdOff.toNat = 288 ∧
        Rec.Reward.rolloverOff.toNat = 304 ∧ Rec.Reward.pendingClaimsOff.toNat = 312 := by decide
    simp only [cfgBytes, bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2] at out
    simp only [configWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only [UInt64.toNat_ofNat]
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
  · refine r.wrote.others k ?_ ?_
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, r.named.config,
        r.named.epoch]
      exact ⟨notConfig, notEpoch⟩
    · rw [passed_eq, r.claim]
      split
      · next yes =>
        rw [r.named.market, r.named.dexVault, r.named.quoteVault]
        exact fun listed => notCalled (bne_iff_ne.mp yes)
          ((List.Perm.cons _ (.swap ..)).mem_iff.mp listed)
      · exact List.not_mem_nil


end Percolator.Reward.Proofs.StartEpoch
