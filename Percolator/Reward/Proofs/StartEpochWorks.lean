import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.MemBytesCore
import LeanSVM.Verify.TransactionHandlerSignedWorks
import Percolator.Reward.Proofs.StartEpochPromises
import Percolator.Reward.Proofs.StartEpochAllowed

/-!
# Percolator.Reward.Proofs.StartEpochWorks

Op 1 `StartEpoch`: it succeeds exactly when it is allowed, given what the runtime grants and the core program accepts.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.StartEpoch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open scoped LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.StartEpoch
open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff)

theorem works : Works := by
  intro d A grants core
  have count : 10 ≤ d.metas.length := d.enough
  let x := Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 10 count) 10
  have saw : Saw x d.c d.metas d.sg d.ix d.pid := by
    have s := Saw.of_inputs (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have keys : (d.metas.take 10).map TxAccMeta.key = List.ofFn x.key := saw.keys
  have named : Keys d x :=
    ⟨(d.key_eq saw Start.config).symm, (d.key_eq saw Start.epoch).symm, (d.key_eq saw Start.dex).symm,
      (d.key_eq saw Start.market).symm, (d.key_eq saw Start.authority).symm, (d.key_eq saw Start.quoteMint).symm,
      (d.key_eq saw Start.dexVault).symm, (d.key_eq saw Start.quoteVault).symm, (d.key_eq saw Start.token).symm,
      (d.key_eq saw Start.core).symm⟩
  have unique : ((d.metas.take 10).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq A.count)]
    exact A.distinct
  have injective : Function.Injective x.key := by
    have nodup : (List.ofFn x.key).Nodup := keys ▸ unique
    have apart := List.pairwise_iff_getElem.mp nodup
    intro i j same
    rcases Nat.lt_trichotomy i.val j.val with less | equal | more
    · exact (apart i.val j.val (by simp) (by simp) less (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same)).elim
    · exact Fin.ext equal
    · exact (apart j.val i.val (by simp) (by simp) more (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same.symm)).elim
  have aConfig : x.acct Start.config = d.c.acctOrEmpty d.config.key := by rw [saw.acct, named.config]
  have aEpoch : x.acct Start.epoch = d.c.acctOrEmpty d.epoch.key := by rw [saw.acct, named.epoch]
  have aVault : x.acct Start.quoteVault = d.c.acctOrEmpty d.quoteVault.key := by rw [saw.acct, named.quoteVault]
  have exactly : ∀ (i : Fin 10) (w : UInt64), (x.acct i).data.size = w.toNat → UInt64.ofNat (x.acct i).data.size = w :=
    fun i w h => by rw [h, UInt64.ofNat_toNat]
  have configSize : UInt64.ofNat (x.acct Start.config).data.size = Rec.Reward.size :=
    exactly _ _ (by rw [aConfig]; exact A.config.1.2.2.1)
  have epochSize : UInt64.ofNat (x.acct Start.epoch).data.size = Rec.Epoch.size :=
    exactly _ _ (by rw [aEpoch]; exact A.blank.2.2.1)
  have writable : ∀ i : Fin 10, x.key i ∈ [d.config.key, d.epoch.key, d.quoteVault.key] → x.writable i = true :=
    fun i listed => (saw.writable i).trans (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with h | h | h
      · rw [h]
        exact A.writable.1
      · rw [h]
        exact A.writable.2.1
      · rw [h]
        exact A.writable.2.2)
  have sat : ∀ q ∈ (startChecks d.c.slot).specs, q.2.Sat x q.1 := by
    refine List.forall_mem_cons.2 ⟨
      { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        writable := fun _ => writable _ (named.config ▸ List.mem_cons_self ..)
        owner := by
          change (x.acct Start.config).owner = x.pid
          rw [aConfig, saw.program]
          exact A.config.1.2.1
        minSize := fun _ => by
          change Rec.Reward.size ≤ UInt64.ofNat (x.acct Start.config).data.size
          rw [configSize]
          exact UInt64.le_refl _
        tag := fun _ _ h => by
          cases h
          rw [aConfig]
          exact A.config.1.2.2.2
        lamports := fun _ => by
          rw [aConfig]
          exact A.config.1.1
        exactSize := fun _ h => by
          cases h
          exact configSize },
      List.forall_mem_cons.2 ⟨
      { signer := fun _ => (saw.signer _).trans (decide_eq_true (named.epoch ▸ A.signed)),
        magic := fun _ _ h => (nomatch h)
        writable := fun _ => writable _ (named.epoch ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        owner := by
          change (x.acct Start.epoch).owner = x.pid
          rw [aEpoch, saw.program]
          exact A.blank.2.1
        minSize := fun _ => by
          change Rec.Epoch.size ≤ UInt64.ofNat (x.acct Start.epoch).data.size
          rw [epochSize]
          exact UInt64.le_refl _
        tag := fun _ _ h => by
          cases h
          rw [aEpoch]
          exact A.blank.2.2.2
        lamports := fun _ => by
          rw [aEpoch]
          exact A.blank.1
        exactSize := fun _ h => by
          cases h
          exact epochSize },
      List.forall_mem_cons.2 ⟨
      { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h), tag := fun _ _ h => (nomatch h)
        writable := fun _ => writable _ (named.quoteVault ▸
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        owner := by
          change (x.acct Start.quoteVault).owner = x.key Start.token
          rw [aVault, named.token, A.accounts.2.2.2.2.2]
          exact A.vault.2.1
        minSize := fun _ => by
          change 165 ≤ UInt64.ofNat (x.acct Start.quoteVault).data.size
          have small : (x.acct Start.quoteVault).data.size < 2 ^ 64 := by
            rw [aVault, ← named.quoteVault]
            exact d.key_eq saw Start.quoteVault ▸ d.small Start.quoteVault
          rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' small, aVault]
          exact A.vault.2.2.1
        lamports := fun _ => by
          rw [aVault]
          exact A.vault.1
        exactSize := fun _ h => (nomatch h) },
      fun _ none => (nomatch none)⟩⟩⟩
  have hRead : startRead.eval x = .ok (readOf d) := read_ok A saw named
  obtain ⟨b, hComp⟩ := plan_ok A
  have address : (startAuthority.storedBump Start.config Rec.Reward.pdaBumpOff).matchesPda x = true := by
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, ?_⟩
    · rw [aConfig, saw.program]
      exact A.config.1.2.1
    · have held := A.authority
      rw [← named.config, ← named.authority, ← saw.program] at held
      have data : d.config.before.pdaBump =
          byteArrayRead (x.acct Start.config).data Rec.Reward.pdaBumpOff.toNat := by
        rw [aConfig]
        rfl
      rw [data] at held
      exact held
  have bounded : (startAuthority.storedBump Start.config Rec.Reward.pdaBumpOff).bounded x := by
    have size : Rec.Reward.pdaBumpOff.toNat + 1 ≤ (UInt64.ofNat (x.acct Start.config).data.size).toNat := by
      rw [configSize]
      decide
    change (startAuthority.withBump (.field Start.config Rec.Reward.pdaBumpOff)).bounded x
    exact ⟨⟨trivial, trivial, trivial, trivial, size⟩, trivial⟩
  have inside : claimCall.target.fits x := by
    change Rec.Reward.percProgOff.toNat + 32 ≤ (UInt64.ofNat (x.acct Start.config).data.size).toNat
    rw [configSize]
    decide
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handlers.dispatch, isOffCurve := fun _ => False, isProgPda := fun _ => False
      userSigns := fun _ => True, pdaSigns := fun _ => False }
  have routed : dep.entrypoint ACC_MEM_LO
        (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns) =
      startEntry ACC_MEM_LO (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns) := by
    have same : (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns).mem =
      (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
    change Handlers.dispatch ACC_MEM_LO _ = _
    rw [dispatch_eq d.fits same d.opcode.1 d.opcode.2]
    change CheckedDispatch.exactly Start.count handleStartEpoch Err.invalidArgument ACC_MEM_LO _ = _
    rw [CheckedDispatch.exactly_run (pid := d.pid) d.fits same, ite_eq_right (by simp [A.count, Start.count]),
      ite_eq_right (by simp [A.count, Start.count]), handle_eq]
  have paid : (readOf d).claim = d.claim := rfl
  have program : x.key claimCall.progSlot = d.core.key := named.core
  have target : claimCall.target.eval x = d.core.key := by
    change byteArrayReadPubkey (x.acct Start.config).data Rec.Reward.percProgOff.toNat = d.core.key
    rw [aConfig]
    exact A.accounts.1.symm
  have when_ : ((readOf d).claim != 0) = true → d.claim ≠ 0 := fun h => bne_iff_ne.mp h
  obtain ⟨_, _, _, _, _, post, success, -, -, synced, -⟩ :=
    Handler.works_signed (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) startChecks (call := claimCall)
      (when_ := fun a _ _ => a.claim != 0) (dupErr := PErr.aliasedAccounts) (start_safe _) (start_bounded _)
      claim_sized dep (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy d.unlinked routed
      (fun _ _ => Or.inl ⟨trivial, id⟩) d.fits count unique
      (by
        change 1 ≤ d.ix.size
        exact d.opcode.1)
      (v := readOf d) (new := b) bounded address sat
      (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq
        exact fun same => absurd (injective same) (by decide)) hRead hComp
      (fun yes => by
        refine
          { program := program.trans target.symm
            different := ?_
            writable := fun e listed flag => ?_
            signed := fun e listed flag => ?_ }
        · change ([Start.dex, Start.market, Start.authority, Start.quoteVault, Start.quoteMint, Start.dexVault,
            Start.token].map x.key).Nodup
          refine List.pairwise_map.mpr (List.Pairwise.imp
            (fun {a b : Fin 10} (ne : a ≠ b) same => ne (injective same)) ?_)
          decide
        · have granted : ∀ i : Fin 10, x.key i ∈ [d.market.key, d.dexVault.key, d.quoteVault.key] →
              x.writable i = true ∧ (x.acct i).executable = false := fun i listed => by
            obtain ⟨mw, vw, qw, me, ve, qe⟩ := grants (when_ yes)
            have both : metaIsWritable d.metas (x.key i) = true ∧ (d.c.acctOrEmpty (x.key i)).executable = false := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
              rcases listed with h | h | h
              · rw [h]
                exact ⟨mw, me⟩
              · rw [h]
                exact ⟨vw, ve⟩
              · rw [h]
                exact ⟨qw, qe⟩
            obtain ⟨w, ex⟩ := both
            exact ⟨(saw.writable i).trans w, by rw [saw.acct]; exact ex⟩
          change e ∈ [(Start.dex, false, false), (Start.market, true, false), (Start.authority, false, true),
            (Start.quoteVault, true, false), (Start.quoteMint, false, false), (Start.dexVault, true, false),
            (Start.token, false, false)] at listed
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
          rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · cases flag
          · exact granted _ (named.market ▸ by simp)
          · cases flag
          · exact granted _ (named.quoteVault ▸ by simp)
          · cases flag
          · exact granted _ (named.dexVault ▸ by simp)
          · cases flag
        · change e ∈ [(Start.dex, false, false), (Start.market, true, false), (Start.authority, false, true),
            (Start.quoteVault, true, false), (Start.quoteMint, false, false), (Start.dexVault, true, false),
            (Start.token, false, false)] at listed
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
          rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first
            | (cases flag; done)
            | exact List.mem_cons_self ..)
      (fun yes c₁ wrote => by
        have held := core (when_ yes) c₁ ⟨wrote.sysvars, fun k notConfig notEpoch => wrote.others k (by
          change k ∉ [x.key Start.config, x.key Start.epoch]
          rw [named.config, named.epoch]
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨notConfig, notEpoch⟩)⟩
        have data : (claimCall.data (readOf d) d.c.slot b).toBytes = IxOp.claimReward :: u64ToLeBytes d.claim := rfl
        have accounts : Handler.calledWith x claimCall (readOf d) d.c.slot b =
            [(d.dex.key, false, false), (d.market.key, true, false), (d.authority.key, false, true),
              (d.quoteVault.key, true, false), (d.quoteMint.key, false, false), (d.dexVault.key, true, false),
              (d.token.key, false, false)] := by
          rw [← named.dex, ← named.market, ← named.authority, ← named.quoteMint, ← named.dexVault,
            ← named.quoteVault, ← named.token]
          rfl
        rw [target, data, accounts]
        exact held)
      (inside := inside)
  have run := routed.trans success
  exact ⟨post, run, synced.endAccepted⟩

/-- The config and the new epoch keep their lamports, so the end of the transaction leaves them as the instruction
    did. -/
private theorem survive (d : Call) (ok : d.ok) :
    d.after.acctOrEmpty d.config.key = d.committed.acctOrEmpty d.config.key ∧
    d.after.acctOrEmpty d.epoch.key = d.committed.acctOrEmpty d.epoch.key := by
  have A := allowed d ok
  obtain ⟨_, config, epoch, _⟩ := framed d ok
  refine ⟨d.after_acct ok (.inl ?_), d.after_acct ok (.inl ?_)⟩
  · rw [config]
    exact A.config.1.1
  · rw [epoch]
    exact A.blank.1

theorem potIsConserved : PotIsConserved := by
  intro d ok
  have held : d.config.after = Rec.Reward.readBytes (d.cfgData d.committed) :=
    congrArg (fun a : ChainAcct => Rec.Reward.readBytes a.data) (survive d ok).1
  have pot := potChecked d ok
  rw [held]
  exact ⟨pot.2.2.2.1, pot.2.2.2.2⟩

private theorem only_config (d : Call) (ok : d.ok) :
    Rec.Reward.readBytes (d.cfgData d.committed) = { d.config.before with
      activeEpochAcc := d.epoch.key, activeEpochId := d.config.before.activeEpochId + 1,
      activeQuote := (Rec.Reward.readBytes (d.cfgData d.committed)).activeQuote,
      rollover := (Rec.Reward.readBytes (d.cfgData d.committed)).rollover } := by
  have written := epochWritten d ok
  obtain ⟨_, _, _, _, number, _, _, _, _, _, _, _, named, current⟩ := written
  have h := (framed d ok).1
  have outside : ∀ {j : Nat}, j < 232 ∨ (264 ≤ j ∧ j < 288) ∨ 312 ≤ j → ¬ cfgBytes j := fun {j} out => by
    have bounds : Rec.Reward.activeEpochAccOff.toNat = 232 ∧ Rec.Reward.activeEpochIdOff.toNat = 288 ∧
        Rec.Reward.rolloverOff.toNat = 304 ∧ Rec.Reward.pendingClaimsOff.toNat = 312 := by decide
    simp only [cfgBytes, bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2]
    omega
  have next : byteArrayReadU64 (d.cfgData d.committed) 288 = d.config.before.activeEpochId + 1 := by
    have small := (allowed d ok).room.2
    refine UInt64.toNat_inj.mp ?_
    rw [UInt64.toNat_add]
    change (rewActiveEpochId (d.cfgData d.committed)).toNat =
      (d.config.before.activeEpochId.toNat + 1) % 2 ^ 64
    rw [current, number, Nat.mod_eq_of_lt small]
    rfl
  unfold Rec.Reward.readBytes
  rw [Rec.Reward.mk.injEq]
  refine ⟨h 4 (by unfold cfgBytes; decide),
    h 5 (by unfold cfgBytes; decide),
    MemBytes.byteArrayReadU16_congr fun i hi => h (6 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (8 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (40 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (72 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (104 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (136 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (168 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (200 + i) (outside (by omega)),
    ?_,
    MemBytes.byteArrayReadU64_congr fun i hi => h (264 + i) (outside (by omega)),
    MemBytes.byteArrayReadU64_congr fun i hi => h (272 + i) (outside (by omega)),
    MemBytes.byteArrayReadU64_congr fun i hi => h (280 + i) (outside (by omega)),
    ?_,
    rfl,
    rfl,
    MemBytes.byteArrayReadU64_congr fun i hi => h (312 + i) (outside (by omega)),
    MemBytes.byteArrayReadU64_congr fun i hi => h (320 + i) (outside (by omega)),
    MemBytes.byteArrayReadU64_congr fun i hi => h (328 + i) (outside (by omega))⟩
  · exact named
  · exact next

theorem opensTheNextEpoch : OpensTheNextEpoch := by
  intro d ok
  have A := allowed d ok
  obtain ⟨size, magic, zero, cfg, number, pot, virt, _, total, paid, start, ends, _, _⟩ := epochWritten d ok
  obtain ⟨_, _, held, _, keep, _⟩ := framed d ok
  have now : d.after.acctOrEmpty d.epoch.key = d.committed.acctOrEmpty d.epoch.key := (survive d ok).2
  have read : d.epoch.after = Rec.Epoch.readBytes (d.epochData d.committed) :=
    congrArg (fun a : ChainAcct => Rec.Epoch.readBytes a.data) now
  have potSmall : d.pot < 2 ^ 64 := by
    have := (potChecked d ok).2.2.2.1
    exact this ▸ UInt64.toNat_lt _
  have virtSmall : d.virtBids < 2 ^ 64 := virt ▸ UInt64.toNat_lt _
  have slot := A.room.1
  have number' := A.room.2
  refine ⟨?_, ?_⟩
  · rw [read]
    unfold Rec.Epoch.readBytes
    rw [Rec.Epoch.mk.injEq]
    refine ⟨zero 4 (by omega) (by omega), ?_, ?_, cfg, ?_, ?_, ?_, total, paid, start, ?_⟩
    · exact zero 5 (by omega) (by omega)
    · change (byteArrayRead (d.epochData d.committed) 6).toUInt16 |||
        ((byteArrayRead (d.epochData d.committed) 7).toUInt16 <<< 8) = 0
      rw [zero 6 (by omega) (by omega), zero 7 (by omega) (by omega)]
      rfl
    · refine UInt64.toNat_inj.mp ?_
      rw [UInt64.toNat_add]
      change (epEpochId (d.epochData d.committed)).toNat =
        (d.config.before.activeEpochId.toNat + 1) % 2 ^ 64
      rw [number, Nat.mod_eq_of_lt number']
      rfl
    · refine UInt64.toNat_inj.mp ?_
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt potSmall]
      exact pot
    · refine UInt64.toNat_inj.mp ?_
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt virtSmall]
      exact virt
    · refine UInt64.toNat_inj.mp ?_
      rw [UInt64.toNat_add]
      change (epEndSlot (d.epochData d.committed)).toNat =
        (d.c.slot.toNat + d.config.before.epochSlots.toNat) % 2 ^ 64
      rw [ends, Nat.mod_eq_of_lt slot]
      rfl
  · have new : d.epoch.new = d.committed.acctOrEmpty d.epoch.key := now
    rw [new]
    refine ⟨?_, ?_, size, magic⟩
    · rw [held]
      exact A.blank.1
    · rw [held]
      exact A.blank.2.1

theorem nothingElseChanges : NothingElseChanges := by
  intro d ok
  have A := allowed d ok
  obtain ⟨_, config, epoch, configSize, epochSize, rest⟩ := framed d ok
  obtain ⟨nowConfig, nowEpoch⟩ := survive d ok
  have new : d.config.new = d.committed.acctOrEmpty d.config.key := nowConfig
  have newEpoch : d.epoch.new = d.committed.acctOrEmpty d.epoch.key := nowEpoch
  have read : d.config.after = Rec.Reward.readBytes (d.cfgData d.committed) :=
    congrArg (fun a : ChainAcct => Rec.Reward.readBytes a.data) nowConfig
  refine ⟨?_, ⟨A.config.1.1, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨A.blank.1, ?_, ?_⟩, ?_⟩
  · rw [read]
    exact only_config d ok
  · rw [new]
    exact config
  · rw [new]
    exact configSize
  · rw [new, config]
    exact A.config.1.1
  · rw [new, config]
    exact A.config.1.2.1
  · rw [new]
    exact configSize.trans A.config.1.2.2.1
  · rw [new]
    refine (MemBytes.byteArrayReadU32_congr fun i hi => ?_).trans A.config.1.2.2.2
    rw [Nat.zero_add]
    exact (framed d ok).1 i (by
      have bounds : Rec.Reward.activeEpochAccOff.toNat = 232 ∧ Rec.Reward.activeEpochIdOff.toNat = 288 := by decide
      simp only [cfgBytes, bounds.1, bounds.2]
      omega)
  · rw [newEpoch]
    exact epoch
  · rw [newEpoch]
    exact epochSize
  · intro k outside
    simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at outside
    refine rest k outside.1 outside.2.1 fun claim listed => outside.2.2 ?_
    rw [ite_eq_right claim]
    exact listed

theorem all : Promises :=
  ⟨onlyIf, works, claimsWhatAccrued, potIsConserved, opensTheNextEpoch, nothingElseChanges⟩

end Percolator.Reward.Proofs.StartEpoch
