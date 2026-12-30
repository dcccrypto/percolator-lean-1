import LeanSVM.Verify.HandlerMeetsPda
import LeanSVM.Verify.PassedWalkAttempt
import Percolator.Incentives.Audit.Init
import Percolator.IncentivesModule
import Percolator.Incentives.Proofs.AddFirst

/-!
# Percolator.Incentives.Proofs.Init

The audit's promises of op 0: what a success had and did, and that an allowed call succeeds.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslMultiWrite

theorem initChecked_eq : initChecked = Handler.entryPda initAuthority (fun _ now => init now) := rfl

theorem init_table : entry = CheckedDispatch.dispatchRows (rows.set 0 (0, CheckedDispatch.exactly 3
    (Handler.entryPda initAuthority (fun _ now => init now)) Err.invalidArgument)) Err.invalidInstructionData := by
  rw [entry_rows]
  unfold rows initEntry
  rw [initChecked_eq]
  rfl

theorem init_safe (now : UInt64) : (init now).toUpdateN.Safe := by
  refine (init now).safe (tSpecs := fun _ => freshSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro f hf
  change f ∈ (_ :: (IncentiveConfig.set _).words) at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact show 0 + 8 ≤ 208 by decide
  · exact IncentiveConfig.set_inside _ f hf

/-- What the check of the mint says. -/
theorem mint_sat_iff (d : Init) : AccountSpec.Sat d.inputs InitAcc.mint { minSize := 82, exactSize := some 82 } ↔
    d.mint.old.data.size = 82 := by
  have small : d.mint.old.data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[InitAcc.mint.val]'(Nat.lt_of_lt_of_le (by decide) d.enough))
      (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have length : UInt64.ofNat d.mint.old.data.size = 82 ↔ d.mint.old.data.size = 82 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    exact Iff.rfl
  constructor
  · intro sat
    exact length.mp (sat.exactSize 82 rfl)
  · intro size
    have len := length.mpr size
    exact {
      writable := nofun
      signer := nofun
      owner := trivial
      minSize := fun _ => UInt64.le_of_eq len.symm
      magic := nofun
      tag := nofun
      lamports := nofun
      exactSize := fun _ same => by
        cases same
        exact len }

theorem init_specs_iff (d : Init) : (∀ p ∈ (init d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
    (d.cfg.writable ∧ d.cfg.signed ∧ IsRecord d.cfg.old d.pid IncentiveConfig.size 0) ∧
    d.mint.old.data.size = 82 := by
  rw [← mint_sat_iff]
  spec_facts [init, freshSpec]
  exact Iff.rfl

theorem init_bounded (now : UInt64) : (init now).toUpdateN.Bounded := by
  refine (init now).bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [init, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 208 by decide⟩
    · exact ⟨trivial, trivial⟩
  · have mintSize : UInt64.ofNat (x.acct InitAcc.mint).data.size = 82 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 82 rfl
    change 113 ≤ x.ix.size at long
    simp only [init]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct InitAcc.mint).data.size).toNat
         rw [mintSize]
         decide)
      | exact Nat.le_trans (show _ ≤ 113 by decide) long

def initView (d : Init) : InitView :=
  ⟨byteArrayReadU64 d.ix 1, byteArrayReadU64 d.ix 9, byteArrayReadU64 d.ix 17, byteArrayReadU64 d.ix 25,
    byteArrayReadU64 d.ix 33, byteArrayReadU64 d.ix 41, byteArrayReadPubkey d.ix 49, byteArrayReadPubkey d.ix 81,
    d.mint.key⟩

theorem init_reads_iff (d : Init) (v : InitView) : (init d.c.slot).read.eval d.inputs = .ok v ↔
    UInt64.ofNat d.ix.size = 113 ∧ d.mint.old.owner = splTokenProgId ∧ byteArrayRead d.mint.old.data 45 = 1 ∧
    byteArrayReadU32 d.mint.old.data 46 = 0 ∧ byteArrayReadU32 d.mint.old.data 0 = 1 ∧
    byteArrayReadPubkey d.mint.old.data 4 = d.auth.key ∧ initView d = v := by
  have word (o h) : (Query.arg (ι := Fin InitAcc.count) (l := 113) o h).eval d.inputs =
      .ok (byteArrayReadU64 d.ix o.toNat) := rfl
  have key (o h hL) : (argPubkey (ι := Fin InitAcc.count) (l := 113) o h hL).eval d.inputs =
      .ok (byteArrayReadPubkey d.ix o.toNat) := rfl
  simp only [init]
  query_ok [readKey, keyEqConst, word, key]
  exact Iff.rfl

private theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {c : β} :
    (x >>= f) = .ok c ↔ ∃ a, x = .ok a ∧ f a = .ok c := by
  cases x
  · exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
  · exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => by injection e with e; subst e; exact h⟩

theorem init_computed_iff (d : Init) :
    ((init d.c.slot).compute (initView d) d.c.slot).eval = .ok () ↔
    0 < (byteArrayReadU64 d.ix 1).toNat ∧ byteArrayReadU64 d.ix 1 ≤ byteArrayReadU64 d.ix 17 ∧
    2 ≤ (byteArrayReadU64 d.ix 25).toNat ∧ 2 ≤ (byteArrayReadU64 d.ix 33).toNat ∧
    1 ≤ (byteArrayReadU64 d.ix 41).toNat ∧ (byteArrayReadU64 d.ix 41).toNat ≤ 1024 := by
  have le (a b : UInt64) : a ≤ b ↔ a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le
  have lt (a b : UInt64) : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
  have zero : (0 : UInt64).toNat = 0 := rfl
  have one : (1 : UInt64).toNat = 1 := rfl
  have two : (2 : UInt64).toNat = 2 := rfl
  have most : (1024 : UInt64).toNat = 1024 := rfl
  simp only [init, Scalar.eval_bind, bind_eq_ok, Scalar.eval_ok_require]
  change (∃ _, (decide (0 < byteArrayReadU64 d.ix 1) && decide (byteArrayReadU64 d.ix 1 ≤ byteArrayReadU64 d.ix 17))
      = true ∧
    ∃ _, (decide (2 ≤ byteArrayReadU64 d.ix 25) && decide (2 ≤ byteArrayReadU64 d.ix 33)) = true ∧
    (decide (1 ≤ byteArrayReadU64 d.ix 41) && decide (byteArrayReadU64 d.ix 41 ≤ 1024)) = true) ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [lt, le 2, le 2, le 1, le _ 1024, zero, one, two, most]
  exact ⟨fun ⟨_, ⟨a, b⟩, _, ⟨c, e⟩, f, g⟩ => ⟨a, b, c, e, f, g⟩,
    fun ⟨a, b, c, e, f, g⟩ => ⟨(), ⟨a, b⟩, (), ⟨c, e⟩, f, g⟩⟩

theorem init_accepted_iff (x : Query.Inputs (Fin InitAcc.count)) : initAuthority.matchesPda x = true ↔
    AtCanonical (u32ToLeBytes seedMint ++ pubkeyToBytes (x.key InitAcc.cfg)) x.pid (x.key InitAcc.auth) := by
  have bytes : initAuthority.flatBytes x = u32ToLeBytes seedMint ++ pubkeyToBytes (x.key InitAcc.cfg) := rfl
  constructor
  · intro ok
    rw [PdaCheck.matchesPda_iff] at ok
    unfold PdaSeeds.canonical at ok
    rw [bytes] at ok
    exact ⟨_, ok⟩
  · rintro ⟨bump, found⟩
    rw [PdaCheck.matchesPda_iff]
    unfold PdaSeeds.canonical
    rw [bytes]
    have same : initAuthority.bump x = bump := by
      unfold PdaCheck.bump PdaSeeds.canonical
      rw [bytes]
      exact congrArg (fun r : Option (List UInt8 × UInt8) => (r.map Prod.snd).getD 0) found
    rw [same]
    exact found

theorem init_row : (0, CheckedDispatch.exactly 3 (Handler.entryPda initAuthority (fun _ now => init now))
    Err.invalidArgument) ∈ rows.set 0 (0, CheckedDispatch.exactly 3
      (Handler.entryPda initAuthority (fun _ now => init now)) Err.invalidArgument) := List.Mem.head _

/-- Words from offset 4 on leave the marker. -/
theorem read32_after (ws : Contract.Words) (data : ByteArray) (far : ∀ o ∈ ws.map Prod.fst, 4 ≤ o.toNat) :
    byteArrayReadU32 (DslLifecycle.applyWordsBytes data ws) 0 = byteArrayReadU32 data 0 := by
  induction ws generalizing data with
  | nil => rfl
  | cons w rest ih =>
    rw [TypedRecord.applyWordsBytes_cons, ih _ (fun o listed => far o (List.mem_cons_of_mem _ listed)),
      TypedRecord.read32_out _ _ _ _ (.inl (far _ List.mem_cons_self))]

/-- The config that op 0 leaves. -/
def initConfig (d : Init) : IncentiveConfig :=
  { d.cfg.before with
    version := 1, pad := 0, reservedHead := 0, mint := d.mint.key
    govProgram := byteArrayReadPubkey d.ix 49, govRealm := byteArrayReadPubkey d.ix 81
    initEpochMint := byteArrayReadU64 d.ix 1, rampStep := byteArrayReadU64 d.ix 9
    terminalEpochMint := byteArrayReadU64 d.ix 17, epochLenSlots := byteArrayReadU64 d.ix 25, genesisSlot := 0
    activationDelayEpochs := byteArrayReadU64 d.ix 33, maxTargets := byteArrayReadU64 d.ix 41
    activeMintBps := 10000, pendingMintBps := 0, pendingMintActivateEpoch := 0, targetCount := 0
    pendingMintPropId := 0, weightReserve := 0 }

theorem init_both (d : Init) (h : d.ok) : d.Allowed ∧
    (d.cfg.OnlyDataChanges ∧ byteArrayReadU32 d.cfg.new.data 0 = BUILDING ∧ d.cfg.after = initConfig d ∧
      d.OnlyChanges [d.cfg.key]) := by
  obtain ⟨met, pda⟩ := d.met_pda (fun _ now => init now) init_table init_row (fun _ => init_safe _)
    (fun _ => init_bounded _) h
  have ran := d.ran_routed (Attempt.Routes.of_rows init_table init_row (by decide)) h
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 3 < 2 ^ 64 by decide)
  obtain ⟨many, v, new, saw, _, sat, read, computed, _, _, wrote⟩ :=
    Handler.ran_pda_no_call (fun _ now => init now) (fun _ => init_safe _) (fun _ => init_bounded _)
      (fun _ _ _ _ => rfl) d.fits ran (show 3 < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have same : trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex InitAcc.count many) InitAcc.count
      = d.inputs := rfl
  simp only [same] at sat read computed wrote key
  obtain ⟨⟨cfgW, cfgS, cfgRec⟩, mintSize⟩ := (init_specs_iff d).mp sat
  obtain ⟨len, owner, initialized, freeze, some_, authority, rfl⟩ := (init_reads_iff d v).mp read
  obtain ⟨pos, under, long, delay, one, most⟩ := (init_computed_iff d).mp computed
  have size : d.ix.size = 113 := (d.ix_size_iff 113 (by decide)).mp len
  have at' := (init_accepted_iff d.inputs).mp pda
  have pid : d.inputs.pid = d.pid := saw.program ▸ by rw [same]
  rw [← key, ← key, pid] at at'
  have there : (d.c.acctOrEmpty (d.key InitAcc.cfg)).lamports ≠ 0 := cfgRec.1
  let sets := (IncentiveConfig.set
    [.mint d.mint.key, .govProgram (byteArrayReadPubkey d.ix 49), .govRealm (byteArrayReadPubkey d.ix 81),
      .initEpochMint (byteArrayReadU64 d.ix 1), .rampStep (byteArrayReadU64 d.ix 9),
      .terminalEpochMint (byteArrayReadU64 d.ix 17), .epochLenSlots (byteArrayReadU64 d.ix 25), .genesisSlot 0,
      .activationDelayEpochs (byteArrayReadU64 d.ix 33), .maxTargets (byteArrayReadU64 d.ix 41), .activeMintBps 10000,
      .pendingMintBps 0, .pendingMintActivateEpoch 0, .targetCount 0, .pendingMintPropId 0, .weightReserve 0]).words
  let words : Contract.Words := (0, 0x142434E49) :: sets
  have listed : (d.key InitAcc.cfg, words) ∈ List.ofFn (n := 1) fun _ => (d.key InitAcc.cfg, words) :=
    List.mem_ofFn.mpr ⟨0, rfl⟩
  have writes : WroteBut d.c d.committed d.pid (List.ofFn (n := 1) fun _ => (d.key InitAcc.cfg, words)) [] := by
    have shape : (List.ofFn (n := 1) fun _ => (d.key InitAcc.cfg, words)) = List.ofFn (n := 1) fun i =>
        (d.inputs.key ((init d.c.slot).targets i), ((init d.c.slot).fields i (initView d) d.c.slot new).words) := by
      refine congrArg List.ofFn (funext fun _ => ?_)
      exact Prod.ext (key _) rfl
    rw [shape]
    exact WroteBut.of_agree wrote (fun _ _ => rfl) wrote.slot
  have cfgSize : d.cfg.old.data.size = 208 := cfgRec.2.2.1
  have data := d.newData h writes listed (List.not_mem_nil) there IncentiveConfig.readBytes
  have stored : 208 ≤ (TypedRecord.store d.cfg.old.data 0 0x142434E49).size := by
    rw [TypedRecord.store_size]
    omega
  have newData : (d.account InitAcc.cfg IncentiveConfig.readBytes).new.data =
      DslLifecycle.applyWordsBytes (TypedRecord.store d.cfg.old.data 0 0x142434E49) sets := by
    rw [data]
    change afterWrites d.cfg.old words = _
    rw [TypedRecord.afterWrites_eq]
    simp only [words, TypedRecord.applyWordsBytes_cons, UInt64.reduceToNat]
  have distinct := met.distinct
  have count := met.count
  refine ⟨⟨distinct, count, size, cfgS, cfgW, cfgRec, ⟨owner, mintSize, initialized, freeze, some_, authority⟩, at',
    pos, (UInt64.le_iff_toNat_le).mpr (UInt64.le_iff_toNat_le.mp under), long, delay, one, most⟩,
    d.onlyData h writes listed (List.not_mem_nil) there _, ?_, ?_, ?_⟩
  · change byteArrayReadU32 (d.account InitAcc.cfg IncentiveConfig.readBytes).new.data 0 = _
    rw [newData]
    have far : ∀ o ∈ sets.map Prod.fst, 4 ≤ o.toNat := by
      have all : (sets.map Prod.fst).all (fun o => decide (4 ≤ o.toNat)) = true := by rfl
      exact fun o listed => of_decide_eq_true (List.all_eq_true.mp all o listed)
    rw [read32_after _ _ far]
    rw [TypedRecord.read32_in _ 0 0 _ ⟨by omega, by omega, by omega⟩]
    decide
  · change IncentiveConfig.readBytes (d.account InitAcc.cfg IncentiveConfig.readBytes).new.data = _
    rw [newData, IncentiveConfig.readBytes_set _ _ stored, config_head _ _ (by omega)]
    rfl
  · refine d.onlyChanges writes (fun p member => ?_) (fun k member => (List.not_mem_nil member).elim)
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp member
    exact List.Mem.head _

theorem init_onlyIf : ∀ d : Init, d.ok → d.Allowed := fun d h => (init_both d h).1

theorem init_effect : Init.Effect := fun d h => by
  obtain ⟨_, only, mark, after, changes⟩ := init_both d h
  dsimp only
  rw [after]
  exact ⟨only, mark, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    changes⟩

theorem init_works : ∀ d : Init, d.Allowed → d.ok := fun d allowed => by
  obtain ⟨distinct, count, size, cfgS, cfgW, cfgRec, ⟨owner, mintSize, initialized, freeze, some_, authority⟩,
    address, pos, under, long, delay, one, most⟩ := allowed
  have len : UInt64.ofNat d.ix.size = 113 := by rw [size]; rfl
  refine d.meets_pda (fun _ now => init now) init_table init_row (fun _ => init_safe _) (fun _ => init_bounded _)
    (fun _ _ _ _ => rfl) (fun _ _ no => nomatch no) (by rw [size]; decide)
    ⟨count, distinct, (init_specs_iff d).mpr ⟨⟨cfgW, cfgS, cfgRec⟩, mintSize⟩, initView d, (),
      (init_reads_iff d _).mpr ⟨len, owner, initialized, freeze, some_, authority, rfl⟩,
      (init_computed_iff d).mpr ⟨pos, under, long, delay, one, most⟩⟩
    ⟨trivial, trivial, trivial, trivial⟩ ((init_accepted_iff d.inputs).mpr address)

theorem init_whoCan : Init.WhoCan := fun d => ⟨init_onlyIf d, init_works d⟩

#print axioms init_whoCan
#print axioms init_effect

end Percolator.Incentives
