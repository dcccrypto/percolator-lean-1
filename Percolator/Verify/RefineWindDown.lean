import Percolator.Verify.PromiseWindDown
import LeanSVM.Verify.HandlerStore
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.ConstructiveExitAuto
import Percolator.Verify.AbstractSimpleSpecs
namespace Percolator.Verify.PromiseCoreWindDownCranksFwd
open LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.HandlerContract
open Percolator.Verify.WindDown

open LeanSVM LeanSVM.Verify TxForward ConstructiveChainAuto TxCommitFrame Percolator Percolator.TypedAccounts
open Percolator.Verify.TypedChainComposition

local notation "dp₀" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 0)

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- `Core.dispatch` on a serialized transaction is the route table at the first instruction byte.
    Stated over any slot bundle, so duplicate account keys are allowed. -/
theorem dispatch_route_slots (b : TxSlotBundle c metas signers ix pid metas.length) (len : 0 < ix.size) :
    Core.dispatch ACC_MEM_LO b.sPre = route (byteArrayRead ix 0) ACC_MEM_LO b.sPre := by
  have byte := TxBuilderAuto.readIxByte b 0 len
  change b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0) = _ at byte
  rw [u64_add_0] at byte
  have size : 0 < (TxBuilderAuto.ixSlice b).len.toNat := by
    change 0 < b.ixSlice.len.toNat
    rw [b.ixSlice_len_toNat]
    exact len
  rw [dispatch_eq_route (fwd_parseIxOnly b).run size, byte]

theorem dispatch_route (S : LocalTxSetup c metas signers ix pid) (len : 0 < ix.size) :
    Core.dispatch ACC_MEM_LO S.slots.sPre = route (byteArrayRead ix 0) ACC_MEM_LO S.slots.sPre :=
  dispatch_route_slots S.slots len

/-- Op 14 accounts: the market, writable. No signer is listed. -/
def windDownMetas (mktKey : Pubkey) : List TxAccMeta := [⟨mktKey, true⟩]

section Op14

variable {mktKey : Pubkey} {a : ChainAcct}

local notation "M₁" => windDownMetas mktKey

open Core.SimpleOps Core.Impl

local notation "marketInput" f:max => Query.inputs c metas signers ix pid (fun _ : Fin 1 => ⟨0, f⟩)

/-- Op 14 reads only the first account. The signer list and all writable flags are arbitrary. -/
theorem windDown_verified_slots (b : TxSlotBundle c metas signers ix pid metas.length)
    (first : 0 < metas.length) (nd : b.nonDup ⟨0, first⟩ = true)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) :
    Verified (startWindDownHandler.model (marketInput first) c.slot) (fun _ _ => False)
      ⟨pid, metas, signers⟩ c b.sPre
      (Core.dispatch ACC_MEM_LO) (dirtyData b [⟨0, first⟩])
      (startWindDownHandler.toUpdateEv.WrittenEv (marketInput first) c.slot ((b.dataPtr 0))
        (SvmStep.state (Core.Kernels.getClockSlot b.sPre))) := by
  have room : ∀ k, k ≤ STACK_MEM_HI.toNat → LeanSVM.Verify.MathSpecs.StackRoom b.sPre k := fun _ h => ⟨h, Nat.le_refl _⟩
  have hClk := ((fwd_clock_of Core.Kernels.getClockSlot) b.sPre (room _ (by decide))
    (show STACK_MEM_HI.toNat % 8 = 0 by decide)).1
  refine startWindDownHandler.toUpdateEv.verifySlots layout bounded b (fun _ => ⟨0, first⟩)
    (fun _ => nd) STACK_MEM_HI c.slot hClk ?_
  have hBody : handleStartWindDown ACC_MEM_LO =
      startWindDownHandler.entry Core.Kernels.getClockSlot PErr.aliasedAccounts ACC_MEM_LO :=
    LeanSVM.Verify.DslEvent.verifiedBody_eq _ _
  have hPref := VerifiedHandler.parsePrefixStrict_valid_mem (s := b.sPre) 1 PErr.aliasedAccounts
    b first (fun j => by
      have hj : VerifiedHandler.prefixIndex 1 first j = ⟨0, first⟩ := Fin.ext (by
        change j.val = 0
        omega)
      rw [hj]
      exact nd) rfl
  refine (dispatch_route_slots b tag.1).trans ((congrArg (route · ACC_MEM_LO b.sPre) tag.2).trans ?_)
  change handleStartWindDown ACC_MEM_LO b.sPre = _
  rw [hBody]
  unfold LeanSVM.Verify.DslEvent.VerifiedHandlerEv.entry
  rw [CheckedDispatch.bind_ok hPref]
  have hIdx : VerifiedHandler.prefixIndex 1 first = fun _ : Fin 1 => ⟨0, first⟩ :=
    funext fun j => Fin.ext (by
      change j.val = 0
      omega)
  rw [hIdx]
  rfl

theorem windDown_verified (S : LocalTxSetup c metas signers ix pid) (first : 0 < metas.length)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) :
    Verified (startWindDownHandler.model (marketInput first) c.slot) (fun _ _ => False)
      ⟨pid, metas, signers⟩ c S.slots.sPre
      (Core.dispatch ACC_MEM_LO) (dirtyData S.slots [⟨0, first⟩])
      (startWindDownHandler.toUpdateEv.WrittenEv (marketInput first) c.slot (dp₀ S)
        (SvmStep.state (Core.Kernels.getClockSlot S.slots.sPre))) :=
  windDown_verified_slots S.slots first (S.nonDup ⟨0, first⟩) tag

theorem windDown_refines_slots (b : TxSlotBundle c metas signers ix pid metas.length)
    (first : 0 < metas.length) (nd : b.nonDup ⟨0, first⟩ = true)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) :
    (startWindDownHandler.model (marketInput first) c.slot).Outcome (fun _ _ => False) ⟨pid, metas, signers⟩ c
      (Contract.succeeded (Core.dispatch ACC_MEM_LO b.sPre))
      (executeChainTxn c pid Core.dispatch metas signers ix).accts :=
  Contract.refines (prog := Core.dispatch) (ix := ix) (windDown_verified_slots b first nd tag).valid

theorem windDown_refines (S : LocalTxSetup c metas signers ix pid) (first : 0 < metas.length)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) :
    (startWindDownHandler.model (marketInput first) c.slot).Outcome (fun _ _ => False) ⟨pid, metas, signers⟩ c
      (Contract.succeeded (Core.dispatch ACC_MEM_LO S.slots.sPre))
      (executeChainTxn c pid Core.dispatch metas signers ix).accts :=
  windDown_refines_slots S.slots first (S.nonDup ⟨0, first⟩) tag

/-- **Op 14, forward.** On any chain where the market is active and its oracle is stale, compiled
`Core.dispatch` succeeds on a `StartWindDown` transaction with an empty signer list, the transaction is a
`ProgramAgaveStep`, and the committed market record differs only in `status = STATUS_WINDDOWN`. -/
theorem op14_startWindDown_constructive {P : AgavePolicy} (S : LocalTxSetup c M₁ [] ix pid)
    (funded : Funded c M₁)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) (ha : c.accts mktKey = some a)
    (ho : a.owner = pid) (hs : a.data.size = Market.size.toNat)
    (hm : (Market.readBytes a.data).magic = MAGIC_MARKET)
    (active : (Market.readBytes a.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes a.data).lastOracleSlot.toNat + (Market.readBytes a.data).maxStaleness.toNat <
      c.slot.toNat) :
    ∃ t a', Core.dispatch ACC_MEM_LO (serializeTx c M₁ [] ix pid) = .ok () t ∧
      P.Step pid Core.dispatch c (commitTx c M₁ [] t) [] ∧ (commitTx c M₁ [] t).accts mktKey = some a' ∧
      Market.readBytes a'.data = { Market.readBytes a.data with status := STATUS_WINDDOWN } := by
  have wr := S.metaWritable ⟨0, Nat.one_pos⟩ rfl
  have lookup : c.acctOrEmpty mktKey = a := acctOrEmpty_of_lookup ha
  have live : a.lamports ≠ 0 := by
    have h0 := funded ⟨0, Nat.one_pos⟩ (by simp [windDownMetas, metaIsWritable])
    simpa [windDownMetas, lookup] using h0
  have ok := (permissionless ix tag.1 ha ho live hs hm active stale).1
  obtain ⟨⟨⟩, t, cert, _⟩ := (windDown_verified S Nat.one_pos tag).forward ok
  have p := constructive_local_step (P := P) S (fun _ h => nomatch h) cert.run cert.mem (by svm_slots_writable) funded
  have run := cert.run
  rw [dispatch_route S tag.1, tag.2] at run
  obtain ⟨b, _, _, post, _⟩ := AbstractSimpleSpecs.startWindDown_checked S.slots.hB run
  have old : b.mktAcct = a := Option.some.inj (b.mkt_some.symm.trans ha)
  obtain ⟨a', found, read⟩ := p.readStruct wr mktKey (svm_codec Market) (Nat.le_of_eq (hs.symm.trans
    (congrArg (fun x => x.data.size) lookup.symm)))
  exact ⟨t, a', cert.run, p.step, found, read.trans (old ▸ post)⟩

end Op14
end Percolator.Verify.PromiseCoreWindDownCranksFwd
#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Verify.PromiseCoreWindDownCranksFwd."
