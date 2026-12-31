import Examples.CallsVerify
import Examples.BurnTally
import LeanSVM.Verify.Harness
import LeanSVM.Verify.TokenRule
import LeanSVM.Verify.EndAccepted

/-! The model's side of `svm-runner/tests/calls_verify.rs`: `lake env lean --run Examples/CallsVerifyModel.lean`.
`step` is the state of `EntryStep` (`serializeTxWithCpi`); `agave` is `executeAgaveTxnWithStatus`. -/

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Harness Examples.CallsVerify

/-- What `burnsWhatItCounts` says about tokens owned by the incinerator: the only `owner` for whom a `Burn` through
`Examples.BurnTally` can succeed is the incinerator itself, which can not sign. -/
theorem incineratorTokensStay (d : Examples.BurnTally.Call) (ok : d.ok)
    (burnt : (d.c.acctOrEmpty d.source.key).splOwner = incineratorId)
    (noDelegate : (d.c.acctOrEmpty d.source.key).splDelegateOpt ≠ 1) :
    d.owner.key = incineratorId := by
  obtain ⟨_, burned, _⟩ := Examples.BurnTally.burnsWhatItCounts d ok
  rcases burned.allowed with h | ⟨h, _⟩
  · rw [← h]; exact burnt
  · exact absurd h noDelegate

private def progA : Pubkey := testPubkey 9
private def noopId : Pubkey := testPubkey 8
private def k (n : UInt8) : Pubkey := testPubkey n

private def mintData (auth : Pubkey) : ByteArray :=
  bytesOfList (u32LeBytes 1 ++ pubkeyToBytes auth ++ u64LeBytes 1000 ++ [6, 1] ++ List.replicate 36 0)

private def tokData (mint owner : Pubkey) (amount : UInt64) (state : UInt8 := 1) (native : Option UInt64 := none)
    (tail : UInt8 := 0) : ByteArray :=
  bytesOfList (pubkeyToBytes mint ++ pubkeyToBytes owner ++ u64LeBytes amount ++ List.replicate 36 0 ++ [state] ++
    (match native with | some r => u32LeBytes 1 ++ u64LeBytes r | none => List.replicate 12 0) ++
    List.replicate 43 0 ++ [tail])

private def noopH : VerifyCpiHandler := fun m _ => (0, m)

private def show_ (name : String) (tx : HarnessTx) (entry : Ptr → SolanaM Unit) : IO Unit := do
  let step := match tx.run entry with | .ok .. => "OK" | .err c _ => s!"ERR({c})"
  let sAg := { serializeAgaveTx tx.toChain tx.toMetas tx.toSigners tx.ixData tx.programId with
    cpiHandler := tx.cpiHandler }
  let agave := match entry ACC_MEM_LO sAg with
    | .ok () post => agavePostCheck sAg post tx.programId (agaveSlotSpecs tx.toChain tx.toMetas tx.toSigners)
    | .err .. => false
  IO.println s!"MODEL {name}: step={step} agave={agave}"

private def relayData (n : UInt8) (metas : List UInt8) (call : List UInt8) : ByteArray :=
  bytesOfList ([n] ++ metas ++ call)

def main : IO Unit := do
  let tok : HarnessAcc := { key := splTokenProgId, executable := true }
  let src : HarnessAcc := { key := k 1, owner := splTokenProgId, lamports := 1000000000,
                            data := tokData (k 4) (k 3) 500, isWritable := true }
  let dst : HarnessAcc := { key := k 2, owner := splTokenProgId, lamports := 1000000000,
                            data := tokData (k 4) (k 5) 0, isWritable := true }
  let auth : HarnessAcc := { key := k 3, isSigner := true }
  let relayTx (a b c : HarnessAcc) (d : ByteArray) : HarnessTx :=
    { programId := progA, accounts := [tok, a, b, c], ixData := d }
  let transfer (amt : UInt64) := [3] ++ u64LeBytes amt
  show_ "self_transfer_readonly" (relayTx src dst auth (relayData 3 [0,0,0, 0,0,0, 2,0,1] (transfer 100))) relay
  show_ "self_transfer_writable_control" (relayTx src dst auth (relayData 3 [0,1,0, 0,1,0, 2,0,1] (transfer 100))) relay
  show_ "zero_transfer_readonly" (relayTx src dst auth (relayData 3 [0,0,0, 1,0,0, 2,0,1] (transfer 0))) relay
  let mint : HarnessAcc := { key := k 4, owner := splTokenProgId, lamports := 1000000000,
                             data := mintData (k 3), isWritable := true }
  show_ "set_authority_trailing_byte" (relayTx mint dst auth (relayData 2 [0,1,0, 2,0,1, 0,0,0] [6,0,0,255])) relay
  show_ "set_authority_exact_control" (relayTx mint dst auth (relayData 2 [0,1,0, 2,0,1, 0,0,0] [6,0,0])) relay
  let wsol (state : UInt8) : HarnessAcc := { src with
    lamports := 754475 + 500, data := tokData ⟨0x0, 0x0, 0x0, 0x0⟩ (k 3) 500 state (some 754475) }
  let unwrap (amt : UInt64) := [45, 1] ++ u64LeBytes amt
  let sink : HarnessAcc := { key := k 6, lamports := 10000000, isWritable := true }
  show_ "unwrap_state3" (relayTx (wsol 3) sink auth (relayData 3 [0,1,0, 1,1,0, 2,0,1] (unwrap 100))) relay
  show_ "unwrap_state1_control" (relayTx (wsol 1) sink auth (relayData 3 [0,1,0, 1,1,0, 2,0,1] (unwrap 100))) relay
  let fresh (tail : UInt8) : HarnessAcc := { src with data := tokData ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ 0 0 none tail }
  let plainMint : HarnessAcc := { mint with isWritable := false }
  let init3 := [18] ++ pubkeyToBytes (k 3)
  show_ "init_account3_dirty_tail" (relayTx (fresh 7) plainMint auth (relayData 2 [0,1,0, 1,0,0, 0,0,0] init3)) relay
  show_ "init_account3_zero_control" (relayTx (fresh 0) plainMint auth (relayData 2 [0,1,0, 1,0,0, 0,0,0] init3)) relay
  -- the called program does nothing
  let noopAcc : HarnessAcc := { key := noopId, executable := true }
  let clock : HarnessAcc := { key := k 12, lamports := 1000000, isWritable := true }  -- the model has no reserved keys: any key
  let plain : HarnessAcc := { key := k 7, lamports := 1000000, isWritable := true }
  let clockTx (a : HarnessAcc) : HarnessTx :=
    { programId := progA
      accounts := [noopAcc, a, dst, auth]
      ixData := relayData 1 [0,1,0, 0,0,0, 0,0,0] [0]
      cpiHandler := noopH }
  show_ "forward_writable_clock" (clockTx clock) relay
  show_ "forward_writable_plain_control" (clockTx plain) relay
  let ro : HarnessAcc := { key := k 7, lamports := 1000000, data := bytesOfList [0] }
  let roTx (b : UInt8) : HarnessTx :=
    { programId := progA
      accounts := [noopAcc, ro]
      ixData := bytesOfList [b]
      cpiHandler := noopH }
  show_ "readonly_write_restore" (roTx 1) roRestore
  show_ "readonly_no_write_control" (roTx 0) roRestore
  let exe : HarnessAcc :=
    { key := k 10, executable := true, lamports := 1000000, data := bytesOfList [1,2,3] }
  let store : HarnessAcc :=
    { key := k 11, owner := progA, lamports := 10000000, data := bytesOfList (List.replicate 64 0), isWritable := true }
  let probe (x : HarnessAcc) (m : UInt8) : HarnessTx :=
    { programId := progA
      accounts := [noopAcc, x, store]
      ixData := bytesOfList [m]
      cpiHandler := noopH }
  show_ "exec_info_true_len_control" (probe exe 0) infoProbe
  show_ "exec_info_oversized_len" (probe exe 1) infoProbe
  show_ "plain_info_oversized_len_control" (probe plain 1) infoProbe
  show_ "info_on_stack_control" (probe plain 0) infoOnStack
  show_ "info_in_account_data" (probe plain 2) infoInData
