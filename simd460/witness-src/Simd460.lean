import LeanSVM.Verify.QueryDecode
/-! Witness (toly-hunt-1218e): lean-svm's serialized-input model (ef836a4, `serializeTx_data_byte_padded`,
`Query.decode`) states that a word load in the 10 KiB growth space of an EMPTY account succeeds and returns 0.
On Agave with SIMD-0460 (`virtual_address_space_adjustments`, active on mainnet since slot 473,472,000) and
account-data direct mapping, the same load past `data_len` is an access violation (`AccountDataTooSmall`).
This is the step InsuranceModule `RequestWithdraw`/`Withdraw` take on a closed (reaped) market. -/
namespace HuntWitness
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query ConstructiveChainAuto

theorem readU64_empty (ba : ByteArray) (h : ba.size = 0) (o : Nat) : byteArrayReadU64 ba o = 0 := by
  simp [byteArrayReadU64, byteArrayReadU32, byteArrayRead, h]

theorem readU32_empty (ba : ByteArray) (h : ba.size = 0) (o : Nat) : byteArrayReadU32 ba o = 0 := by
  simp [byteArrayReadU32, byteArrayRead, h]

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {ι : Type}

/-- The model: on ANY transaction setup, a u64 load at any offset `o` with `o + 8 ≤ 10240` from the data
    pointer of an account with zero data bytes succeeds and returns 0, without changing the state. -/
theorem model_empty_account_word_load_succeeds (S : LocalTxSetup c ms sg ix pid) (index : ι → Fin ms.length)
    (i : ι) (empty : (c.acctOrEmpty ms[(index i).val].key).data.size = 0)
    (o : UInt64) (fit : Fits o 8) (sp : UInt64) :
    loadU64 (AccountView.dataPtr ((cursor S index).slot i)) o { S.slots.sPre with stackSp := sp } =
      .ok 0 { S.slots.sPre with stackSp := sp } := by
  have h := (decode (l := 0) S index sp (Nat.zero_le _)).word i o fit
  rw [h]
  have e : ((inputs c ms sg ix pid index).acct i).data.size = 0 := empty
  rw [readU64_empty _ e]

/-- Same for the u32 magic load. -/
theorem model_empty_account_tag_load_succeeds (S : LocalTxSetup c ms sg ix pid) (index : ι → Fin ms.length)
    (i : ι) (empty : (c.acctOrEmpty ms[(index i).val].key).data.size = 0)
    (o : UInt64) (fit : Fits o 4) (sp : UInt64) :
    loadU32 (AccountView.dataPtr ((cursor S index).slot i)) o { S.slots.sPre with stackSp := sp } =
      .ok 0 { S.slots.sPre with stackSp := sp } := by
  have h := (decode (l := 0) S index sp (Nat.zero_le _)).tag i o fit
  rw [h]
  have e : ((inputs c ms sg ix pid index).acct i).data.size = 0 := empty
  rw [readU32_empty _ e]

end HuntWitness
#print axioms HuntWitness.model_empty_account_word_load_succeeds
#print axioms HuntWitness.model_empty_account_tag_load_succeeds
