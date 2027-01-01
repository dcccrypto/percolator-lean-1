
/-! Probe: the same programs through `executeAgaveTxnWithStatus`. -/
private def txOk (tx : HarnessTx) (h : Ptr → SolanaM Unit) : Bool :=
  (executeAgaveTxnWithStatus tx.toChain tx.programId (fun i s => h i { s with cpiHandler := tx.cpiHandler })
    tx.toMetas tx.toSigners ByteArray.empty).2

#eval ("PROBE180 control: owner change, data all zero (true)", txOk (ownTx [0, 0]) disown)
#eval ("PROBE180 control: nothing done (true)", txOk (ownTx [0x12, 0x34]) idle)
#eval ("PROBE180 owner change with data (Solana: false)", txOk (ownTx [0x12, 0x34]) disown)
#eval ("PROBE180 owner change with data, then a call (Solana: false)", txOk (ownTx [0x12, 0x34]) disownThenCall)
#eval ("PROBE180 grow 6000, call, grow 6000 (Solana: false)", txOk (ownTx [0, 0, 0, 0, 0, 0, 0, 0]) growAroundCall)

/-- `disownThenCall` without the `disown`: the control for the two results with a call. -/
private def callOnly (input : Ptr) : SolanaM Unit := do
  let (account, callee, _, _) ← Input.parse2 input
  let buf ← stackAlloc 128
  let metas := buf + 40
  let infos := buf + 56
  let out := buf + 112
  CPI.writeMeta metas account 1 0
  CPI.writeAccountInfo infos account
  CPI.writeInstruction buf (AccountView.keyPtr callee) metas 1 out 0
  let rc ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc

#eval ("PROBE180 control: a call, nothing changed (true)", txOk (ownTx [0x12, 0x34]) callOnly)
#eval ("PROBE180 control: owner change with data all zero, then a call (true)", txOk (ownTx [0, 0]) disownThenCall)
