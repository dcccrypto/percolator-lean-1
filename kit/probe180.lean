
/-! Probe: the same programs through `executeAgaveTxnWithStatus`. -/
private def txOk (tx : HarnessTx) (h : Ptr → SolanaM Unit) : Bool :=
  (executeAgaveTxnWithStatus tx.toChain tx.programId (fun i s => h i { s with cpiHandler := tx.cpiHandler })
    tx.toMetas tx.toSigners ByteArray.empty).2

#eval ("PROBE180 control: owner change, data all zero (true)", txOk (ownTx [0, 0]) disown)
#eval ("PROBE180 control: nothing done (true)", txOk (ownTx [0x12, 0x34]) idle)
#eval ("PROBE180 owner change with data (Solana: false)", txOk (ownTx [0x12, 0x34]) disown)
#eval ("PROBE180 owner change with data, then a call (Solana: false)", txOk (ownTx [0x12, 0x34]) disownThenCall)
#eval ("PROBE180 grow 6000, call, grow 6000 (Solana: false)", txOk (ownTx [0, 0, 0, 0, 0, 0, 0, 0]) growAroundCall)
