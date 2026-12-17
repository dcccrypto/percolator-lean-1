import LeanSVM
import LeanSVM.Verify.World
import LeanSVM.Verify.CalleeLink
import LeanSVM.SBPF.V3Machine
import LeanSVM.Verify.CostedLiveness

open LeanSVM
open LeanSVM.Verify
open LeanSVM.SBPF
open LeanSVM.SBPF.V3Machine
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Verify.CostedLiveness

private def hexNibble? (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (UInt8.ofNat (c.toNat - '0'.toNat))
  else if 'a' ≤ c && c ≤ 'f' then some (UInt8.ofNat (10 + c.toNat - 'a'.toNat))
  else if 'A' ≤ c && c ≤ 'F' then some (UInt8.ofNat (10 + c.toNat - 'A'.toNat))
  else none

private def decodeHex (s : String) : Option ByteArray :=
  if s == "-" || s.isEmpty then some ByteArray.empty
  else
    let cs := s.toList
    if cs.length % 2 != 0 then none
    else
      let rec go : List Char → ByteArray → Option ByteArray
        | [], acc => some acc
        | a :: b :: rest, acc =>
          match hexNibble? a, hexNibble? b with
          | some hi, some lo => go rest (acc.push ((hi <<< 4) ||| lo))
          | _, _ => none
        | _, _ => none
      go cs (ByteArray.emptyWithCapacity (cs.length / 2))

private def nibbleChar (n : UInt8) : Char :=
  let v := (n &&& 0xF).toNat
  if v < 10 then Char.ofNat ('0'.toNat + v)
  else Char.ofNat ('a'.toNat + (v - 10))

private def encodeHex (ba : ByteArray) : String :=
  if ba.size == 0 then "-"
  else Id.run do
    let mut cs : Array Char := Array.emptyWithCapacity (ba.size * 2)
    for i in [0:ba.size] do
      let b := ba.get! i
      cs := cs.push (nibbleChar (b >>> 4))
      cs := cs.push (nibbleChar (b &&& 0xF))
    return String.ofList cs.toList

private def parsePubkey (s : String) : Option Pubkey := do
  let ba ← decodeHex s
  if ba.size != 32 then none
  else some (byteArrayReadPubkey ba 0)

private def parseU64 (s : String) : Option UInt64 :=
  s.toNat?.map UInt64.ofNat

private def parseI64AsU64 (s : String) : Option UInt64 :=
  if s.startsWith "-" then
    let rest := (s.drop 1).toString
    rest.toNat?.map fun n => (0 : UInt64) - UInt64.ofNat n
  else
    s.toNat?.map UInt64.ofNat

private def readU16LE (b : ByteArray) (off : Nat) : Nat :=
  (b.get! off).toNat ||| ((b.get! (off + 1)).toNat <<< 8)

private def readU32LE (b : ByteArray) (off : Nat) : Nat :=
  (b.get! off).toNat |||
  ((b.get! (off + 1)).toNat <<< 8) |||
  ((b.get! (off + 2)).toNat <<< 16) |||
  ((b.get! (off + 3)).toNat <<< 24)

private def readU64LE (b : ByteArray) (off : Nat) : Nat :=
  (readU32LE b off) ||| ((readU32LE b (off + 4)) <<< 32)

private structure LoadedElf where
  name       : String
  pid        : Pubkey
  textBytes  : ByteArray
  rodata     : ByteArray
  rodataBase : UInt64
  textBase   : UInt64

private def parseElfBytes (name : String) (pid : Pubkey) (elf : ByteArray) : Except String LoadedElf := do
  if elf.size < 64 then throw s!"{name}: ELF too small ({elf.size})"
  let eEntry := UInt64.ofNat (readU64LE elf 24)
  let ePhoff := readU64LE elf 32
  let ePhentsize := readU16LE elf 54
  let ePhnum := readU16LE elf 56
  let mut textBytes := ByteArray.empty
  let mut textBase : UInt64 := eEntry
  let mut rodata := ByteArray.empty
  let mut rodataBase : UInt64 := 0
  for i in [0:ePhnum] do
    let off := ePhoff + i * ePhentsize
    if off + 56 > elf.size then throw s!"{name}: PHDR {i} OOB"
    let pType := readU32LE elf off
    let pFlags := readU32LE elf (off + 4)
    let pOffset := readU64LE elf (off + 8)
    let pVaddr := UInt64.ofNat (readU64LE elf (off + 16))
    let pFilesz := readU64LE elf (off + 32)
    if pType == 1 then -- PT_LOAD
      if pOffset + pFilesz > elf.size then throw s!"{name}: segment {i} OOB"
      let seg := elf.extract pOffset (pOffset + pFilesz)
      if (pFlags &&& 1) != 0 then -- PF_X -> .text
        textBytes := seg
        textBase := pVaddr
      else -- .rodata
        rodata := seg
        rodataBase := pVaddr
  if textBytes.isEmpty then throw s!"{name}: no executable PT_LOAD segment"
  return { name, pid, textBytes, rodata, rodataBase, textBase }

private def formatErr (rc : UInt64) : String :=
  if rc == Err.customBase then "ERR:Custom(0)"
  else if rc < 0x100000000 then s!"ERR:Custom({rc.toNat})"
  else if rc == Err.invalidArgument then "ERR:InvalidArgument"
  else if rc == Err.invalidInstructionData then "ERR:InvalidInstructionData"
  else if rc == Err.invalidAccountData then "ERR:InvalidAccountData"
  else if rc == Err.accountDataTooSmall then "ERR:AccountDataTooSmall"
  else if rc == Err.insufficientFunds then "ERR:InsufficientFunds"
  else if rc == Err.incorrectProgramId then "ERR:IncorrectProgramId"
  else if rc == Err.missingRequiredSignature then "ERR:MissingRequiredSignature"
  else if rc == Err.accountAlreadyInitialized then "ERR:AccountAlreadyInitialized"
  else if rc == Err.uninitializedAccount then "ERR:UninitializedAccount"
  else if rc == Err.notEnoughAccountKeys then "ERR:NotEnoughAccountKeys"
  else if rc == Err.accountBorrowFailed then "ERR:AccountBorrowFailed"
  else if rc == Err.maxSeedLengthExceeded then "ERR:MaxSeedLengthExceeded"
  else if rc == Err.invalidSeeds then "ERR:InvalidSeeds"
  else if rc == Err.borshIoError then "ERR:BorshIoError"
  else if rc == Err.accountNotRentExempt then "ERR:AccountNotRentExempt"
  else if rc == Err.unsupportedSysvar then "ERR:UnsupportedSysvar"
  else if rc == Err.illegalOwner then "ERR:IllegalOwner"
  else if rc == Err.maxAccountsDataAlloc then "ERR:MaxAccountsDataAllocationsExceeded"
  else if rc == Err.invalidRealloc then "ERR:InvalidRealloc"
  else if rc == Err.arithmeticOverflow then "ERR:ArithmeticOverflow"
  else s!"ERR:Raw({rc.toNat})"

private def formatFault : V3Fault → String
  | .accessViolation dir addr sz =>
    let d := match dir with | .load => "load" | .store => "store"
    s!"FAULT:AccessViolation({d},0x{String.ofList (Nat.toDigits 16 addr.toNat)},{sz})"
  | .exceededMaxInstructions => "FAULT:ExceededMaxInstructions"
  | .computationalBudgetExceeded => "FAULT:ComputationalBudgetExceeded"
  | .divideByZero => "FAULT:DivideByZero"
  | .callDepthExceeded => "FAULT:CallDepthExceeded"
  | .callOutsideTextSegment addr => s!"FAULT:CallOutsideText(0x{String.ofList (Nat.toDigits 16 addr.toNat)})"
  | .invalidJumpTarget => "FAULT:InvalidJumpTarget"
  | .unknownSyscall sym => s!"FAULT:UnknownSyscall({sym})"
  | .decodeError _ => "FAULT:DecodeError"

private def buildChain (acctsMap : Std.HashMap Pubkey ChainAcct) (slot unixTs : UInt64) : Chain :=
  { accts := fun k =>
      match acctsMap.get? k with
      | some a => if a.key == k then some a else none
      | none => none
    slot := slot
    unixTimestamp := unixTs
    keysConsistent := by
      intro k a h
      cases hm : acctsMap.get? k with
      | none => rw [hm] at h; cases h
      | some a' =>
        rw [hm] at h
        by_cases heq : a'.key = k
        · simp [heq] at h; subst h; exact heq
        · simp [heq] at h }

private def overlayRodata (baseMem : UInt64 → UInt8) (roBase : UInt64) (ro : ByteArray) : UInt64 → UInt8 :=
  if ro.size == 0 then baseMem
  else fun addr =>
    if roBase.toNat ≤ addr.toNat && addr.toNat < roBase.toNat + ro.size then
      ro.get! (addr.toNat - roBase.toNat)
    else baseMem addr

private def runLoadedElf (elf : LoadedElf) (sPre : SvmState) (inputLen : Nat) (budget : Nat := SOLANA_MAX_TX_CU) :
    V3MachineState :=
  let mem0 := overlayRodata sPre.mem elf.rodataBase elf.rodata
  let inp : Input :=
    { ptr := ACC_MEM_LO
      initMem := mem0
      initStackSp := 0x200001000
      rodataBase := elf.rodataBase
      hostState := sPre.toMeta }
  let regions := defaultRegions elf.rodataBase elf.rodata.size 0x200000000 (64 * 4096) 0x300000000 32768 ACC_MEM_LO inputLen
  let vs0 := initV3State elf.textBase regions (fun _ _ => 0) budget inp
  v3MachineRunFast elf.textBytes budget vs0

private def handleLine (elfs : List LoadedElf) (line : String) : String :=
  let toks := (line.splitOn " ").filter (fun s => !s.isEmpty) |>.toArray
  if toks.size < 6 then
    "HARNESS_ERR:too_few_tokens"
  else
    let progName := toks[0]!
    match elfs.find? (fun e => e.name == progName), parsePubkey toks[1]!, parseU64 toks[2]!,
          parseI64AsU64 toks[3]!, decodeHex toks[4]!, toks[5]!.toNat? with
    | some elf, some progId, some slot, some unixTs, some ixData, some nAccts =>
      if toks.size != 6 + nAccts * 7 then
        s!"HARNESS_ERR:token_count_mismatch:{toks.size}_vs_{6 + nAccts * 7}"
      else Id.run do
        let mut acctsMap : Std.HashMap Pubkey ChainAcct := {}
        let mut metasRev : List TxAccMeta := []
        let mut signersRev : List Pubkey := []
        let mut keysRev : List Pubkey := []
        let mut ok := true
        for idx in [0:nAccts] do
          let base := 6 + idx * 7
          match parsePubkey toks[base]!, parsePubkey toks[base + 1]!,
                parseU64 toks[base + 2]!, decodeHex toks[base + 6]! with
          | some key, some owner, some lamports, some data =>
            let isSigner := toks[base + 3]! == "1"
            let isWritable := toks[base + 4]! == "1"
            let isExec := toks[base + 5]! == "1"
            if !acctsMap.contains key then
              acctsMap := acctsMap.insert key
                { key := key, owner := owner, lamports := lamports, data := data, executable := isExec }
            metasRev := { key := key, isWritable := isWritable } :: metasRev
            if isSigner then signersRev := key :: signersRev
            keysRev := key :: keysRev
          | _, _, _, _ =>
            ok := false
        if !ok then
          return "HARNESS_ERR:bad_acct_field"
        let metas := metasRev.reverse
        let signers := signersRev.reverse
        let keys := keysRev.reverse
        let c := buildChain acctsMap slot unixTs
        let specs := txAccSpecs c metas signers
        let inputLen := 8 + totalAccsBytes specs + 8 + ixData.size + 32
        let mut sPre := serializeTx c metas signers ixData progId
        -- Link all loaded ELFs as CPI callees executing their real ELF bytes on V3Machine!
        for callee in elfs do
          sPre := withCalleeLinkedCpi sPre callee.pid (fun st =>
            let vsC := runLoadedElf callee st (2 * 1024 * 1024) 200000
            match vsC.status with
            | .halted =>
              let st' := SvmState.ofMemMeta vsC.mem vsC.host
              .ok (vsC.regs Reg.r0) st'
            | _ => .err 1 st)
        let vsEnd := runLoadedElf elf sPre inputLen SOLANA_MAX_TX_CU
        match vsEnd.status with
        | .halted =>
          let rc := vsEnd.regs Reg.r0
          if rc == 0 then
            let sPost := SvmState.ofMemMeta vsEnd.mem vsEnd.host
            let cPost := commitTx c metas signers sPost
            let mut parts : Array String := #[s!"OK {keys.length}"]
            for k in keys do
              let a := cPost.acctOrEmpty k
              parts := parts.push s!"{a.lamports.toNat} {encodeHex a.data}"
            return String.intercalate " " parts.toList
          else
            return s!"{formatErr rc} 0"
        | .fault f =>
          return s!"{formatFault f} 0"
        | .running =>
          return "FAULT:StepBudgetExhausted 0"
    | none, _, _, _, _, _ => s!"HARNESS_ERR:unloaded_prog:{progName}"
    | _, _, _, _, _, _ => "HARNESS_ERR:parse_header"

private partial def loop (elfs : List LoadedElf) (stdin stdout : IO.FS.Stream) : IO UInt32 := do
  let line ← stdin.getLine
  if line.isEmpty then return 0
  let trimmed := line.trimAscii.toString
  if !trimmed.isEmpty then
    stdout.putStrLn (handleLine elfs trimmed)
    stdout.flush
  loop elfs stdin stdout

def main (args : List String) : IO UInt32 := do
  let mut elfs : List LoadedElf := []
  let mut i := 0
  let argArr := args.toArray
  while i < argArr.size do
    if argArr[i]! == "--prog" && i + 1 < argArr.size then
      let spec := argArr[i + 1]!
      let parts := spec.splitOn "="
      match parts with
      | [name, hex, path] =>
        match parsePubkey hex with
        | some pk =>
          let raw ← IO.FS.readBinFile path
          match parseElfBytes name pk raw with
          | .ok e => elfs := elfs ++ [e]
          | .error err =>
            IO.eprintln s!"bad ELF {path}: {err}"
            return 2
        | none =>
          IO.eprintln s!"bad pubkey {hex}"
          return 2
      | _ =>
        IO.eprintln s!"bad --prog {spec}"
        return 2
      i := i + 2
    else
      i := i + 1
  loop elfs (← IO.getStdin) (← IO.getStdout)
