import LeanSVM
import LeanSVM.Verify.World
import LeanSVM.Verify.CalleeLink
import Percolator.EvilMatcher
import Percolator.Matcher
import Percolator.LimitMatcher
import Percolator.OracleAdapter
import Percolator.EwmaOracle
import Percolator.OracleAmmMatcher
import Percolator.GovernanceModule
import Percolator.IncentivesModule
import Percolator.InsuranceModule
import Percolator.RewardModule
import Percolator.PercolatorVault
import Percolator.Core.Dispatch

open LeanSVM
open LeanSVM.Verify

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

private def lookupEntry (name : String) : Option (Ptr → SvmState → UInt64 × SvmState) :=
  match name with
  | "evil_matcher"       => some Percolator.EvilMatcher.entrypoint
  | "matcher"            => some Percolator.Matcher.entrypoint
  | "limit_matcher"      => some Percolator.LimitMatcher.entrypoint
  | "oracle_adapter"     => some Percolator.OracleAdapter.entrypoint
  | "ewma_oracle"        => some Percolator.EwmaOracle.entrypoint
  | "oracle_amm_matcher" => some Percolator.OracleAmmMatcher.entrypoint
  | "governance_module"  => some Percolator.GovernanceModule.entrypoint
  | "incentives_module"  => some Percolator.IncentivesModule.entrypoint
  | "insurance_module"   => some Percolator.InsuranceModule.entrypoint
  | "reward_module"      => some Percolator.RewardModule.entrypoint
  | "percolator_vault"   => some Percolator.PercolatorVault.entrypoint
  | "core"               => some Percolator.Core.entrypoint
  | _                    => none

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

private def handleLine (linkedProgs : List (Pubkey × (Ptr → SvmState → UInt64 × SvmState)))
    (line : String) : String :=
  let toks := (line.splitOn " ").filter (fun s => !s.isEmpty) |>.toArray
  if toks.size < 6 then
    "HARNESS_ERR:too_few_tokens"
  else
    let progName := toks[0]!
    match lookupEntry progName, parsePubkey toks[1]!, parseU64 toks[2]!,
          parseI64AsU64 toks[3]!, decodeHex toks[4]!, toks[5]!.toNat? with
    | some entry, some progId, some slot, some unixTs, some ixData, some nAccts =>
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
        let mut sPre := serializeTx c metas signers ixData progId
        for (pid, pEntry) in linkedProgs do
          sPre := withCalleeLinkedCpi sPre pid (fun st =>
            let (rc, st') := pEntry ACC_MEM_LO st
            .ok rc st')
        let (rc, sPost) := entry ACC_MEM_LO sPre
        if rc == 0 then
          let cPost := commitTx c metas signers sPost
          let mut parts : Array String := #[s!"OK {keys.length}"]
          for k in keys do
            let a := cPost.acctOrEmpty k
            parts := parts.push s!"{a.lamports.toNat} {encodeHex a.data}"
          return String.intercalate " " parts.toList
        else
          return s!"{formatErr rc} 0"
    | none, _, _, _, _, _ => s!"HARNESS_ERR:unknown_prog:{progName}"
    | _, _, _, _, _, _ => "HARNESS_ERR:parse_header"

private partial def loop (linkedProgs : List (Pubkey × (Ptr → SvmState → UInt64 × SvmState)))
    (stdin stdout : IO.FS.Stream) : IO UInt32 := do
  let line ← stdin.getLine
  if line.isEmpty then return 0
  let trimmed := line.trimAscii.toString
  if !trimmed.isEmpty then
    stdout.putStrLn (handleLine linkedProgs trimmed)
    stdout.flush
  loop linkedProgs stdin stdout

def main (args : List String) : IO UInt32 := do
  let mut linkedProgs : List (Pubkey × (Ptr → SvmState → UInt64 × SvmState)) := []
  let mut i := 0
  let argArr := args.toArray
  while i < argArr.size do
    if argArr[i]! == "--prog" && i + 1 < argArr.size then
      let spec := argArr[i + 1]!
      let parts := spec.splitOn "="
      match parts with
      | name :: hex :: _ =>
        match lookupEntry name, parsePubkey hex with
        | some e, some pk => linkedProgs := (pk, e) :: linkedProgs
        | _, _ =>
          IO.eprintln s!"bad --prog {spec}"
          return 2
      | _ =>
        IO.eprintln s!"bad --prog {spec}"
        return 2
      i := i + 2
    else
      i := i + 1
  loop linkedProgs (← IO.getStdin) (← IO.getStdout)
