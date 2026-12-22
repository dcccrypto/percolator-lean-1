import Percolator.Core.Dispatch
import LeanSVM.Verify.WitnessAuto

/-! Shared helpers for executable economic repros on the real `Percolator.Core.entrypoint`. -/
namespace Percolator.Hunt
open LeanSVM LeanSVM.Verify Percolator

def le64 (v : UInt64) : List UInt8 :=
  (List.range 8).map fun i => ((v >>> (8 * i).toUInt64) &&& 0xFF).toUInt8

def pk (p : Pubkey) : List UInt8 := le64 p.w0 ++ le64 p.w1 ++ le64 p.w2 ++ le64 p.w3

/-- `n` zero bytes with each `(off, bytes)` patch written in order. -/
def patch (n : Nat) (ps : List (Nat × List UInt8)) : ByteArray :=
  ⟨ps.foldl (fun a (o, bs) => (bs.zip (List.range bs.length)).foldl (fun a' (b, i) => a'.set! (o + i) b) a)
    (Array.replicate n 0)⟩

def u64s (ps : List (Nat × UInt64)) : List (Nat × List UInt8) := ps.map fun (o, v) => (o, le64 v)

def runIx (pid : Pubkey) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) :
    UInt64 × Chain :=
  let (rc, post) := Percolator.Core.entrypoint ACC_MEM_LO (serializeTx c ms sg ix pid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

def mkt? (c : Chain) (k : Pubkey) : Market := Market.readBytes (c.acctOrEmpty k).data
def dex? (c : Chain) (k : Pubkey) : Dex := Dex.readBytes (c.acctOrEmpty k).data
def hdr? (c : Chain) (k : Pubkey) : PortfolioHeader := PortfolioHeader.readBytes (c.acctOrEmpty k).data
def leg? (c : Chain) (k : Pubkey) (j : Nat) : Leg := portfolioLayout.readSlotBytes (c.acctOrEmpty k).data j

end Percolator.Hunt
