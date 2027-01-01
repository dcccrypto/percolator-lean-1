import LeanSVM
import LeanSVM.Compiler.CertifyDriver
set_option autoImplicit false
namespace LeanSVM.Lane.Chain6x4
open LeanSVM

@[noinline] def f6 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 601 then
    storeU64 p 24 s
  if w == 602 then
    storeU64 p 32 s
  if w == 603 then
    storeU64 p 40 s
  if w == 604 then
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f5 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 501 then
    s ← f6 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 502 then
    s ← f6 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 503 then
    s ← f6 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 504 then
    s ← f6 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f4 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 401 then
    s ← f5 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 402 then
    s ← f5 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 403 then
    s ← f5 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 404 then
    s ← f5 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f3 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 301 then
    s ← f4 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 302 then
    s ← f4 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 303 then
    s ← f4 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 304 then
    s ← f4 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f2 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 201 then
    s ← f3 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 202 then
    s ← f3 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 203 then
    s ← f3 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 204 then
    s ← f3 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f1 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 101 then
    s ← f2 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 102 then
    s ← f2 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 103 then
    s ← f2 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 104 then
    s ← f2 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f0 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1 then
    s ← f1 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2 then
    s ← f1 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 3 then
    s ← f1 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 4 then
    s ← f1 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

def entry (input : Ptr) : SolanaM Unit := do
  let a ← loadU8 input 0
  let r ← f0 input a.toUInt64 a.toUInt64 a.toUInt64
  storeU64 input 8 r
end LeanSVM.Lane.Chain6x4

namespace LeanSVM.Lane.Chain7x4
open LeanSVM

@[noinline] def f7 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 701 then
    storeU64 p 24 s
  if w == 702 then
    storeU64 p 32 s
  if w == 703 then
    storeU64 p 40 s
  if w == 704 then
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f6 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 601 then
    s ← f7 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 602 then
    s ← f7 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 603 then
    s ← f7 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 604 then
    s ← f7 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f5 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 501 then
    s ← f6 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 502 then
    s ← f6 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 503 then
    s ← f6 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 504 then
    s ← f6 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f4 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 401 then
    s ← f5 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 402 then
    s ← f5 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 403 then
    s ← f5 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 404 then
    s ← f5 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f3 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 301 then
    s ← f4 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 302 then
    s ← f4 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 303 then
    s ← f4 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 304 then
    s ← f4 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f2 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 201 then
    s ← f3 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 202 then
    s ← f3 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 203 then
    s ← f3 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 204 then
    s ← f3 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f1 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 101 then
    s ← f2 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 102 then
    s ← f2 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 103 then
    s ← f2 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 104 then
    s ← f2 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f0 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1 then
    s ← f1 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2 then
    s ← f1 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 3 then
    s ← f1 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 4 then
    s ← f1 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

def entry (input : Ptr) : SolanaM Unit := do
  let a ← loadU8 input 0
  let r ← f0 input a.toUInt64 a.toUInt64 a.toUInt64
  storeU64 input 8 r
end LeanSVM.Lane.Chain7x4

namespace LeanSVM.Lane.Chain8x4
open LeanSVM

@[noinline] def f8 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 801 then
    storeU64 p 24 s
  if w == 802 then
    storeU64 p 32 s
  if w == 803 then
    storeU64 p 40 s
  if w == 804 then
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f7 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 701 then
    s ← f8 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 702 then
    s ← f8 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 703 then
    s ← f8 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 704 then
    s ← f8 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f6 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 601 then
    s ← f7 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 602 then
    s ← f7 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 603 then
    s ← f7 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 604 then
    s ← f7 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f5 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 501 then
    s ← f6 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 502 then
    s ← f6 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 503 then
    s ← f6 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 504 then
    s ← f6 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f4 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 401 then
    s ← f5 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 402 then
    s ← f5 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 403 then
    s ← f5 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 404 then
    s ← f5 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f3 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 301 then
    s ← f4 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 302 then
    s ← f4 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 303 then
    s ← f4 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 304 then
    s ← f4 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f2 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 201 then
    s ← f3 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 202 then
    s ← f3 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 203 then
    s ← f3 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 204 then
    s ← f3 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f1 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 101 then
    s ← f2 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 102 then
    s ← f2 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 103 then
    s ← f2 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 104 then
    s ← f2 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f0 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1 then
    s ← f1 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2 then
    s ← f1 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 3 then
    s ← f1 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 4 then
    s ← f1 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

def entry (input : Ptr) : SolanaM Unit := do
  let a ← loadU8 input 0
  let r ← f0 input a.toUInt64 a.toUInt64 a.toUInt64
  storeU64 input 8 r
end LeanSVM.Lane.Chain8x4

namespace LeanSVM.Lane.Chain9x4
open LeanSVM

@[noinline] def f9 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 901 then
    storeU64 p 24 s
  if w == 902 then
    storeU64 p 32 s
  if w == 903 then
    storeU64 p 40 s
  if w == 904 then
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f8 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 801 then
    s ← f9 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 802 then
    s ← f9 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 803 then
    s ← f9 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 804 then
    s ← f9 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f7 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 701 then
    s ← f8 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 702 then
    s ← f8 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 703 then
    s ← f8 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 704 then
    s ← f8 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f6 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 601 then
    s ← f7 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 602 then
    s ← f7 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 603 then
    s ← f7 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 604 then
    s ← f7 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f5 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 501 then
    s ← f6 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 502 then
    s ← f6 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 503 then
    s ← f6 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 504 then
    s ← f6 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f4 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 401 then
    s ← f5 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 402 then
    s ← f5 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 403 then
    s ← f5 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 404 then
    s ← f5 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f3 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 301 then
    s ← f4 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 302 then
    s ← f4 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 303 then
    s ← f4 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 304 then
    s ← f4 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f2 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 201 then
    s ← f3 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 202 then
    s ← f3 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 203 then
    s ← f3 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 204 then
    s ← f3 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f1 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 101 then
    s ← f2 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 102 then
    s ← f2 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 103 then
    s ← f2 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 104 then
    s ← f2 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f0 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1 then
    s ← f1 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2 then
    s ← f1 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 3 then
    s ← f1 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 4 then
    s ← f1 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

def entry (input : Ptr) : SolanaM Unit := do
  let a ← loadU8 input 0
  let r ← f0 input a.toUInt64 a.toUInt64 a.toUInt64
  storeU64 input 8 r
end LeanSVM.Lane.Chain9x4

namespace LeanSVM.Lane.Chain10x4
open LeanSVM

@[noinline] def f10 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1001 then
    storeU64 p 24 s
  if w == 1002 then
    storeU64 p 32 s
  if w == 1003 then
    storeU64 p 40 s
  if w == 1004 then
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f9 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 901 then
    s ← f10 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 902 then
    s ← f10 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 903 then
    s ← f10 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 904 then
    s ← f10 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f8 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 801 then
    s ← f9 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 802 then
    s ← f9 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 803 then
    s ← f9 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 804 then
    s ← f9 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f7 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 701 then
    s ← f8 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 702 then
    s ← f8 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 703 then
    s ← f8 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 704 then
    s ← f8 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f6 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 601 then
    s ← f7 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 602 then
    s ← f7 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 603 then
    s ← f7 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 604 then
    s ← f7 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f5 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 501 then
    s ← f6 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 502 then
    s ← f6 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 503 then
    s ← f6 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 504 then
    s ← f6 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f4 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 401 then
    s ← f5 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 402 then
    s ← f5 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 403 then
    s ← f5 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 404 then
    s ← f5 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f3 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 301 then
    s ← f4 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 302 then
    s ← f4 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 303 then
    s ← f4 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 304 then
    s ← f4 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f2 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 201 then
    s ← f3 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 202 then
    s ← f3 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 203 then
    s ← f3 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 204 then
    s ← f3 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f1 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 101 then
    s ← f2 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 102 then
    s ← f2 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 103 then
    s ← f2 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 104 then
    s ← f2 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f0 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1 then
    s ← f1 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2 then
    s ← f1 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 3 then
    s ← f1 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 4 then
    s ← f1 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

def entry (input : Ptr) : SolanaM Unit := do
  let a ← loadU8 input 0
  let r ← f0 input a.toUInt64 a.toUInt64 a.toUInt64
  storeU64 input 8 r
end LeanSVM.Lane.Chain10x4

namespace LeanSVM.Lane.Chain12x4
open LeanSVM

@[noinline] def f12 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1201 then
    storeU64 p 24 s
  if w == 1202 then
    storeU64 p 32 s
  if w == 1203 then
    storeU64 p 40 s
  if w == 1204 then
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f11 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1101 then
    s ← f12 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1102 then
    s ← f12 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 1103 then
    s ← f12 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 1104 then
    s ← f12 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f10 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1001 then
    s ← f11 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1002 then
    s ← f11 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 1003 then
    s ← f11 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 1004 then
    s ← f11 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f9 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 901 then
    s ← f10 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 902 then
    s ← f10 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 903 then
    s ← f10 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 904 then
    s ← f10 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f8 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 801 then
    s ← f9 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 802 then
    s ← f9 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 803 then
    s ← f9 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 804 then
    s ← f9 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f7 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 701 then
    s ← f8 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 702 then
    s ← f8 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 703 then
    s ← f8 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 704 then
    s ← f8 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f6 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 601 then
    s ← f7 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 602 then
    s ← f7 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 603 then
    s ← f7 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 604 then
    s ← f7 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f5 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 501 then
    s ← f6 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 502 then
    s ← f6 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 503 then
    s ← f6 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 504 then
    s ← f6 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f4 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 401 then
    s ← f5 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 402 then
    s ← f5 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 403 then
    s ← f5 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 404 then
    s ← f5 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f3 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 301 then
    s ← f4 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 302 then
    s ← f4 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 303 then
    s ← f4 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 304 then
    s ← f4 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f2 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 201 then
    s ← f3 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 202 then
    s ← f3 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 203 then
    s ← f3 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 204 then
    s ← f3 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f1 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 101 then
    s ← f2 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 102 then
    s ← f2 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 103 then
    s ← f2 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 104 then
    s ← f2 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f0 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1 then
    s ← f1 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2 then
    s ← f1 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 3 then
    s ← f1 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 4 then
    s ← f1 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

def entry (input : Ptr) : SolanaM Unit := do
  let a ← loadU8 input 0
  let r ← f0 input a.toUInt64 a.toUInt64 a.toUInt64
  storeU64 input 8 r
end LeanSVM.Lane.Chain12x4

namespace LeanSVM.Lane.Chain24x4
open LeanSVM

@[noinline] def f24 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 2401 then
    storeU64 p 24 s
  if w == 2402 then
    storeU64 p 32 s
  if w == 2403 then
    storeU64 p 40 s
  if w == 2404 then
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f23 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 2301 then
    s ← f24 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2302 then
    s ← f24 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 2303 then
    s ← f24 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 2304 then
    s ← f24 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f22 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 2201 then
    s ← f23 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2202 then
    s ← f23 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 2203 then
    s ← f23 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 2204 then
    s ← f23 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f21 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 2101 then
    s ← f22 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2102 then
    s ← f22 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 2103 then
    s ← f22 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 2104 then
    s ← f22 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f20 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 2001 then
    s ← f21 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2002 then
    s ← f21 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 2003 then
    s ← f21 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 2004 then
    s ← f21 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f19 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1901 then
    s ← f20 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1902 then
    s ← f20 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 1903 then
    s ← f20 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 1904 then
    s ← f20 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f18 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1801 then
    s ← f19 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1802 then
    s ← f19 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 1803 then
    s ← f19 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 1804 then
    s ← f19 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f17 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1701 then
    s ← f18 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1702 then
    s ← f18 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 1703 then
    s ← f18 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 1704 then
    s ← f18 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f16 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1601 then
    s ← f17 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1602 then
    s ← f17 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 1603 then
    s ← f17 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 1604 then
    s ← f17 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f15 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1501 then
    s ← f16 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1502 then
    s ← f16 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 1503 then
    s ← f16 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 1504 then
    s ← f16 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f14 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1401 then
    s ← f15 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1402 then
    s ← f15 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 1403 then
    s ← f15 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 1404 then
    s ← f15 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f13 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1301 then
    s ← f14 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1302 then
    s ← f14 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 1303 then
    s ← f14 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 1304 then
    s ← f14 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f12 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1201 then
    s ← f13 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1202 then
    s ← f13 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 1203 then
    s ← f13 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 1204 then
    s ← f13 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f11 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1101 then
    s ← f12 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1102 then
    s ← f12 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 1103 then
    s ← f12 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 1104 then
    s ← f12 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f10 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1001 then
    s ← f11 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1002 then
    s ← f11 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 1003 then
    s ← f11 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 1004 then
    s ← f11 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f9 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 901 then
    s ← f10 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 902 then
    s ← f10 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 903 then
    s ← f10 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 904 then
    s ← f10 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f8 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 801 then
    s ← f9 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 802 then
    s ← f9 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 803 then
    s ← f9 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 804 then
    s ← f9 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f7 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 701 then
    s ← f8 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 702 then
    s ← f8 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 703 then
    s ← f8 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 704 then
    s ← f8 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f6 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 601 then
    s ← f7 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 602 then
    s ← f7 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 603 then
    s ← f7 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 604 then
    s ← f7 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f5 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 501 then
    s ← f6 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 502 then
    s ← f6 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 503 then
    s ← f6 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 504 then
    s ← f6 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f4 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 401 then
    s ← f5 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 402 then
    s ← f5 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 403 then
    s ← f5 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 404 then
    s ← f5 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f3 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 301 then
    s ← f4 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 302 then
    s ← f4 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 303 then
    s ← f4 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 304 then
    s ← f4 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f2 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 201 then
    s ← f3 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 202 then
    s ← f3 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 203 then
    s ← f3 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 204 then
    s ← f3 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f1 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 101 then
    s ← f2 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 102 then
    s ← f2 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 103 then
    s ← f2 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 104 then
    s ← f2 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f0 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1 then
    s ← f1 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2 then
    s ← f1 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 3 then
    s ← f1 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  if w == 4 then
    s ← f1 (p + 32) (x &&& 255) (y &&& 65535) z
    storeU64 p 48 s
  return s + y + z + b.toUInt64 + m.toUInt64

def entry (input : Ptr) : SolanaM Unit := do
  let a ← loadU8 input 0
  let r ← f0 input a.toUInt64 a.toUInt64 a.toUInt64
  storeU64 input 8 r
end LeanSVM.Lane.Chain24x4

namespace LeanSVM.Lane.Chain9x2
open LeanSVM

@[noinline] def f9 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 901 then
    storeU64 p 24 s
  if w == 902 then
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f8 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 801 then
    s ← f9 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 802 then
    s ← f9 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f7 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 701 then
    s ← f8 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 702 then
    s ← f8 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f6 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 601 then
    s ← f7 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 602 then
    s ← f7 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f5 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 501 then
    s ← f6 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 502 then
    s ← f6 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f4 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 401 then
    s ← f5 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 402 then
    s ← f5 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f3 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 301 then
    s ← f4 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 302 then
    s ← f4 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f2 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 201 then
    s ← f3 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 202 then
    s ← f3 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f1 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 101 then
    s ← f2 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 102 then
    s ← f2 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f0 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1 then
    s ← f1 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2 then
    s ← f1 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

def entry (input : Ptr) : SolanaM Unit := do
  let a ← loadU8 input 0
  let r ← f0 input a.toUInt64 a.toUInt64 a.toUInt64
  storeU64 input 8 r
end LeanSVM.Lane.Chain9x2

namespace LeanSVM.Lane.Chain12x2
open LeanSVM

@[noinline] def f12 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1201 then
    storeU64 p 24 s
  if w == 1202 then
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f11 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1101 then
    s ← f12 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1102 then
    s ← f12 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f10 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1001 then
    s ← f11 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1002 then
    s ← f11 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f9 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 901 then
    s ← f10 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 902 then
    s ← f10 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f8 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 801 then
    s ← f9 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 802 then
    s ← f9 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f7 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 701 then
    s ← f8 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 702 then
    s ← f8 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f6 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 601 then
    s ← f7 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 602 then
    s ← f7 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f5 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 501 then
    s ← f6 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 502 then
    s ← f6 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f4 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 401 then
    s ← f5 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 402 then
    s ← f5 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f3 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 301 then
    s ← f4 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 302 then
    s ← f4 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f2 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 201 then
    s ← f3 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 202 then
    s ← f3 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f1 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 101 then
    s ← f2 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 102 then
    s ← f2 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f0 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1 then
    s ← f1 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2 then
    s ← f1 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

def entry (input : Ptr) : SolanaM Unit := do
  let a ← loadU8 input 0
  let r ← f0 input a.toUInt64 a.toUInt64 a.toUInt64
  storeU64 input 8 r
end LeanSVM.Lane.Chain12x2

namespace LeanSVM.Lane.Chain24x2
open LeanSVM

@[noinline] def f24 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 2401 then
    storeU64 p 24 s
  if w == 2402 then
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f23 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 2301 then
    s ← f24 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2302 then
    s ← f24 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f22 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 2201 then
    s ← f23 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2202 then
    s ← f23 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f21 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 2101 then
    s ← f22 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2102 then
    s ← f22 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f20 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 2001 then
    s ← f21 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2002 then
    s ← f21 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f19 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1901 then
    s ← f20 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1902 then
    s ← f20 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f18 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1801 then
    s ← f19 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1802 then
    s ← f19 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f17 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1701 then
    s ← f18 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1702 then
    s ← f18 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f16 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1601 then
    s ← f17 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1602 then
    s ← f17 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f15 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1501 then
    s ← f16 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1502 then
    s ← f16 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f14 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1401 then
    s ← f15 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1402 then
    s ← f15 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f13 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1301 then
    s ← f14 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1302 then
    s ← f14 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f12 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1201 then
    s ← f13 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1202 then
    s ← f13 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f11 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1101 then
    s ← f12 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1102 then
    s ← f12 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f10 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1001 then
    s ← f11 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1002 then
    s ← f11 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f9 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 901 then
    s ← f10 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 902 then
    s ← f10 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f8 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 801 then
    s ← f9 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 802 then
    s ← f9 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f7 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 701 then
    s ← f8 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 702 then
    s ← f8 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f6 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 601 then
    s ← f7 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 602 then
    s ← f7 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f5 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 501 then
    s ← f6 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 502 then
    s ← f6 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f4 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 401 then
    s ← f5 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 402 then
    s ← f5 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f3 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 301 then
    s ← f4 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 302 then
    s ← f4 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f2 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 201 then
    s ← f3 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 202 then
    s ← f3 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f1 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 101 then
    s ← f2 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 102 then
    s ← f2 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f0 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1 then
    s ← f1 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2 then
    s ← f1 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  return s + y + z + b.toUInt64 + m.toUInt64

def entry (input : Ptr) : SolanaM Unit := do
  let a ← loadU8 input 0
  let r ← f0 input a.toUInt64 a.toUInt64 a.toUInt64
  storeU64 input 8 r
end LeanSVM.Lane.Chain24x2

namespace LeanSVM.Lane.Chain9x3
open LeanSVM

@[noinline] def f9 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 901 then
    storeU64 p 24 s
  if w == 902 then
    storeU64 p 32 s
  if w == 903 then
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f8 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 801 then
    s ← f9 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 802 then
    s ← f9 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 803 then
    s ← f9 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f7 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 701 then
    s ← f8 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 702 then
    s ← f8 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 703 then
    s ← f8 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f6 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 601 then
    s ← f7 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 602 then
    s ← f7 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 603 then
    s ← f7 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f5 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 501 then
    s ← f6 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 502 then
    s ← f6 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 503 then
    s ← f6 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f4 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 401 then
    s ← f5 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 402 then
    s ← f5 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 403 then
    s ← f5 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f3 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 301 then
    s ← f4 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 302 then
    s ← f4 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 303 then
    s ← f4 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f2 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 201 then
    s ← f3 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 202 then
    s ← f3 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 203 then
    s ← f3 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f1 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 101 then
    s ← f2 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 102 then
    s ← f2 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 103 then
    s ← f2 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f0 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1 then
    s ← f1 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2 then
    s ← f1 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 3 then
    s ← f1 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

def entry (input : Ptr) : SolanaM Unit := do
  let a ← loadU8 input 0
  let r ← f0 input a.toUInt64 a.toUInt64 a.toUInt64
  storeU64 input 8 r
end LeanSVM.Lane.Chain9x3

namespace LeanSVM.Lane.Chain12x3
open LeanSVM

@[noinline] def f12 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1201 then
    storeU64 p 24 s
  if w == 1202 then
    storeU64 p 32 s
  if w == 1203 then
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f11 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1101 then
    s ← f12 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1102 then
    s ← f12 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 1103 then
    s ← f12 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f10 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1001 then
    s ← f11 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 1002 then
    s ← f11 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 1003 then
    s ← f11 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f9 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 901 then
    s ← f10 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 902 then
    s ← f10 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 903 then
    s ← f10 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f8 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 801 then
    s ← f9 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 802 then
    s ← f9 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 803 then
    s ← f9 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f7 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 701 then
    s ← f8 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 702 then
    s ← f8 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 703 then
    s ← f8 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f6 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 601 then
    s ← f7 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 602 then
    s ← f7 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 603 then
    s ← f7 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f5 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 501 then
    s ← f6 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 502 then
    s ← f6 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 503 then
    s ← f6 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f4 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 401 then
    s ← f5 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 402 then
    s ← f5 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 403 then
    s ← f5 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f3 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 301 then
    s ← f4 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 302 then
    s ← f4 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 303 then
    s ← f4 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f2 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 201 then
    s ← f3 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 202 then
    s ← f3 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 203 then
    s ← f3 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f1 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 101 then
    s ← f2 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 102 then
    s ← f2 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 103 then
    s ← f2 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

@[noinline] def f0 (p x y z : UInt64) : SolanaM UInt64 := do
  let b ← loadU8 p 0
  let m ← loadU16 p 8
  let w ← loadU64 p 16
  let mut s := x
  if w == 1 then
    s ← f1 (p + 8) b.toUInt64 y z
    storeU64 p 24 s
  if w == 2 then
    s ← f1 (p + 16) x m.toUInt64 z
    storeU64 p 32 s
  if w == 3 then
    s ← f1 (p + 24) y x b.toUInt64
    storeU64 p 40 s
  return s + y + z + b.toUInt64 + m.toUInt64

def entry (input : Ptr) : SolanaM Unit := do
  let a ← loadU8 input 0
  let r ← f0 input a.toUInt64 a.toUInt64 a.toUInt64
  storeU64 input 8 r
end LeanSVM.Lane.Chain12x3
