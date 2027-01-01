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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

def entry (input : Ptr) : SolanaM Unit := do
  let a ← loadU8 input 0
  let r ← f0 input a.toUInt64 a.toUInt64 a.toUInt64
  storeU64 input 8 r
end LeanSVM.Lane.Chain6x4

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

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
  return s + y + z

def entry (input : Ptr) : SolanaM Unit := do
  let a ← loadU8 input 0
  let r ← f0 input a.toUInt64 a.toUInt64 a.toUInt64
  storeU64 input 8 r
end LeanSVM.Lane.Chain24x4

namespace LeanSVM.Lane.Chain12x8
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
  if w == 1205 then
    storeU64 p 56 s
  if w == 1206 then
    storeU64 p 64 s
  if w == 1207 then
    storeU64 p 72 s
  if w == 1208 then
    storeU64 p 80 s
  return s + y + z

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
  if w == 1105 then
    s ← f12 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1106 then
    s ← f12 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1107 then
    s ← f12 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1108 then
    s ← f12 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 1005 then
    s ← f11 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1006 then
    s ← f11 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1007 then
    s ← f11 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1008 then
    s ← f11 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 905 then
    s ← f10 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 906 then
    s ← f10 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 907 then
    s ← f10 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 908 then
    s ← f10 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 805 then
    s ← f9 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 806 then
    s ← f9 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 807 then
    s ← f9 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 808 then
    s ← f9 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 705 then
    s ← f8 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 706 then
    s ← f8 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 707 then
    s ← f8 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 708 then
    s ← f8 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 605 then
    s ← f7 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 606 then
    s ← f7 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 607 then
    s ← f7 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 608 then
    s ← f7 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 505 then
    s ← f6 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 506 then
    s ← f6 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 507 then
    s ← f6 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 508 then
    s ← f6 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 405 then
    s ← f5 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 406 then
    s ← f5 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 407 then
    s ← f5 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 408 then
    s ← f5 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 305 then
    s ← f4 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 306 then
    s ← f4 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 307 then
    s ← f4 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 308 then
    s ← f4 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 205 then
    s ← f3 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 206 then
    s ← f3 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 207 then
    s ← f3 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 208 then
    s ← f3 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 105 then
    s ← f2 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 106 then
    s ← f2 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 107 then
    s ← f2 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 108 then
    s ← f2 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 5 then
    s ← f1 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 6 then
    s ← f1 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 7 then
    s ← f1 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 8 then
    s ← f1 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

def entry (input : Ptr) : SolanaM Unit := do
  let a ← loadU8 input 0
  let r ← f0 input a.toUInt64 a.toUInt64 a.toUInt64
  storeU64 input 8 r
end LeanSVM.Lane.Chain12x8

namespace LeanSVM.Lane.Chain24x8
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
  if w == 2405 then
    storeU64 p 56 s
  if w == 2406 then
    storeU64 p 64 s
  if w == 2407 then
    storeU64 p 72 s
  if w == 2408 then
    storeU64 p 80 s
  return s + y + z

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
  if w == 2305 then
    s ← f24 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 2306 then
    s ← f24 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 2307 then
    s ← f24 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 2308 then
    s ← f24 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 2205 then
    s ← f23 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 2206 then
    s ← f23 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 2207 then
    s ← f23 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 2208 then
    s ← f23 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 2105 then
    s ← f22 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 2106 then
    s ← f22 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 2107 then
    s ← f22 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 2108 then
    s ← f22 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 2005 then
    s ← f21 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 2006 then
    s ← f21 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 2007 then
    s ← f21 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 2008 then
    s ← f21 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 1905 then
    s ← f20 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1906 then
    s ← f20 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1907 then
    s ← f20 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1908 then
    s ← f20 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 1805 then
    s ← f19 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1806 then
    s ← f19 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1807 then
    s ← f19 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1808 then
    s ← f19 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 1705 then
    s ← f18 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1706 then
    s ← f18 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1707 then
    s ← f18 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1708 then
    s ← f18 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 1605 then
    s ← f17 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1606 then
    s ← f17 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1607 then
    s ← f17 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1608 then
    s ← f17 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 1505 then
    s ← f16 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1506 then
    s ← f16 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1507 then
    s ← f16 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1508 then
    s ← f16 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 1405 then
    s ← f15 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1406 then
    s ← f15 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1407 then
    s ← f15 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1408 then
    s ← f15 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 1305 then
    s ← f14 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1306 then
    s ← f14 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1307 then
    s ← f14 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1308 then
    s ← f14 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 1205 then
    s ← f13 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1206 then
    s ← f13 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1207 then
    s ← f13 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1208 then
    s ← f13 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 1105 then
    s ← f12 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1106 then
    s ← f12 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1107 then
    s ← f12 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1108 then
    s ← f12 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 1005 then
    s ← f11 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1006 then
    s ← f11 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1007 then
    s ← f11 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1008 then
    s ← f11 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 905 then
    s ← f10 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 906 then
    s ← f10 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 907 then
    s ← f10 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 908 then
    s ← f10 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 805 then
    s ← f9 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 806 then
    s ← f9 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 807 then
    s ← f9 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 808 then
    s ← f9 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 705 then
    s ← f8 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 706 then
    s ← f8 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 707 then
    s ← f8 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 708 then
    s ← f8 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 605 then
    s ← f7 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 606 then
    s ← f7 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 607 then
    s ← f7 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 608 then
    s ← f7 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 505 then
    s ← f6 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 506 then
    s ← f6 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 507 then
    s ← f6 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 508 then
    s ← f6 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 405 then
    s ← f5 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 406 then
    s ← f5 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 407 then
    s ← f5 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 408 then
    s ← f5 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 305 then
    s ← f4 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 306 then
    s ← f4 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 307 then
    s ← f4 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 308 then
    s ← f4 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 205 then
    s ← f3 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 206 then
    s ← f3 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 207 then
    s ← f3 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 208 then
    s ← f3 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 105 then
    s ← f2 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 106 then
    s ← f2 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 107 then
    s ← f2 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 108 then
    s ← f2 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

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
  if w == 5 then
    s ← f1 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 6 then
    s ← f1 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 7 then
    s ← f1 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 8 then
    s ← f1 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  return s + y + z

def entry (input : Ptr) : SolanaM Unit := do
  let a ← loadU8 input 0
  let r ← f0 input a.toUInt64 a.toUInt64 a.toUInt64
  storeU64 input 8 r
end LeanSVM.Lane.Chain24x8

namespace LeanSVM.Lane.Chain24x16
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
  if w == 2405 then
    storeU64 p 56 s
  if w == 2406 then
    storeU64 p 64 s
  if w == 2407 then
    storeU64 p 72 s
  if w == 2408 then
    storeU64 p 80 s
  if w == 2409 then
    storeU64 p 88 s
  if w == 2410 then
    storeU64 p 96 s
  if w == 2411 then
    storeU64 p 104 s
  if w == 2412 then
    storeU64 p 112 s
  if w == 2413 then
    storeU64 p 120 s
  if w == 2414 then
    storeU64 p 128 s
  if w == 2415 then
    storeU64 p 136 s
  if w == 2416 then
    storeU64 p 144 s
  return s + y + z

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
  if w == 2305 then
    s ← f24 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 2306 then
    s ← f24 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 2307 then
    s ← f24 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 2308 then
    s ← f24 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 2309 then
    s ← f24 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 2310 then
    s ← f24 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 2311 then
    s ← f24 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 2312 then
    s ← f24 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 2313 then
    s ← f24 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 2314 then
    s ← f24 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 2315 then
    s ← f24 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 2316 then
    s ← f24 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 2205 then
    s ← f23 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 2206 then
    s ← f23 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 2207 then
    s ← f23 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 2208 then
    s ← f23 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 2209 then
    s ← f23 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 2210 then
    s ← f23 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 2211 then
    s ← f23 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 2212 then
    s ← f23 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 2213 then
    s ← f23 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 2214 then
    s ← f23 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 2215 then
    s ← f23 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 2216 then
    s ← f23 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 2105 then
    s ← f22 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 2106 then
    s ← f22 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 2107 then
    s ← f22 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 2108 then
    s ← f22 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 2109 then
    s ← f22 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 2110 then
    s ← f22 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 2111 then
    s ← f22 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 2112 then
    s ← f22 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 2113 then
    s ← f22 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 2114 then
    s ← f22 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 2115 then
    s ← f22 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 2116 then
    s ← f22 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 2005 then
    s ← f21 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 2006 then
    s ← f21 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 2007 then
    s ← f21 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 2008 then
    s ← f21 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 2009 then
    s ← f21 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 2010 then
    s ← f21 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 2011 then
    s ← f21 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 2012 then
    s ← f21 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 2013 then
    s ← f21 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 2014 then
    s ← f21 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 2015 then
    s ← f21 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 2016 then
    s ← f21 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 1905 then
    s ← f20 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1906 then
    s ← f20 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1907 then
    s ← f20 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1908 then
    s ← f20 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 1909 then
    s ← f20 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 1910 then
    s ← f20 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 1911 then
    s ← f20 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 1912 then
    s ← f20 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 1913 then
    s ← f20 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 1914 then
    s ← f20 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 1915 then
    s ← f20 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 1916 then
    s ← f20 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 1805 then
    s ← f19 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1806 then
    s ← f19 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1807 then
    s ← f19 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1808 then
    s ← f19 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 1809 then
    s ← f19 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 1810 then
    s ← f19 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 1811 then
    s ← f19 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 1812 then
    s ← f19 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 1813 then
    s ← f19 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 1814 then
    s ← f19 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 1815 then
    s ← f19 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 1816 then
    s ← f19 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 1705 then
    s ← f18 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1706 then
    s ← f18 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1707 then
    s ← f18 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1708 then
    s ← f18 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 1709 then
    s ← f18 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 1710 then
    s ← f18 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 1711 then
    s ← f18 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 1712 then
    s ← f18 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 1713 then
    s ← f18 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 1714 then
    s ← f18 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 1715 then
    s ← f18 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 1716 then
    s ← f18 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 1605 then
    s ← f17 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1606 then
    s ← f17 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1607 then
    s ← f17 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1608 then
    s ← f17 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 1609 then
    s ← f17 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 1610 then
    s ← f17 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 1611 then
    s ← f17 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 1612 then
    s ← f17 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 1613 then
    s ← f17 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 1614 then
    s ← f17 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 1615 then
    s ← f17 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 1616 then
    s ← f17 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 1505 then
    s ← f16 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1506 then
    s ← f16 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1507 then
    s ← f16 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1508 then
    s ← f16 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 1509 then
    s ← f16 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 1510 then
    s ← f16 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 1511 then
    s ← f16 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 1512 then
    s ← f16 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 1513 then
    s ← f16 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 1514 then
    s ← f16 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 1515 then
    s ← f16 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 1516 then
    s ← f16 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 1405 then
    s ← f15 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1406 then
    s ← f15 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1407 then
    s ← f15 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1408 then
    s ← f15 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 1409 then
    s ← f15 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 1410 then
    s ← f15 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 1411 then
    s ← f15 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 1412 then
    s ← f15 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 1413 then
    s ← f15 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 1414 then
    s ← f15 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 1415 then
    s ← f15 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 1416 then
    s ← f15 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 1305 then
    s ← f14 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1306 then
    s ← f14 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1307 then
    s ← f14 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1308 then
    s ← f14 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 1309 then
    s ← f14 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 1310 then
    s ← f14 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 1311 then
    s ← f14 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 1312 then
    s ← f14 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 1313 then
    s ← f14 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 1314 then
    s ← f14 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 1315 then
    s ← f14 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 1316 then
    s ← f14 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 1205 then
    s ← f13 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1206 then
    s ← f13 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1207 then
    s ← f13 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1208 then
    s ← f13 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 1209 then
    s ← f13 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 1210 then
    s ← f13 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 1211 then
    s ← f13 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 1212 then
    s ← f13 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 1213 then
    s ← f13 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 1214 then
    s ← f13 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 1215 then
    s ← f13 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 1216 then
    s ← f13 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 1105 then
    s ← f12 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1106 then
    s ← f12 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1107 then
    s ← f12 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1108 then
    s ← f12 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 1109 then
    s ← f12 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 1110 then
    s ← f12 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 1111 then
    s ← f12 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 1112 then
    s ← f12 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 1113 then
    s ← f12 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 1114 then
    s ← f12 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 1115 then
    s ← f12 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 1116 then
    s ← f12 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 1005 then
    s ← f11 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 1006 then
    s ← f11 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 1007 then
    s ← f11 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 1008 then
    s ← f11 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 1009 then
    s ← f11 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 1010 then
    s ← f11 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 1011 then
    s ← f11 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 1012 then
    s ← f11 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 1013 then
    s ← f11 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 1014 then
    s ← f11 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 1015 then
    s ← f11 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 1016 then
    s ← f11 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 905 then
    s ← f10 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 906 then
    s ← f10 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 907 then
    s ← f10 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 908 then
    s ← f10 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 909 then
    s ← f10 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 910 then
    s ← f10 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 911 then
    s ← f10 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 912 then
    s ← f10 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 913 then
    s ← f10 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 914 then
    s ← f10 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 915 then
    s ← f10 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 916 then
    s ← f10 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 805 then
    s ← f9 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 806 then
    s ← f9 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 807 then
    s ← f9 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 808 then
    s ← f9 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 809 then
    s ← f9 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 810 then
    s ← f9 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 811 then
    s ← f9 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 812 then
    s ← f9 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 813 then
    s ← f9 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 814 then
    s ← f9 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 815 then
    s ← f9 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 816 then
    s ← f9 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 705 then
    s ← f8 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 706 then
    s ← f8 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 707 then
    s ← f8 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 708 then
    s ← f8 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 709 then
    s ← f8 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 710 then
    s ← f8 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 711 then
    s ← f8 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 712 then
    s ← f8 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 713 then
    s ← f8 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 714 then
    s ← f8 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 715 then
    s ← f8 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 716 then
    s ← f8 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 605 then
    s ← f7 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 606 then
    s ← f7 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 607 then
    s ← f7 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 608 then
    s ← f7 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 609 then
    s ← f7 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 610 then
    s ← f7 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 611 then
    s ← f7 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 612 then
    s ← f7 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 613 then
    s ← f7 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 614 then
    s ← f7 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 615 then
    s ← f7 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 616 then
    s ← f7 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 505 then
    s ← f6 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 506 then
    s ← f6 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 507 then
    s ← f6 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 508 then
    s ← f6 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 509 then
    s ← f6 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 510 then
    s ← f6 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 511 then
    s ← f6 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 512 then
    s ← f6 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 513 then
    s ← f6 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 514 then
    s ← f6 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 515 then
    s ← f6 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 516 then
    s ← f6 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 405 then
    s ← f5 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 406 then
    s ← f5 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 407 then
    s ← f5 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 408 then
    s ← f5 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 409 then
    s ← f5 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 410 then
    s ← f5 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 411 then
    s ← f5 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 412 then
    s ← f5 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 413 then
    s ← f5 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 414 then
    s ← f5 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 415 then
    s ← f5 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 416 then
    s ← f5 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 305 then
    s ← f4 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 306 then
    s ← f4 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 307 then
    s ← f4 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 308 then
    s ← f4 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 309 then
    s ← f4 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 310 then
    s ← f4 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 311 then
    s ← f4 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 312 then
    s ← f4 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 313 then
    s ← f4 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 314 then
    s ← f4 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 315 then
    s ← f4 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 316 then
    s ← f4 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 205 then
    s ← f3 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 206 then
    s ← f3 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 207 then
    s ← f3 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 208 then
    s ← f3 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 209 then
    s ← f3 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 210 then
    s ← f3 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 211 then
    s ← f3 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 212 then
    s ← f3 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 213 then
    s ← f3 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 214 then
    s ← f3 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 215 then
    s ← f3 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 216 then
    s ← f3 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 105 then
    s ← f2 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 106 then
    s ← f2 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 107 then
    s ← f2 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 108 then
    s ← f2 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 109 then
    s ← f2 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 110 then
    s ← f2 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 111 then
    s ← f2 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 112 then
    s ← f2 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 113 then
    s ← f2 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 114 then
    s ← f2 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 115 then
    s ← f2 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 116 then
    s ← f2 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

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
  if w == 5 then
    s ← f1 (p + 40) b.toUInt64 y z
    storeU64 p 56 s
  if w == 6 then
    s ← f1 (p + 48) x m.toUInt64 z
    storeU64 p 64 s
  if w == 7 then
    s ← f1 (p + 56) y x b.toUInt64
    storeU64 p 72 s
  if w == 8 then
    s ← f1 (p + 64) (x &&& 255) (y &&& 65535) z
    storeU64 p 80 s
  if w == 9 then
    s ← f1 (p + 72) b.toUInt64 y z
    storeU64 p 88 s
  if w == 10 then
    s ← f1 (p + 80) x m.toUInt64 z
    storeU64 p 96 s
  if w == 11 then
    s ← f1 (p + 88) y x b.toUInt64
    storeU64 p 104 s
  if w == 12 then
    s ← f1 (p + 96) (x &&& 255) (y &&& 65535) z
    storeU64 p 112 s
  if w == 13 then
    s ← f1 (p + 104) b.toUInt64 y z
    storeU64 p 120 s
  if w == 14 then
    s ← f1 (p + 112) x m.toUInt64 z
    storeU64 p 128 s
  if w == 15 then
    s ← f1 (p + 120) y x b.toUInt64
    storeU64 p 136 s
  if w == 16 then
    s ← f1 (p + 128) (x &&& 255) (y &&& 65535) z
    storeU64 p 144 s
  return s + y + z

def entry (input : Ptr) : SolanaM Unit := do
  let a ← loadU8 input 0
  let r ← f0 input a.toUInt64 a.toUInt64 a.toUInt64
  storeU64 input 8 r
end LeanSVM.Lane.Chain24x16
