// The ten curve operations: Agave's crate (solana-bn254 3.2.1) and here, over well-formed and altered encodings.
use lean_svm_jit::crypto_ext as j;
use solana_bn254::{compression::prelude::*, prelude::*, versioned::*};
use std::collections::BTreeMap;
struct R(u64);
impl R { fn n(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 11 }
 fn to(&mut self, n: u64) -> u64 { self.n() % n }
 fn b(&mut self, n: usize) -> Vec<u8> { (0..n).map(|_| self.n() as u8).collect() } }
fn swap(v: &[u8], c: usize) -> Vec<u8> { v.chunks(c).flat_map(|x| x.iter().rev().copied().collect::<Vec<_>>()).collect() }
const Q: [u8; 32] = [0x30,0x64,0x4e,0x72,0xe1,0x31,0xa0,0x29,0xb8,0x50,0x45,0xb6,0x81,0x81,0x58,0x5d,0x97,0x81,0x6a,0x91,0x68,0x71,0xca,0x8d,0x3c,0x20,0x8c,0x16,0xd8,0x7c,0xfd,0x47];
fn x(r: &mut R) -> Vec<u8> { let mut v = match r.to(8) { 0 => vec![0; 32], 1 => { let mut v = vec![0; 32]; v[31] = r.to(20) as u8; v } 2 => { let mut v = Q.to_vec(); v[31] = v[31].wrapping_add(3).wrapping_sub(r.to(6) as u8); v } _ => r.b(32) }; if r.to(9) > 0 { v[0] &= 0x1f } v }
// big-endian points
fn g1(r: &mut R) -> Vec<u8> { if r.to(10) == 0 { return vec![0; 64] } loop { let mut c = x(r); c[0] &= 0x3f; c[0] |= (r.to(2) as u8) << 7; if let Ok(p) = alt_bn128_g1_decompress_be(&c) { return p.to_vec() } } }
fn g2(r: &mut R, sub: bool) -> Vec<u8> { if r.to(10) == 0 { return vec![0; 128] }
 let gen = [0x19u8,0x8e,0x93,0x93,0x92,0x0d,0x48,0x3a,0x72,0x60,0xbf,0xb7,0x31,0xfb,0x5d,0x25,0xf1,0xaa,0x49,0x33,0x35,0xa9,0xe7,0x12,0x97,0xe4,0x85,0xb7,0xae,0xf3,0x12,0xc2,0x18,0x00,0xde,0xef,0x12,0x1f,0x1e,0x76,0x42,0x6a,0x00,0x66,0x5e,0x5c,0x44,0x79,0x67,0x43,0x22,0xd4,0xf7,0x5e,0xda,0xdd,0x46,0xde,0xbd,0x5c,0xd9,0x92,0xf6,0xed];
 loop { let mut c = if sub { gen.to_vec() } else { [x(r), x(r)].concat() }; c[0] &= 0x3f; c[0] |= (r.to(2) as u8) << 7;
  if let Ok(p) = alt_bn128_g2_decompress_be(&c) { if sub { let k = r.b(32); let m = alt_bn128_versioned_g2_multiplication(VersionedG2Multiplication::V0, &[p.to_vec(), k].concat(), Endianness::BE).unwrap(); return m } return p.to_vec() } } }
fn alter(r: &mut R, v: &mut [u8], tops: &[usize]) -> &'static str { let t = tops[r.to(tops.len() as u64) as usize];
 match r.to(12) { 0 => { v[t] |= 0x80; "sign bit" } 1 => { v[t] |= 0x40; "infinity bit" } 2 => { v[t] |= 0xc0; "both bits" } 3 => { let i = r.to(v.len() as u64) as usize; v[i] ^= 1 << r.to(8); "one bit" }
  4 => { let mut c = 0u16; for i in (0..32).rev() { c += v[t + i] as u16 + Q[i] as u16; v[t + i] = c as u8; c >>= 8 } "plus q" } 5 => { let i = r.to((v.len() / 32) as u64) as usize * 32; v[i..i + 32].fill(0); "zero part" } _ => "" } }
fn main() { let a: Vec<u64> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect(); let mut r = R(a[0]); let end = std::time::Instant::now() + std::time::Duration::from_secs(a[1]);
 let (mut n, mut ok, mut d) = (0u64, BTreeMap::new(), BTreeMap::<(&str, &str, &str, &str), (u64, String)>::new());
 while std::time::Instant::now() < end { n += 1; let be = r.to(2) == 0; let e = || if be { Endianness::BE } else { Endianness::LE };
  let op = ["g1_add", "g1_mul", "g2_add", "g2_mul", "pairing", "g1_compress", "g1_decompress", "g2_compress", "g2_decompress"][r.to(9) as usize];
  let sub = r.to(4) > 0;
  let (mut v, tops, c): (Vec<u8>, &[usize], usize) = match op { "g1_add" => { let p = g1(&mut r); let q = if r.to(5) == 0 { p.clone() } else { g1(&mut r) }; ([p, q].concat(), &[0, 32, 64, 96], 32) } "g1_mul" => ([g1(&mut r), r.b(32)].concat(), &[0, 32, 32], 32),
   "g2_add" => { let p = g2(&mut r, sub); let q = if r.to(5) == 0 { p.clone() } else { g2(&mut r, sub) }; ([p, q].concat(), &[0, 64, 64, 96, 128, 192], 64) } "g2_mul" => ([g2(&mut r, sub), r.b(32)].concat(), &[0, 64, 64, 96], 64),
   "pairing" => { let mut v = vec![]; for _ in 0..r.to(3) { let p = g1(&mut r); let mut q = p.clone(); if p[32..] != [0; 32] { let mut b = 0i16; for i in (0..32).rev() { let s = Q[i] as i16 - p[32 + i] as i16 - b; b = (s < 0) as i16; q[32 + i] = s as u8 } } let g = g2(&mut r, sub); v.extend(p); v.extend(&g); v.extend(q); v.extend(&g) } (v, &[0, 32, 64, 128, 128, 160], 0) }
   "g1_compress" => (g1(&mut r), &[0, 32, 32], 32), "g1_decompress" => ([x(&mut r)].concat(), &[0], 32), "g2_compress" => (g2(&mut r, sub), &[0, 64, 64, 96], 64), _ => ([x(&mut r), x(&mut r)].concat(), &[0, 0, 32], 64) };
  let how = if v.is_empty() { "" } else { alter(&mut r, &mut v, tops) };
  if !be { v = match op { "pairing" => v.chunks(192).flat_map(|p| [swap(&p[..64], 32), swap(&p[64..], 64)].concat()).collect(), "g2_mul" => [swap(&v[..128], 64), swap(&v[128..], 32)].concat(), _ => swap(&v, c) } }
  let (w, h): (Option<Vec<u8>>, Option<Vec<u8>>) = match op {
   "g1_add" => (alt_bn128_versioned_g1_addition(VersionedG1Addition::V0, &v, e()).ok(), j::alt_bn128_g1_add(&v, be).map(|x| x.to_vec())),
   "g1_mul" => (alt_bn128_versioned_g1_multiplication(VersionedG1Multiplication::V1, &v, e()).ok(), j::alt_bn128_g1_mul(&v, be).map(|x| x.to_vec())),
   "g2_add" => (alt_bn128_versioned_g2_addition(VersionedG2Addition::V0, &v, e()).ok(), j::alt_bn128_g2_add(&v, be).map(|x| x.to_vec())),
   "g2_mul" => (alt_bn128_versioned_g2_multiplication(VersionedG2Multiplication::V0, &v, e()).ok(), j::alt_bn128_g2_mul(&v, be).map(|x| x.to_vec())),
   "pairing" => (alt_bn128_versioned_pairing(VersionedPairing::V1, &v, e()).ok(), j::alt_bn128_pairing(&v, be).map(|x| x.to_vec())),
   "g1_compress" => (if be { alt_bn128_g1_compress_be(&v) } else { alt_bn128_g1_compress_le(&v) }.ok().map(|x| x.to_vec()), j::alt_bn128_g1_compress(&v, be).map(|x| x.to_vec())),
   "g1_decompress" => (if be { alt_bn128_g1_decompress_be(&v) } else { alt_bn128_g1_decompress_le(&v) }.ok().map(|x| x.to_vec()), j::alt_bn128_g1_decompress(&v, be).map(|x| x.to_vec())),
   "g2_compress" => (if be { alt_bn128_g2_compress_be(&v) } else { alt_bn128_g2_compress_le(&v) }.ok().map(|x| x.to_vec()), j::alt_bn128_g2_compress(&v, be).map(|x| x.to_vec())),
   _ => (if be { alt_bn128_g2_decompress_be(&v) } else { alt_bn128_g2_decompress_le(&v) }.ok().map(|x| x.to_vec()), j::alt_bn128_g2_decompress(&v, be).map(|x| x.to_vec())) };
  let k = ok.entry((op, how)).or_insert((0u64, 0u64)); if w.is_some() { k.0 += 1 } else { k.1 += 1 }
  if w != h { let kind = match (&w, &h) { (Some(_), None) => "mainnet answers, here refused", (None, Some(_)) => "mainnet refuses, here answered", _ => "other value" };
   d.entry((op, how, kind, if sub || !op.starts_with("g2") { "" } else { "any curve point" })).or_insert((0, format!("be={be} {v:02x?}"))).0 += 1 } }
 println!("{n} cases; (answered, refused) on mainnet's code: {ok:?}"); for (k, v) in d { println!("DIFF {k:?} {} e.g. {}", v.0, &v.1[..v.1.len().min(if a.len() > 2 { 9999 } else { 60 })]) } }
