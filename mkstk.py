# mkstk.py REPO memory_regions.rs: examples/stk.rs = the harness of that test file and random programs, many after each other in one engine
import sys
t = open(sys.argv[2]).read(); head = t[:t.index('/// Compares every program on both engines')].replace('//!', '//')
main = r'''
struct Rng(u64);
impl Rng {
    fn n(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 11 }
    fn to(&mut self, k: u64) -> u64 { self.n() % k.max(1) }
    fn p(&mut self, pct: u64) -> bool { self.to(100) < pct }
    fn of<T: Copy>(&mut self, v: &[T]) -> T { v[self.to(v.len() as u64) as usize] }
}
const STACK: u64 = 2 << 32;
const SIZE: u64 = 256 * 1024;
/// An address and how far offsets from it may go: mostly inside something, near a border now and then.
fn place(r: &mut Rng, lens: &[u64]) -> u64 {
    match r.to(20) {
        0..=8 => STACK.wrapping_add(r.of(&[0, 4096, 8192, 16384, 32768, 49152, 65536, 131072, SIZE - 16384, SIZE]) + r.to(160)).wrapping_sub(r.of(&[0, 0, 8, 64, 96, 128])),
        9..=10 => STACK + r.to(SIZE),
        11..=17 => { let n = r.of(&[0usize, 5, 0, 5, 0, 5, 4, 1, 2, 3]); data_at(lens, n) + r.of(&[0, 0, lens[n], r_small(n), 10 * 1024]) }
        18 => HEAP + r.to(33 * 1024),
        _ => data_at(lens, r.to(6) as usize).wrapping_sub(r.of(&[8, 16, 88, 96])),
    }
}
fn r_small(n: usize) -> u64 { [5000, 0, 0, 0, 200, 9000][n] }
fn body(r: &mut Rng, lens: &[u64], sys: bool, steps: u64, calls: &mut Vec<usize>, o: &mut Vec<Op>) {
    for _ in 0..steps {
        match r.to(if sys { 20 } else { 15 }) {
            0..=3 => { // a row of accesses from one register
                let b = r.of(&[6u8, 7, 8, 9, 10, 10, 10]); let store = r.p(55);
                let base = if b == 10 { -(r.of(&[8i64, 64, 128, 4096, 4096 - 64, 2000])) } else { r.of(&[0i64, 0, 8, 16, -16]) };
                for _ in 0..1 + r.to(5) {
                    let (w, n) = r.of(&[(0x10u8, 1i64), (0x08, 2), (0x00, 4), (0x18, 8), (0x18, 8), (0x18, 8)]);
                    let mut off = base + r.to(9) as i64 * n.max(r.of(&[1, 8]));
                    if b == 10 && off + n > 0 && !r.p(4) { off = -n }
                    let off = off as i16;
                    if store { if r.p(50) { o.push((0x62 | w, b, off, r.n() as i32 | 1)) } else { o.push((0x63 | w, b | r.to(6) as u8 * 16, off, 0)) } }
                    else { let d = 1 + r.to(4) as u8; o.push((0x61 | w, d | b << 4, off, 0)); o.push((0xaf, 0x50 - 0x50 + 5 | d << 4, 0, 0)); o.push((0x67, 5, 0, 1)) }
                }
            }
            4..=6 => { let b = 6 + r.to(3) as u8; o.extend(lddw(b, place(r, lens))) }
            7 => { o.push((0xbf, 9 | 0xa0, 0, 0)); o.push((0x07, 9, 0, r.of(&[-4096, -8, -4088, 4096, 0, 8, 4088, -8192, 16384, 12288]))) }
            8 => { let b = 6 + r.to(4) as u8; o.push((0x07, b, 0, r.of(&[8, -8, 16, 64, 4096, -4096, 16384]))) }
            9..=10 => { o.push((0xb7, 1, 0, r.of(&[0, 1, 2, 3, 4, 8, 20, 61, 62, 63, 64]))); calls.push(o.len()); o.push((0x85, 0x10, 0, 0)) }
            11 => { o.push((r.of(&[0x55u8, 0x15, 0x25, 0xa5]), 5, 1, r.of(&[0, 1, 1000]))); o.push((0x07, 5, 0, 77)) }
            12..=14 => { let d = r.to(6) as u8; o.push((r.of(&[0x07u8, 0xa7, 0x47, 0x27, 0xb7]), d, 0, r.n() as i32)) }
            _ => { // a syscall on two places
                let name: &[u8] = r.of(&[&b"sol_memset_"[..], b"sol_memcpy_", b"sol_memmove_", b"sol_memset_", b"sol_memcmp_", b"sol_sha256"]);
                let len = r.of(&[0, 1, 8, 32, 100, 4096, 5000, 16384, 20000]);
                if name == b"sol_sha256" {
                    o.extend(lddw(2, place(r, lens))); o.push((0x7b, 0x2a, -32, 0)); o.push((0x7a, 10, -24, r.of(&[0, 5, 32, 300])));
                    o.extend(lddw(2, place(r, lens))); o.push((0x7b, 0x2a, -16, 0)); o.push((0x7a, 10, -8, r.of(&[0, 5, 32, 64])));
                    o.extend([(0xbf, 0xa1, 0, 0), (0x07, 1, 0, -32), (0xb7, 2, 0, r.of(&[1, 2, 2]))]); o.extend(lddw(3, place(r, lens)));
                } else {
                    o.extend(lddw(1, place(r, lens))); if name == b"sol_memset_" { o.push((0xb7, 2, 0, r.n() as i32)) } else { o.extend(lddw(2, place(r, lens))) }
                    o.extend([(0xb7, 3, 0, len), (0xbf, 0xa4, 0, 0), (0x07, 4, 0, -4)]);
                }
                o.push(syscall(name));
            }
        }
    }
}
fn program(seed: u64, sys: bool) -> Vec<Op> {
    let mut g = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1); let r = &mut g; let lens = ACCOUNTS.map(|a| a.0);
    let (mut o, mut calls) = (vec![], vec![]);
    for k in 0..6u8 { o.push((0xb7, k, 0, r.n() as i32)) }
    for k in 6..9 { o.extend(lddw(k, place(r, &lens))) } o.push((0xbf, 0xa9, 0, 0));
    let n = 2 + r.to(12); body(r, &lens, sys, n, &mut calls, &mut o);
    // what was read goes to the last account; then one of the ends
    o.extend(lddw(1, data_at(&lens, 5) + 8)); o.push((0x7b, 0x51, 0, 0));
    match r.to(12) { 0 => o.extend([(0xb7, 0, 0, 1), (0x95, 0, 0, 0)]), 1 => o.extend([(0x7a, 5, 0, 1), (0x95, 0, 0, 0)]), 2 => o.push((0x05, 0, -1, 0)), _ => o.extend(EXIT) }
    // one function: some steps, then itself again until r1 is 0
    let f = o.len(); o.push((0x7b, 0x1a, -4000, 0)); let (k, mut none) = (r.to(5), vec![]);
    body(r, &lens, sys, k, &mut none, &mut o); for at in none { o[at] = (0xb7, 0, 0, 0) }
    o.extend([(0x79, 0xa1, -4000, 0), (0x15, 1, 2, 0), (0x07, 1, 0, -1)]); let at = o.len(); o.push((0x85, 0x10, 0, f as i32 - at as i32 - 1));
    o.extend([(0x79, 0xa2, -8, 0), (0xaf, 0x25, 0, 0), (0x95, 0, 0, 0)]);
    for c in calls { o[c].3 = f as i32 - c as i32 - 1 }
    o
}
fn main() {
    let v: Vec<u64> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect(); let (from, secs) = (v[0], v[1]);
    let t = std::time::Instant::now(); let mut counts = std::collections::BTreeMap::<String, u64>::new(); let (mut n, mut bad) = (0u64, 0u64); let mut k = 0; let mut kinds = std::collections::BTreeMap::<String, u64>::new();
    let all = [&lddw(1, STACK)[..], &lddw(2, STACK + SIZE), &[(0xb7, 0, 0, 0), (0x79, 0x13, 0, 0), (0x4f, 0x30, 0, 0), (0x07, 1, 0, 8), (0x5d, 0x21, -4, 0), (0x95, 0, 0, 0)]].concat();
    while t.elapsed().as_secs() < secs {
        let sys = k % 3 != 0; let make: fn(&[Op]) -> Vec<u8> = if sys { elf } else { elf_v0 }; let base = from + k * 100; k += 1;
        let programs: Vec<Vec<Op>> = (0..100).map(|i| if i % 10 == 9 { all.clone() } else { program(base + i, sys) }).collect();
        let want = run_all!(agave(), &programs, make);
        for mode in [JitMode::OnTheFly, JitMode::Eager] {
            let got = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run_all!(Jit::new().with_jit_mode(mode), &programs, make))) { Ok(g) => g, Err(_) => { println!("PANIC {mode:?} batch {base}"); bad += 1; continue } };
            for (i, (g, w)) in got.iter().zip(&want).enumerate() { if g != w {
                bad += 1; let (gk, wk) = (g.0 .0 == "ok", w.0 .0 == "ok");
                let kind = if gk != wk { format!("RESULT here {} agave {}", g.0 .0, w.0 .0) } else if g.1 != w.1 { format!("DATA ok {gk}") } else if gk { "CU of a success".to_string() } else { "both refuse".to_string() };
                let e = kinds.entry(kind.clone()).or_default(); *e += 1; if kind == "both refuse" || *e > 4 { continue }
                let at: Vec<String> = g.1.iter().zip(&w.1).enumerate().filter(|(_, (a, b))| a != b).map(|(k, (a, b))| format!("#{k} len {}/{} at {:?}", a.len(), b.len(), a.iter().zip(b).position(|(x, y)| x != y))).collect();
                println!("DIFF {kind}: {mode:?} seed {} v0 {} here {:?} agave {:?} {at:?}", base + i as u64, !sys, g.0, w.0);
                println!("  {:x?}", programs[i]) } }
        }
        for ((res, _), _) in &want { *counts.entry(res.clone()).or_default() += 1 } n += 100;
    }
    println!("RAN {n} same {} (in both modes) {counts:?}\nKINDS {kinds:?}", 2 * n - bad);
}
'''
open(sys.argv[1] + '/crates/lean-svm-jit/examples/stk.rs', 'w').write('#![allow(dead_code, unused_imports, clippy::all)]\n' + head + main)
