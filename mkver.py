# mkver.py REPO memory_regions.rs: examples/ver.rs = does each engine take a program file, and what does it do; random words and changed bytes
import sys
t = open(sys.argv[2]).read(); head = t[:t.index('/// Compares every program on both engines')].replace('//!', '//')
m = open(__file__.replace('mkver', 'mkstk')).read(); rng = m[m.index('struct Rng(u64);'):m.index('const STACK')]
main = r'''
const FILES: [&[u8]; 2] = [include_bytes!("hub.so"), include_bytes!("acctscript.so")];
fn file(r: &mut Rng) -> (&'static str, Vec<u8>) {
    let ops = |r: &mut Rng| -> Vec<Op> {
        let n = 1 + r.to(6); let mut o: Vec<Op> = vec![];
        for _ in 0..n {
            let code = if r.p(50) { r.to(256) as u8 } else { r.of(&[0x85u8, 0x8d, 0x18, 0x05, 0x15, 0x16, 0x1d, 0x9d, 0x07, 0x0f, 0xb7, 0xbf, 0x61, 0x62, 0x63, 0x72, 0x7b, 0xd4, 0xdc, 0x84, 0x87, 0x34, 0x37, 0x94, 0x97, 0x67, 0x64, 0xc4, 0xc7, 0x95, 0x9d, 0xf7, 0x36, 0x86]) };
            let regs = if r.p(80) { (r.to(11) | r.to(11) << 4) as u8 } else { r.to(256) as u8 };
            let off = if r.p(85) { r.to(8) as i16 - 2 } else { r.n() as i16 };
            let imm = match r.to(10) { 0..=4 => r.to(8) as i32, 5 => r.of(&[16, 31, 32, 33, 63, 64, 65, -1]), 6 => 10, 7 => -2, _ => r.n() as i32 };
            o.push((code, regs, off, imm)); if code == 0x18 && r.p(80) { o.push((0, if r.p(70) { 0 } else { r.to(256) as u8 }, if r.p(70) { 0 } else { r.n() as i16 }, r.n() as i32)) }
        }
        if r.p(85) { o.extend(EXIT) } o
    };
    let change = |r: &mut Rng, mut f: Vec<u8>, table: bool| { // bytes of the headers, more than of the rest
        for _ in 0..1 + r.to(3) {
            let u = |at: usize, f: &Vec<u8>| u64::from_le_bytes(f[at..at + 8].try_into().unwrap()) as usize;
            let (sh, n) = (u(40, &f), u16::from_le_bytes([f[60], f[61]]) as usize);
            let at = match r.to(10) { 0..=2 => r.to(64) as usize, 3..=4 => 64 + r.to(56 * 2) as usize, 5..=8 if table && n > 0 && sh + 64 * n <= f.len() => sh + r.to(64 * n as u64) as usize, _ => r.to(f.len() as u64) as usize };
            if at >= f.len() { continue } let b = f[at]; f[at] = match r.to(5) { 0 => b.wrapping_add(1), 1 => b.wrapping_sub(1), 2 => b ^ 1 << r.to(8), 3 => 0, _ => r.n() as u8 };
            if r.p(3) { let l = r.to(f.len() as u64) as usize; f.truncate(l.max(64)) }
        } f };
    match r.to(8) { 0..=2 => ("words v3", elf(&ops(r))), 3..=4 => ("words v0", elf_v0(&ops(r))), 5 => { let f = elf(&EXIT); ("file v3", change(r, f, false)) } 6 => { let f = elf_v0(&EXIT); ("file v0", change(r, f, true)) } _ => { let f = r.of(&[0usize, 1]); ("file real", change(r, FILES[f].to_vec(), true)) } }
}
macro_rules! take { ($svm:expr, $f:expr) => {{
    let svm = &mut $svm; let payer = Keypair::new_from_array([3; 32]);
    match svm.add_program(MINE, $f) { Err(_) => ("refused".to_string(), 0), Ok(_) => { svm.expire_blockhash(); let (a, b) = send!(svm, MINE, vec![&payer], vec![], vec![]); (a, b) } }
}}}
fn main() {
    let v: Vec<u64> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect(); let (from, secs) = (v[0], v[1]); let t = std::time::Instant::now();
    std::panic::set_hook(Box::new(|_| {}));
    let (mut n, mut kinds) = (0u64, std::collections::BTreeMap::<String, u64>::new());
    while t.elapsed().as_secs() < secs {
        let mut a = agave(); let mut j = Jit::new().with_jit_mode(if (n / 500) % 2 == 0 { JitMode::Eager } else { JitMode::OnTheFly });
        for s in [3u8] { let k = Keypair::new_from_array([s; 32]).pubkey(); a.airdrop(&k, 900 * FUNDS).unwrap(); j.airdrop(&k, 900 * FUNDS).unwrap(); }
        for _ in 0..500 {
            let seed = from + n; n += 1; let mut g = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1); let (what, f) = file(&mut g);
            let w = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| take!(a, &f))); let h = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| take!(j, &f)));
            let w = match w { Ok(w) => w, Err(_) => { *kinds.entry("agave panics".into()).or_default() += 1; break } };
            let h = match h { Ok(h) => h, Err(_) => ("PANIC".to_string(), 0) }; let broke = h.0 == "PANIC";
            let c = |x: &str| match x { "refused" => "refused", "ok" => "ok", "PANIC" => "PANIC", _ => "fails" };
            let kind = if c(&h.0) == c(&w.0) { if c(&h.0) == "ok" && h.1 != w.1 { format!("{what}: CU of a success") } else { format!("= {what} {}", c(&w.0)) } } else { format!("{what}: here {} agave {}", c(&h.0), c(&w.0)) };
            let e = kinds.entry(kind.clone()).or_default(); *e += 1;
            if !kind.starts_with('=') && *e <= 3 { println!("DIFF {kind}: seed {seed} here {h:?} agave {w:?}"); if f.len() < 800 { println!("  {:02x?}", &f[..]) } else if let Some(o) = FILES.iter().find(|o| o.len() >= f.len() && o[..f.len()].iter().zip(&f).filter(|(a, b)| a != b).count() < 4) { println!("  len {}/{} {:x?}", f.len(), o.len(), o.iter().zip(&f).enumerate().filter(|(_, (a, b))| a != b).map(|(i, (a, b))| (i, *a, *b)).collect::<Vec<_>>()) } }
            if broke { break }
        }
    }
    println!("RAN {n} same {n}"); println!("KINDS {kinds:?}");
}
'''
open(sys.argv[1] + '/crates/lean-svm-jit/examples/ver.rs', 'w').write('#![allow(dead_code, unused_imports, unused_macros, clippy::all)]\n' + head + rng + main)
