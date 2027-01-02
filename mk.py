# mk.py REPO: writes examples/win.rs from tests/window_facts.rs of 98a1506: same interpreter and check, programs with loops and calls
import sys
d = sys.argv[1] + "/crates/lean-svm-jit/"
s = open(sys.argv[2]).read()
i = s.index("/// Each shortcut of the emitter that could lose or keep")
s = s[:i]
def sub(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a)
    s = s.replace(a, b)
sub("fn gen(r: &mut Rng) -> Vec<u64> {\n    let mut t: Vec<u64> = Vec::new();\n    let n = 6 + r.below(26);",
"""fn gen(r: &mut Rng, calls: bool) -> Vec<u64> {
    let mut sites = Vec::new();
    let mut t = body(r, calls, &mut sites);
    if !sites.is_empty() {
        let nf = 1 + r.below(2);
        let mut at = Vec::new();
        for _ in 0..nf {
            at.push(t.len());
            let more = r.below(3) == 0;
            let base = t.len();
            let mut inner = Vec::new();
            t.extend(body(r, more, &mut inner));
            // a callee calls only the leaf appended last
            sites.extend(inner.iter().map(|x| x + base));
        }
        let leaf = t.len();
        t.extend(body(r, false, &mut Vec::new()));
        for c in sites {
            let to = if c < at[0] { at[r.below(at.len() as u64) as usize] } else { leaf };
            let rel = to as i64 - c as i64 - 1;
            t[c] = enc(0x85, 0, 1, 0, rel as i32);
        }
    }
    t
}

fn body(r: &mut Rng, calls: bool, sites: &mut Vec<usize>) -> Vec<u64> {
    let mut t: Vec<u64> = Vec::new();
    let mut open: Option<usize> = None;
    let close = |t: &mut Vec<u64>, at: usize| {
        t.push(enc(0xbf, 9, 9, 0, 0));
        t.push(enc(0xbf, 9, 9, 0, 0));
        t.push(enc(0x07, 9, 0, 0, -1));
        let back = at as i64 - t.len() as i64 - 1;
        t.push(enc(0x55, 9, 0, back as i16, 0));
    };
    let n = 6 + r.below(26);""")
sub("""    for _ in 0..n {
        let d = r.below(nregs) as u8;""", """    for _ in 0..n {
        match (open, r.below(10)) {
            (None, 0) => {
                t.push(enc(0xbf, 9, 9, 0, 0));
                t.push(enc(0xbf, 9, 9, 0, 0));
                t.push(enc(0xb7, 9, 0, 0, 1 + r.below(4) as i32));
                open = Some(t.len());
            }
            (Some(at), 0 | 1) => {
                close(&mut t, at);
                open = None;
            }
            (_, 2) if calls && r.below(2) == 0 => {
                sites.push(t.len());
                t.push(0);
            }
            _ => {}
        }
        let d = r.below(nregs) as u8;""")
# v0 names a callee by a key that the loader knows
assert s.count("&|_| None") == 3, s.count("&|_| None")
s = s.replace("&|_| None", "&|k| k.checked_sub(0x5A00_0000).filter(|t| *t < 4096).map(|t| t as usize)")
sub("fn check(t: &[u64], seed: u64) -> Option<String> {\n", """fn check(t: &[u64], seed: u64) -> Option<String> {
    let keyed: Vec<u64> = t.iter().enumerate().map(|(i, &w)| {
        if w as u8 == 0x85 && matches!(seed % 8, 0 | 1 | 2 | 7) {
            enc(0x85, 0, 0, 0, 0x5A00_0000 + (i as i32 + 1 + (w >> 32) as i32))
        } else { w }
    }).collect();
    let t = &keyed[..];
""")
sub("    let exit = t.len();\n", "    if let Some(at) = open { close(&mut t, at); }\n    let exit = t.len();\n")
s += '''
fn main() {
    let a: Vec<u64> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect();
    let quiet = std::env::var_os("ASM").is_none();
    if quiet { std::panic::set_hook(Box::new(|_| {})); }
    let (mut bad, mut ok, mut lp, mut cl) = (std::collections::BTreeMap::<String, (u64, u64, String)>::new(), 0u64, 0u64, 0u64);
    for seed in a[0]..a[0] + a[1] {
        if seed % 64 == 0 { std::fs::write(format!("last-{}", a[2]), seed.to_string()).unwrap(); }
        let calls = !matches!(seed % 8, 3 | 4);
        let t = gen(&mut Rng(seed), calls);
        lp += t.iter().any(|w| *w as u8 == 0x55 && (*w >> 16) as i16 <= -2) as u64;
        cl += t.iter().any(|w| *w as u8 == 0x85) as u64;
        if !quiet { for (i, w) in t.iter().enumerate() { println!("{i:3} {:02x} d{} s{} o{} k{:#x}", *w as u8, (w >> 8) & 15, (w >> 12) & 15, (w >> 16) as i16, (w >> 32) as u32); } }
        match check(&t, seed) {
            None => ok += 1,
            Some(m) => { let k: String = m.chars().filter(|c| !c.is_ascii_digit()).take(40).collect(); let e = bad.entry(k).or_insert((0, seed, m)); e.0 += 1; }
        }
    }
    println!("RAN {} same {ok} with a loop {lp} with a call {cl}", a[1]);
    for (_, (n, s, m)) in bad { println!("DIFF x{n} first seed {s}: {m}"); }
}
'''
import os
os.makedirs(d + "examples", exist_ok=True)
open(d + "examples/win.rs", "w").write("#![allow(dead_code)]\n" + s)
