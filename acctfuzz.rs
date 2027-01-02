// Random scripts for the script program, run in litesvm 0.18.5 and here; compares result, CU, return data, accounts.
use lean_svm_jit::{JitMode, LiteSVM as Jit};
use litesvm::LiteSVM as Ref;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{Message, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use std::collections::BTreeMap;

const ELF: &[u8] = include_bytes!("acctscript.so");
struct Rng(u64);
impl Rng {
    fn n(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 11 }
    fn to(&mut self, k: u64) -> u64 { self.n() % k }
    fn p(&mut self, pct: u64) -> bool { self.to(100) < pct }
}
type Op = (u8, u8, u16, u32);
#[derive(Clone, Debug)]
struct Case { lens: [usize; 5], ops: Vec<Op>, dup: Option<u8> }
#[derive(Clone, Debug, PartialEq)]
struct Out { ok: bool, err: String, cu: u64, ret: Vec<u8>, accts: Vec<(u64, Vec<u8>, String, bool)> }
fn a(k: u8) -> Address { Address::new_from_array([k; 32]) }

macro_rules! run { ($svm:expr, $c:expr) => {{
    let mut svm = $svm; let c: &Case = $c;
    let (pa, pb) = (a(0xA1), a(0xB1));
    let payer = Keypair::new_from_array([9; 32]); let own = Keypair::new_from_array([8; 32]);
    svm.airdrop(&payer.pubkey(), 1_000_000_000_000).unwrap();
    svm.add_program(pa, ELF).expect("load"); svm.add_program(pb, ELF).expect("load");
    let sys = Address::new_from_array([0; 32]);
    let keys = [a(1), a(2), a(3), a(4), own.pubkey()];
    let owners = [pa, pa, pb, pa, sys];
    for i in 0..5 {
        let data: Vec<u8> = (0..c.lens[i]).map(|j| (j * 7 + i * 31 + 1) as u8 | 1).collect();
        svm.set_account(keys[i], Account { lamports: 100_000_000_000, data, owner: owners[i], executable: false, rent_epoch: u64::MAX }).unwrap();
    }
    let mut metas = vec![AccountMeta::new(keys[0], false), AccountMeta::new(keys[1], false), AccountMeta::new(keys[2], false), AccountMeta::new_readonly(keys[3], false), AccountMeta::new(keys[4], true)];
    if let Some(d) = c.dup { let m = metas[d as usize].clone(); metas.push(m) }
    for k in [sys, pa, pb] { metas.push(AccountMeta::new_readonly(k, false)) }
    let mut data = vec![];
    for o in &c.ops { data.push(o.0); data.push(o.1); data.extend(o.2.to_le_bytes()); data.extend(o.3.to_le_bytes()) }
    let ix = Instruction { program_id: pa, accounts: metas, data };
    let msg = Message::new_with_blockhash(&[ix], Some(&payer.pubkey()), &svm.latest_blockhash());
    let tx = VersionedTransaction::try_new(VersionedMessage::Legacy(msg), &[&payer, &own]).unwrap();
    let (ok, err, m) = match svm.send_transaction(tx) { Ok(m) => (true, String::new(), m), Err(e) => (false, format!("{:?}", e.err), e.meta) };
    let accts = keys.iter().map(|k| svm.get_account(k).map(|x| (x.lamports, x.data.to_vec(), x.owner.to_string(), x.executable)).unwrap_or_default()).collect();
    Out { ok, err, cu: m.compute_units_consumed, ret: if ok { m.return_data.data.clone() } else { vec![] }, accts }
}}}

fn gen(r: &mut Rng) -> Case {
    let pick = [0usize, 1, 8, 9, 64, 100, 200, 300];
    let mut lens = [0usize; 5];
    for l in lens.iter_mut() { *l = pick[r.to(8) as usize] }
    lens[4] = if r.p(70) { 0 } else { 16 };
    let dup = if r.p(15) { Some(r.to(5) as u8) } else { None };
    let n = 9 - dup.is_none() as u64;
    let risky = r.p(30);
    let mut cur: Vec<u64> = lens.iter().map(|&x| x as u64).collect();
    let cnt = 2 + r.to(12);
    let mut ops: Vec<Op> = vec![];
    // who runs the op: 0 = A. Nested frames push (ops left, program)
    let mut frames: Vec<(u64, u64)> = vec![(cnt, 0)];
    while let Some(&(left, prog)) = frames.last() {
        if left == 0 { frames.pop(); continue }
        frames.last_mut().unwrap().0 -= 1;
        // in the top frame an index is an account; below it may not be
        let own: &[u64] = if prog == 0 { &[0, 1, 0, 1, 0, 1, 4] } else { &[2, 2, 2, 4] };
        let ai = if r.p(if risky { 80 } else { 97 }) { own[r.to(own.len() as u64) as usize] } else { r.to(5) };
        let len = *cur.get(ai as usize).unwrap_or(&36);
        let mut inside = |r: &mut Rng, w: u64| -> u64 {
            if risky && r.p(15) { [len, len + 1, len.saturating_sub(1), len + 10240 - w, len + 10240, len + 100][r.to(6) as usize] }
            else if len >= w { r.to(len - w + 1) } else { 0 } };
        let room = |r: &mut Rng| -> u64 { if r.p(20) { len + r.to(300) } else if r.p(50) { r.to(len + 1) } else { r.to(400) } };
        let op: Op = match r.to(30) {
            0..=1 => (0, ai as u8, inside(r, 1) as u16, 0),
            2..=3 => (1, ai as u8, if r.p(25) { room(r) as u16 } else { inside(r, 1) as u16 }, r.n() as u32),
            4 => (2, ai as u8, inside(r, 8) as u16, 0),
            5..=6 => (3, ai as u8, if r.p(25) { room(r) as u16 } else { inside(r, 8) as u16 }, r.n() as u32),
            7..=11 => { let v = room(r); if let Some(c) = cur.get_mut(ai as usize) { *c = v } (4, ai as u8, 0, v as u32) }
            12 => { let v = room(r); if let Some(c) = cur.get_mut(ai as usize) { *c = v } (4, ai as u8, 0, v as u32) }
            13..=14 => { let o = inside(r, 1); let k = if r.p(80) { r.to(len.saturating_sub(o) + 1) } else { r.to(300) }; (6, ai as u8, o as u16, k as u32) }
            15 => { let o = inside(r, 1); let b = own[r.to(own.len() as u64) as usize]; let bl = cur[b as usize]; let k = r.to(len.saturating_sub(o).min(bl) + 1); let bo = r.to(bl - k.min(bl) + 1); let o = o.min((lens[(ai as usize).min(4)] as u64).saturating_sub(k)); let k = k.min(lens[(ai as usize).min(4)] as u64); (7, ai as u8, o as u16, (b << 24 | (bo & 0xfff) << 12 | k & 0xfff) as u32) }
            16 => { let k = r.to(len + 1); let (x, y) = (r.to(len - k + 1), r.to(len - k + 1)); if x + k > *lens.get(ai as usize).unwrap_or(&0) as u64 { (13, 0, 0, 0) } else { (8, ai as u8, x as u16, (y << 16 | k) as u32) } }
            17 => { let k = r.to(len + 1); (9, ai as u8, 0, (r.to(3) << 24 | k & 0xfff) as u32) }
            18 => (10, ai as u8, r.to(n) as u16, r.to(5000) as u32),
            19 => if r.p(40) { (11, ai as u8, 0, r.to(2) as u32) } else { (13, ai as u8, 0, 0) },
            20..=21 => (12, ai as u8, 0, 0),
            22 => (13, ai as u8, 0, 0),
            23..=24 => { let k = r.to(3); let v = if k == 1 { r.to(300) } else if k == 2 { prog } else { r.to(1_000_000) }; if k == 1 { cur[4] = v } (15, (k << 4 | r.to(2) << 1) as u8, r.to(5) as u16, v as u32) }
            _ => if frames.len() < 4 {
                let t = if r.p(65) { prog ^ 1 } else { prog }; let t = if frames.len() > 1 && !r.p(5) { prog } else { t };
                let k = r.to(5).min(frames.last().unwrap().0);
                frames.last_mut().unwrap().0 -= k; frames.push((k, t));
                let ro = if r.p(70) { 0 } else { r.to(32) };
                let mask = if r.p(70) { 0xff } else { r.to(64) };
                (14, (t | r.to(2) << 1) as u8, (mask | ro << 8) as u16, k as u32)
            } else { (13, 0, 0, 0) },
        };
        ops.push(op);
    }
    Case { lens, ops, dup }
}
fn diff(c: &Case, mode: JitMode) -> Option<(String, Out, Out)> {
    let x = run!(Ref::new(), c); let y = run!(Jit::new().with_jit_mode(mode), c);
    let k = if x.ok != y.ok { format!("RESULT litesvm {} here {}", if x.ok { "ok" } else { &x.err }, if y.ok { "ok" } else { &y.err }) }
        else if x.accts != y.accts { "ACCOUNTS".into() } else if x.ret != y.ret { "RETURN".into() } else if x.cu != y.cu && (x.ok || x.cu.abs_diff(y.cu) > 1) { format!("CU {:+} ({} / {})", y.cu as i64 - x.cu as i64, x.err, y.err) }
        else if !x.ok && !same_err(&x.err, &y.err) { format!("ERROR {} / {}", x.err, y.err) } else { return None };
    Some((k, x, y))
}
fn same_err(x: &str, y: &str) -> bool { let t = x.trim_start_matches("InstructionError(0, ").trim_end_matches(')'); y.contains(t) }
fn main() {
    let v: Vec<String> = std::env::args().collect();
    let (from, n): (u64, u64) = (v[1].parse().unwrap(), v[2].parse().unwrap());
    let mut kinds: BTreeMap<String, (u64, u64)> = BTreeMap::new(); let mut errs: BTreeMap<String, u64> = BTreeMap::new(); let mut oks = 0;
    for s in from..from + n {
        let mut c = gen(&mut Rng(s.wrapping_mul(0x9E3779B97F4A7C15) | 1));
        let mode = if s % 2 == 0 { JitMode::Eager } else { JitMode::OnTheFly };
        let x = run!(Ref::new(), &c); oks += x.ok as u64; *errs.entry(x.err.clone()).or_default() += 1;
        let Some((k, x, y)) = diff(&c, mode) else { continue };
        if !x.ok && !y.ok { *errs.entry(k).or_default() += 1; continue }
        let e = kinds.entry(k.clone()).or_insert((0, s)); e.0 += 1;
        if e.0 > 2 { continue }
        loop { // shrink: drop a step (a call's count goes down with it)
            let mut better = None;
            for i in 0..c.ops.len() {
                let mut d = c.clone(); d.ops.remove(i);
                for j in 0..i { if d.ops[j].0 == 14 && j + (d.ops[j].3 as usize) >= i { d.ops[j].3 -= 1 } }
                if diff(&d, mode).is_some_and(|z| z.0 == k) { better = Some(d); break }
            }
            match better { Some(d) => c = d, None => break }
        }
        let (_, x, y) = diff(&c, mode).unwrap();
        println!("seed {s} {mode:?} {k}\n  {c:?}\n  litesvm: {} cu {} ret {:x?}\n  here:    {} cu {} ret {:x?}", x.err, x.cu, x.ret, y.err, y.cu, y.ret);
        for i in 0..5 { let (p, q) = (&x.accts[i], &y.accts[i]); if p != q { let f = p.1.iter().zip(&q.1).position(|(a, b)| a != b); println!("  account {i}: lamports {} {} len {} {} owner {} first byte {:?}", p.0, q.0, p.1.len(), q.1.len(), p.2 == q.2, f.map(|f| (f, p.1[f], q.1[f]))) } }
    }
    println!("== {n} scripts, {oks} ok; kinds (count, first seed): {kinds:#?}\n{errs:?}");
}
