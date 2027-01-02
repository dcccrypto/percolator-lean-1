// Random syscalls, calls and transactions of 1 to 3 instructions, in litesvm 0.18.5 (mainnet features) and here.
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

const ELF: &[u8] = include_bytes!("hub.so");
const NAMES: &str = include_str!("hub_names.txt");
fn id(n: &str) -> u8 { NAMES.lines().position(|x| x == n).unwrap_or_else(|| panic!("{n}")) as u8 }
struct Rng(u64);
impl Rng {
    fn n(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 11 }
    fn to(&mut self, k: u64) -> u64 { self.n() % k.max(1) }
    fn p(&mut self, pct: u64) -> bool { self.to(100) < pct }
    fn of<T: Copy>(&mut self, v: &[T]) -> T { v[self.to(v.len() as u64) as usize] }
    fn b32(&mut self) -> [u8; 32] { let mut o = [0; 32]; for c in o.chunks_mut(4) { c.copy_from_slice(&(self.n() as u32).to_le_bytes()) } o }
}
const HEAP: u64 = 0x3_0000_0000;
const NOTES: u64 = HEAP + 0x7000;
const SYS: Address = Address::new_from_array([0; 32]);
const A: Address = Address::new_from_array([0xA1; 32]);
const B: Address = Address::new_from_array([0xB1; 32]);
fn a(k: u8) -> Address { Address::new_from_array([k; 32]) }
fn kp(k: u8) -> Keypair { Keypair::new_from_array([k; 32]) }

/// One step of a script. Steps are dropped one by one to shrink a case.
#[derive(Clone, Debug)]
enum Step { W(u16, Vec<u8>), S(u8, [u64; 5]), Put(u64, u64), Get(u64), Exit(u64), Call(Box<Call>) }
#[derive(Clone, Debug)]
struct Call { rust: bool, prog: Key, metas: Vec<(Key, bool, bool)>, data: Data, infos: Vec<Key>, seeds: Vec<Vec<Vec<u8>>>, bad: Option<(usize, u8)> }
#[derive(Clone, Debug)]
enum Data { Raw(Vec<u8>), Script(Vec<Step>) }
type Key = usize;
#[derive(Clone, Debug)]
struct Ix { prog: Key, metas: Vec<(Key, bool, bool)>, data: Data }
#[derive(Clone, Debug)]
struct Case { ixs: Vec<Ix>, lens: [usize; 3], cu: u32 }

/// Every account there is: 0 notes of A, 1 of A, 2 of B, 3 wallet (signs), 4 new (signs), 5 seeds of A, 6 seeds of B, 7 new (does not sign),
/// 8 system, 9 A, 10 B, 11 clock, 12 rent, 13 instructions, 14 with-seed address of the wallet, 15 incinerator, 16 nobody's wallet
fn keys() -> Vec<Address> {
    let pda = |p: &Address| Address::find_program_address(&[b"v"], p).0;
    vec![a(1), a(2), a(3), kp(4).pubkey(), kp(5).pubkey(), pda(&A), pda(&B), a(7), SYS, A, B,
        Address::from_str_const("SysvarC1ock11111111111111111111111111111111"), Address::from_str_const("SysvarRent111111111111111111111111111111111"),
        Address::from_str_const("Sysvar1nstructions1111111111111111111111111"), Address::create_with_seed(&kp(4).pubkey(), "s", &A).unwrap(),
        Address::from_str_const("1nc1nerator11111111111111111111111111111111"), a(16)]
}
fn bump(p: &Address) -> u8 { Address::find_program_address(&[b"v"], p).1 }

/// Where the records of the accounts are in the input, by the lengths of their data.
fn layout(metas: &[(Key, bool, bool)], lens: &dyn Fn(Key) -> usize) -> Vec<(Key, u64)> {
    let (mut at, mut out) = (8u64, vec![]);
    for (i, m) in metas.iter().enumerate() {
        if metas[..i].iter().any(|x| x.0 == m.0) { at += 8; continue }
        out.push((m.0, 0x4_0000_0000 + at)); at += 88 + lens(m.0) as u64 + 10240; at = (at + 7) & !7; at += 8;
    }
    out
}
fn bytes(steps: &[Step], lay: &[(Key, u64)], ks: &[Address], lens: &dyn Fn(Key) -> usize, flags: &[(Key, bool, bool)]) -> Vec<u8> {
    let mut o = vec![];
    let w = |o: &mut Vec<u8>, off: u64, b: &[u8]| { o.push(1); o.extend((off as u16).to_le_bytes()); o.extend((b.len() as u16).to_le_bytes()); o.extend(b) };
    let sys = |o: &mut Vec<u8>, n: u8, v: [u64; 5]| { o.push(2); o.push(n); for x in v { o.extend(x.to_le_bytes()) } };
    for s in steps { match s {
        Step::W(off, b) => w(&mut o, *off as u64, b),
        Step::S(n, v) => sys(&mut o, *n, *v),
        Step::Put(p, v) => { o.push(3); o.extend(p.to_le_bytes()); o.extend(v.to_le_bytes()) }
        Step::Get(p) => { o.push(4); o.extend(p.to_le_bytes()) }
        Step::Exit(c) => { o.push(5); o.extend(c.to_le_bytes()) }
        Step::Call(c) => {
            // heap: 0x4000 instruction, 0x4080 metas, 0x4500 infos, 0x4a00 keys, 0x4e00 seeds, 0x5000 data, boxes at 0x6800
            let rec = |k: Key| lay.iter().find(|x| x.0 == k).map(|x| x.1);
            let mut u = vec![];
            let data = match &c.data { Data::Raw(b) => b.clone(), Data::Script(st) => bytes(st, &layout(&c.metas, lens), ks, lens, &c.metas) };
            if data.len() > 0x17f0 || c.metas.len() > 30 || c.infos.len() > 20 { continue }
            w(&mut o, 0x5000, &data);
            let mut kb = vec![]; for m in &c.metas { kb.extend(ks[m.0].to_bytes()) } kb.extend(ks[c.prog].to_bytes()); w(&mut o, 0x4a00, &kb);
            if c.rust { for m in &c.metas { u.extend(ks[m.0].to_bytes()); u.push(m.1 as u8); u.push(m.2 as u8) } }
            else { for (i, m) in c.metas.iter().enumerate() { u.extend((HEAP + 0x4a00 + i as u64 * 32).to_le_bytes()); u.push(m.2 as u8); u.push(m.1 as u8); u.extend([0; 6]) } }
            w(&mut o, 0x4080, &u); u.clear();
            let n = c.metas.len() as u64; let d = data.len() as u64;
            if c.rust { for x in [HEAP + 0x4080, n, n, HEAP + 0x5000, d, d] { u.extend(x.to_le_bytes()) } u.extend(ks[c.prog].to_bytes()) }
            else { for x in [HEAP + 0x4a00 + n * 32, HEAP + 0x4080, n, HEAP + 0x5000, d] { u.extend(x.to_le_bytes()) } }
            w(&mut o, 0x4000, &u); u.clear();
            let mut boxes = vec![]; let mut lens_at = vec![];
            for (i, k) in c.infos.iter().enumerate() {
                let Some(r) = rec(*k) else { continue };
                let mut f = [r + 8, r + 40, r + 72, r + 88];
                if let Some((j, what)) = c.bad { if j == i { f[what as usize % 4] = [HEAP + 0x4a00, HEAP + 0x4a00, HEAP + 0x100, HEAP + 0x200][what as usize % 4] } }
                let fl = flags.iter().filter(|m| m.0 == *k).fold((false, false), |x, m| (x.0 | m.1, x.1 | m.2));
                let j = lens_at.len() as u64;
                if c.rust {
                    let bx = HEAP + 0x6800 + j * 80;
                    for x in [1, 1, 0, f[2], 1, 1, 0, f[3], 0, 0] { boxes.extend((x as u64).to_le_bytes()) }
                    lens_at.push((bx + 64, r + 80));
                    for x in [f[0], bx, bx + 32, f[1], 0] { u.extend(x.to_le_bytes()) } u.extend([fl.0 as u8, fl.1 as u8, 0, 0, 0, 0, 0, 0]);
                } else {
                    lens_at.push((HEAP + 0x4500 + j * 56 + 16, r + 80));
                    for x in [f[0], f[2], 0, f[3], f[1], 0] { u.extend(x.to_le_bytes()) } u.extend([fl.0 as u8, fl.1 as u8, 0, 0, 0, 0, 0, 0]);
                }
            }
            w(&mut o, 0x4500, &u); if c.rust { w(&mut o, 0x6800, &boxes) }
            // the lengths come from the input, whatever they are by now
            for (to, from) in &lens_at { sys(&mut o, id("sol_memcpy_"), [*to, *from, 8, 0, 0]) }
            let mut sd: Vec<u8> = vec![]; let (mut hdr, mut inner, mut raw): (Vec<u8>, Vec<u8>, Vec<u8>) = (vec![], vec![], vec![]);
            let ns: usize = c.seeds.iter().map(|s| s.len()).sum(); let base = HEAP + 0x4e00;
            let (h1, h2) = (c.seeds.len() as u64 * 16, ns as u64 * 16);
            for s in &c.seeds { hdr.extend((base + h1 + inner.len() as u64).to_le_bytes()); hdr.extend((s.len() as u64).to_le_bytes());
                for x in s { inner.extend((base + h1 + h2 + raw.len() as u64).to_le_bytes()); inner.extend((x.len() as u64).to_le_bytes()); raw.extend(x) } }
            sd.extend(hdr); sd.extend(inner); sd.extend(raw); if sd.len() <= 0x200 { w(&mut o, 0x4e00, &sd) }
            sys(&mut o, id(if c.rust { "sol_invoke_signed_rust" } else { "sol_invoke_signed_c" }), [HEAP + 0x4000, HEAP + 0x4500, lens_at.len() as u64, base, c.seeds.len() as u64]);
        }
    } }
    o
}
#[derive(Clone, Debug, PartialEq)]
struct Out { ok: bool, err: String, cu: u64, ret: Vec<u8>, accts: Vec<Option<(u64, Vec<u8>, String)>>, logs: Vec<String> }

macro_rules! run { ($svm:expr, $c:expr) => {{
    let mut svm = $svm; let c: &Case = $c; let ks = keys(); let payer = kp(9);
    svm.airdrop(&payer.pubkey(), 1_000_000_000_000).unwrap();
    svm.set_sysvar(&solana_clock::Clock { slot: 480_000_128, epoch_start_timestamp: 5, epoch: 1111, leader_schedule_epoch: 1112, unix_timestamp: 77 });
    svm.add_program(A, ELF).expect("load"); svm.add_program(B, ELF).expect("load");
    for (k, len, own) in [(0usize, 7000usize, A), (1, c.lens[0], A), (2, c.lens[1], B), (3, 0, SYS), (16, 0, SYS)] {
        let data: Vec<u8> = if k == 0 { vec![0; len] } else { (0..len).map(|j| (j * 7 + k * 31 + 1) as u8 | 1).collect() };
        svm.set_account(ks[k], Account { lamports: if k == 16 { 2_000_000 } else { 100_000_000_000 }, data, owner: own, executable: false, rent_epoch: u64::MAX }).unwrap();
    }
    let lens = |k: Key| match k { 0 => 7000, 1 => c.lens[0], 2 => c.lens[1], 11 => 40, 12 => 17, _ => 0 };
    let mut ixs = vec![Instruction { program_id: Address::from_str_const("ComputeBudget111111111111111111111111111111"), accounts: vec![], data: [vec![2], c.cu.to_le_bytes().to_vec()].concat() }];
    for i in &c.ixs {
        let data = match &i.data { Data::Raw(b) => b.clone(), Data::Script(s) => bytes(s, &layout(&i.metas, &lens), &ks, &lens, &i.metas) };
        ixs.push(Instruction { program_id: ks[i.prog], accounts: i.metas.iter().map(|m| AccountMeta { pubkey: ks[m.0], is_signer: m.1, is_writable: m.2 }).collect(), data });
    }
    let msg = Message::new_with_blockhash(&ixs, Some(&payer.pubkey()), &svm.latest_blockhash());
    let all = [kp(9), kp(4), kp(5)]; let n = msg.header.num_required_signatures as usize;
    let sg: Vec<&Keypair> = msg.account_keys[..n].iter().map(|k| all.iter().find(|x| x.pubkey() == *k).unwrap()).collect();
    let tx = VersionedTransaction::try_new(VersionedMessage::Legacy(msg), &sg).unwrap();
    let (ok, err, m) = match svm.send_transaction(tx) { Ok(m) => (true, String::new(), m), Err(e) => (false, format!("{:?}", e.err), e.meta) };
    let accts = ks.iter().enumerate().filter(|(i, _)| !(8..=13).contains(i)).map(|(_, k)| svm.get_account(k).filter(|x| x.lamports > 0).map(|x| (x.lamports, x.data.to_vec(), x.owner.to_string()))).collect();
    let logs = m.logs.iter().filter(|l| ["Program log:", "Program data:", "Program return:", "Program consumption:"].iter().any(|p| l.starts_with(p))).cloned().collect();
    Out { ok, err, cu: m.compute_units_consumed, ret: if ok { m.return_data.data.clone() } else { vec![] }, accts, logs }
}}}

const P: [u8; 32] = [0x30,0x64,0x4e,0x72,0xe1,0x31,0xa0,0x29,0xb8,0x50,0x45,0xb6,0x81,0x81,0x58,0x5d,0x97,0x81,0x6a,0x91,0x68,0x71,0xca,0x8d,0x3c,0x20,0x8c,0x16,0xd8,0x7c,0xfd,0x47];
const N: [u8; 32] = [0x30,0x64,0x4e,0x72,0xe1,0x31,0xa0,0x29,0xb8,0x50,0x45,0xb6,0x81,0x81,0x58,0x5d,0x28,0x33,0xe8,0x48,0x79,0xb9,0x70,0x91,0x43,0xe1,0xf5,0x93,0xf0,0x00,0x00,0x01];
const G2: &str = "198e9393920d483a7260bfb731fb5d25f1aa493335a9e71297e485b7aef312c21800deef121f1e76426a00665e5c4479674322d4f75edadd46debd5cd992f6ed090689d0585ff075ec9e99ad690c3395bc4b313370b38ef355acdadcd122975b12c85ea5db8c6deb4aab71808dcb408fe3d1e7690c43d37b4ce6cc0166fa7daa";
const L: [u8; 32] = [0xed,0xd3,0xf5,0x5c,0x1a,0x63,0x12,0x58,0xd6,0x9c,0xf7,0xa2,0xde,0xf9,0xde,0x14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x10];
fn hex(s: &str) -> Vec<u8> { (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect() }
fn one(k: u8, be: bool) -> [u8; 32] { let mut o = [0; 32]; o[if be { 31 } else { 0 }] = k; o }
fn nudge(r: &mut Rng, mut v: [u8; 32], be: bool) -> [u8; 32] { let i = if be { 31 } else { 0 }; v[i] = v[i].wrapping_add(r.of(&[0, 1, 255, 2])); v }
fn rev(v: &[u8]) -> Vec<u8> { v.iter().rev().copied().collect() }
fn ed_point(r: &mut Rng) -> Vec<u8> {
    let bp = [&[0x58u8][..], &[0x66; 31]].concat();
    match r.to(10) {
        0..=2 => bp, 3 => one(1, false).to_vec(), 4 => one(0, false).to_vec(), 5 => { let mut v = one(1, false); v[31] = 0x80; v.to_vec() }
        6 => { let mut v = [0xff; 32]; v[0] = r.of(&[0xec, 0xed, 0xee, 0xef, 0xff]); v[31] = r.of(&[0x7f, 0xff]); v.to_vec() }
        7 => hex("26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05"),
        8 => hex("e2f2ae0a6abc4e71a884a961c500515f58e30b6aa582dd8db6a65945e08d2d76"),
        _ => { let mut v = r.b32(); if r.p(50) { v[31] &= 0x7f; v[0] &= 0xfe } v.to_vec() }
    }
}
fn scalar(r: &mut Rng, order: [u8; 32], be: bool) -> Vec<u8> { match r.to(6) { 0 => one(r.to(4) as u8, be).to_vec(), 1 | 2 => nudge(r, order, be).to_vec(), 3 => vec![0xff; 32], _ => { let mut v = r.b32(); if r.p(70) { v[if be { 0 } else { 31 }] &= 0x0f } v.to_vec() } } }
fn g1(r: &mut Rng) -> Vec<u8> { match r.to(8) {
    0..=3 => [one(1, true), one(2, true)].concat(),
    4 => vec![0; 64],
    5 => { let mut y = P; y[31] -= 2; [one(1, true), y].concat() }
    6 => { let mut x = P; x[31] += 1; [x, one(2, true)].concat() }
    _ => [nudge(r, P, true), r.b32()].concat() } }
fn g2(r: &mut Rng) -> Vec<u8> { match r.to(6) { 0..=3 => hex(G2), 4 => vec![0; 128], _ => { let mut v = hex(G2); let i = r.to(128) as usize; v[i] ^= 1; v } } }
/// The little endian form: each coordinate the other way round.
fn le(v: &[u8], w: usize) -> Vec<u8> { v.chunks(w).flat_map(rev).collect() }

fn crypto(r: &mut Rng, s: &mut Vec<Step>) {
    let h = |o: u64| HEAP + o;
    match r.to(12) {
        0 => { let n = r.to(4); let (mut hdr, mut raw) = (vec![], vec![]); for _ in 0..n { let l = r.of(&[0u64, 1, 31, 32, 55, 56, 63, 64, 71, 72, 111, 112, 127, 128, 135, 136, 137, 200]); hdr.extend(h(0x100 + raw.len() as u64).to_le_bytes()); hdr.extend(l.to_le_bytes()); for _ in 0..l { raw.push(r.n() as u8) } }
            s.push(Step::W(0, hdr)); s.push(Step::W(0x100, raw)); s.push(Step::S(id(["sol_sha256", "sol_keccak256", "sol_sha512"][r.to(3) as usize]), [h(0), n, h(0x800), 0, 0])) }
        1 => { let mut sig = [r.b32(), r.b32()].concat(); let n = hex("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141"); let nn: [u8; 32] = n.try_into().unwrap();
            if r.p(20) { sig[..32].copy_from_slice(&if r.p(50) { nudge(r, nn, true) } else { one(r.to(3) as u8, true) }) } if r.p(25) { sig[32..].copy_from_slice(&if r.p(50) { nudge(r, nn, true) } else { one(r.to(3) as u8, true) }) }
            let hash = match r.to(5) { 0 => [0; 32], 1 => nudge(r, nn, true), 2 => [0xff; 32], _ => r.b32() };
            s.push(Step::W(0, hash.to_vec())); s.push(Step::W(0x40, sig)); let rid = r.of(&[0u64, 1, 0, 1, 2, 3, 4, 27, 255, 256, 257, 1 << 32, u64::MAX]); s.push(Step::S(id("sol_secp256k1_recover"), [h(0), rid, h(0x40), h(0x800), 0])) }
        2 => { s.push(Step::W(0, ed_point(r))); s.push(Step::S(id("sol_curve_validate_point"), [r.of(&[0, 1, 0, 1, 2]), h(0), 0, 0, 0])) }
        3 | 4 => { let op = r.to(3); let first = if op == 2 { scalar(r, L, false) } else { ed_point(r) }; s.push(Step::W(0, first)); s.push(Step::W(0x40, ed_point(r))); let c = r.to(2); s.push(Step::S(id("sol_curve_group_op"), [c, op, h(0), h(0x40), h(0x800)]));
            if r.p(50) { s.push(Step::S(id("sol_curve_group_op"), [c, r.to(2), h(0x800), h(0x40), h(0x840)])) } }
        5 => { let n = r.to(5); let (mut x, mut y) = (vec![], vec![]); for _ in 0..n { x.extend(scalar(r, L, false)); y.extend(ed_point(r)) } s.push(Step::W(0, x)); s.push(Step::W(0x200, y)); s.push(Step::S(id("sol_curve_multiscalar_mul"), [r.to(2), h(0), h(0x200), n, h(0x800)])) }
        6 => { let n = r.to(14); let e = r.to(2); let (mut hdr, mut raw) = (vec![], vec![]); for _ in 0..n { let l = if r.p(95) { 32 } else { r.to(40) }; hdr.extend(h(0x100 + raw.len() as u64).to_le_bytes()); hdr.extend(l.to_le_bytes()); let v = if r.p(20) { let x = nudge(r, N, true); if e == 0 { x.to_vec() } else { rev(&x) } } else { let mut x = r.b32(); x[if e == 0 { 0 } else { 31 }] &= 0x1f; x.to_vec() }; raw.extend(&[v, vec![0; 8]].concat()[..l as usize]) }
            s.push(Step::W(0, hdr)); s.push(Step::W(0x100, raw)); s.push(Step::S(id("sol_poseidon"), [if r.p(97) { 0 } else { 1 }, e, h(0), n, h(0x800)])) }
        7 | 8 => { let l = r.p(50); let (op, mut v) = match r.to(5) { 0 => (0u64, [g1(r), g1(r)].concat()), 1 => (4, [g2(r), g2(r)].concat()), 2 => (2, [g1(r), scalar(r, N, true)].concat()), 3 => (6, [g2(r), scalar(r, N, true)].concat()), _ => { let k = r.to(4); (3, (0..k).flat_map(|_| [g1(r), g2(r)].concat()).collect()) } };
            if l { v = match op { 0 | 2 => le(&v, 32), 4 => le(&v, 64), 6 => [le(&v[..128], 64), rev(&v[128..])].concat(), _ => v.chunks(192).flat_map(|c| [le(&c[..64], 32), le(&c[64..], 64)].concat()).collect() } }
            if r.p(8) { v.truncate(r.to(v.len() as u64 + 1) as usize) } else if r.p(8) { v.extend(vec![r.n() as u8; r.to(40) as usize]) }
            s.push(Step::W(0, v.clone())); s.push(Step::S(id("sol_alt_bn128_group_op"), [op | if l { 0x80 } else { 0 }, h(0), v.len() as u64, h(0x800), 0])) }
        9 | 10 => { // decompress something and use it
            let l = r.p(50); let f = if l { 0x80 } else { 0 }; let g2_ = r.p(60); let n = if g2_ { 64 } else { 32 };
            let mut v: Vec<u8> = if r.p(25) { (if g2_ { hex(G2)[..64].to_vec() } else { one(1, true).to_vec() }).to_vec() } else { let mut v = r.b32().to_vec(); v[0] &= 0x9f; if r.p(70) { v[0] &= 0x8f } if g2_ { let mut w = r.b32(); w[0] &= 0x1f; v.extend(w) } v };
            if r.p(10) { v = vec![0; n]; if r.p(50) { v[0] = r.of(&[0x40, 0x80, 0xc0]) } } if r.p(15) { v[0] |= r.of(&[0x40, 0x80, 0xc0]) } if l { v.reverse() }
            s.push(Step::W(0, v)); s.push(Step::S(id("sol_alt_bn128_compression"), [if g2_ { 3 } else { 1 } | f, h(0), n as u64, h(0x100), 0]));
            s.push(Step::S(id("sol_alt_bn128_compression"), [if g2_ { 2 } else { 0 } | f, h(0x100), 2 * n as u64, h(0x900), 0]));
            if g2_ { let k = scalar(r, N, true); s.push(Step::W(0x180, if l { rev(&k) } else { k })); s.push(Step::S(id("sol_alt_bn128_group_op"), [6 | f, h(0x100), 160, h(0xa00), 0]));
                s.push(Step::W(0x180, if l { le(&hex(G2), 64) } else { hex(G2) })); s.push(Step::S(id("sol_alt_bn128_group_op"), [4 | f, h(0x100), 256, h(0xb00), 0]));
                let p = g1(r); s.push(Step::W(0xc0, if l { le(&p, 32) } else { p })); s.push(Step::S(id("sol_alt_bn128_group_op"), [3 | f, h(0xc0), 192, h(0xc00), 0])) }
            else { let k = scalar(r, N, true); s.push(Step::W(0x140, if l { rev(&k) } else { k })); s.push(Step::S(id("sol_alt_bn128_group_op"), [2 | f, h(0x100), 96, h(0xa00), 0])) } }
        _ => { let n = if r.p(85) { r.to(5) } else { r.to(18) }; let (mut hdr, mut raw) = (vec![], vec![]); for _ in 0..n { let l = if r.p(95) { r.to(33) } else { 33 }; hdr.extend(h(0x200 + raw.len() as u64).to_le_bytes()); hdr.extend(l.to_le_bytes()); for _ in 0..l { raw.push(r.n() as u8) } }
            s.push(Step::W(0, hdr)); s.push(Step::W(0x200, raw)); s.push(Step::W(0x180, r.b32().to_vec())); s.push(Step::S(id(if r.p(50) { "sol_create_program_address" } else { "sol_try_find_program_address" }), [h(0), n, h(0x180), h(0x800), h(0x840)])) }
    }
}
fn small(r: &mut Rng, s: &mut Vec<Step>) {
    let h = |o: u64| HEAP + o; let n = |x: &str| id(x);
    let out = if r.p(96) { h(0x800 + 16 * r.to(40)) } else { r.of(&[h(0x801), h(0x7ff8), 0x4_0000_0060, 0x1_0000_0000, 0x2_0000_0100, h(0x8000)]) };
    match r.to(14) {
        0 => s.push(Step::S(n(["sol_get_clock_sysvar", "sol_get_rent_sysvar", "sol_get_epoch_schedule_sysvar", "sol_get_epoch_rewards_sysvar", "sol_get_last_restart_slot"][r.to(5) as usize]), [out, 0, 0, 0, 0])),
        1 | 2 => { let k = r.of(&["SysvarC1ock11111111111111111111111111111111", "SysvarRent111111111111111111111111111111111", "SysvarEpochSchedu1e111111111111111111111111", "SysvarEpochRewards1111111111111111111111111", "SysvarLastRestartS1ot1111111111111111111111", "SysvarStakeHistory1111111111111111111111111", "SysvarFees111111111111111111111111111111111", "SysvarRecentB1ockHashes11111111111111111111", "Sysvar1nstructions1111111111111111111111111", "SysvarS1otHistory11111111111111111111111111"]);
            s.push(Step::W(0, Address::from_str_const(k).to_bytes().to_vec())); let o = r.of(&[0u64, 0, 0, 8, 16, 33, 81, 20_480, u64::MAX]); let l = r.of(&[0u64, 8, 16, 17, 32, 33, 40, 48, 81, 96]); s.push(Step::S(n("sol_get_sysvar"), [h(0), out, o, l, 0])) }
        3 | 4 => { let l = r.of(&[0u64, 1, 8, 100, 1024, 1025]); s.push(Step::S(n("sol_set_return_data"), [if r.p(95) { h(0) } else { out }, l, 0, 0, 0])) }
        5 | 6 => s.push(Step::S(n("sol_get_return_data"), [out, r.of(&[0u64, 1, 8, 64, 512, 2000]), if r.p(95) { h(0xe00) } else { out + 4 }, 0, 0])),
        7 => s.push(Step::S(n("sol_get_stack_height"), [0; 5])),
        8 | 9 => { let lens = [r.of(&[0u64, 1, 9, 12, 52]), r.to(5)]; s.push(Step::W(0xd00, lens.iter().flat_map(|x| x.to_le_bytes()).collect())); let i = r.to(3);
            for _ in 0..1 + r.to(2) { s.push(Step::S(n("sol_get_processed_sibling_instruction"), [i, h(0xd00), h(0xd20), h(0xd40), h(0x1000)])) } }
        10 => { let p = if r.p(50) { 0 } else { h(0) }; s.push(Step::S(n("sol_get_epoch_stake"), [p, 0, 0, 0, 0])) }
        11 => { let k = r.to(4); s.push(Step::S(n(["sol_log_64_", "sol_log_compute_units_", "sol_log_pubkey", "sol_log_"][k as usize]), if k == 3 { [h(0x40), r.to(40), 0, 0, 0] } else if k == 2 { [h(0), 0, 0, 0, 0] } else { [r.n(), 1, 2, 3, r.n()] })) }
        12 => { let k = r.to(3); s.push(Step::W(0, (0..k).flat_map(|i| [h(0x40 * i), r.to(50)]).flat_map(|x| x.to_le_bytes()).collect())); s.push(Step::S(n("sol_log_data"), [h(0), k, 0, 0, 0])) }
        _ => { let l = r.to(300); s.push(Step::S(n(["sol_memcpy_", "sol_memset_", "sol_memmove_"][r.to(3) as usize]), [out, h(r.to(0x900)), l, 0, 0])) }
    }
}
/// An instruction of the System Program, with the accounts it takes.
fn system(r: &mut Rng) -> (Vec<(Key, bool, bool)>, Vec<u8>) {
    let from = if r.p(85) { 3 } else { r.of(&[1, 4, 5, 7, 14, 16]) }; let to = r.of(&[4, 5, 6, 7, 14, 1, 3, 15, 16, 4, 5]);
    let amount = r.of(&[0u64, 1, 890_880, 2_000_000, 5_000_000, 50_000_000, 200_000_000_000]); let space = r.of(&[0u64, 0, 1, 64, 80, 200, 10_240, 10_241, 10_485_761]); let own = r.of(&[A, B, SYS]).to_bytes(); let w = kp(4).pubkey().to_bytes();
    let mut d = vec![]; let sg = |r: &mut Rng, k: Key| if r.p(95) { matches!(k, 3 | 4 | 5 | 6) } else { false }; let (fs, ts) = (sg(r, from), sg(r, to)); let wr = !r.p(3);
    let m = match r.to(13) {
        0..=2 => { d.extend(0u32.to_le_bytes()); d.extend(amount.to_le_bytes()); d.extend(space.to_le_bytes()); d.extend(own); vec![(from, fs, true), (to, ts, wr)] }
        3..=5 => { d.extend(2u32.to_le_bytes()); d.extend(amount.to_le_bytes()); vec![(from, fs, true), (to, r.p(5) && ts, wr)] }
        6 => { d.extend(8u32.to_le_bytes()); d.extend(space.to_le_bytes()); vec![(to, ts, wr)] }
        7 => { d.extend(1u32.to_le_bytes()); d.extend(own); vec![(to, ts, wr)] }
        8 => { d.extend(13u32.to_le_bytes()); d.extend(amount.to_le_bytes()); d.extend(space.to_le_bytes()); d.extend(own); vec![(to, ts, wr), (from, fs, true)] }
        9 => { d.extend(3u32.to_le_bytes()); d.extend(w); d.extend(1u64.to_le_bytes()); d.push(b's'); d.extend(amount.to_le_bytes()); d.extend(space.to_le_bytes()); d.extend(own); vec![(3, true, true), (if r.p(90) { 14 } else { to }, false, wr)] }
        10 => { d.extend(11u32.to_le_bytes()); d.extend(amount.to_le_bytes()); d.extend(1u64.to_le_bytes()); d.push(b's'); d.extend(A.to_bytes()); vec![(14, false, true), (3, true, false), (to, false, wr)] }
        11 => { d.extend(9u32.to_le_bytes()); d.extend(w); d.extend(1u64.to_le_bytes()); d.push(b's'); d.extend(space.to_le_bytes()); d.extend(own); vec![(14, false, wr), (3, true, false)] }
        _ => { d.extend(10u32.to_le_bytes()); d.extend(w); d.extend(1u64.to_le_bytes()); d.push(b's'); d.extend(own); vec![(14, false, wr), (3, true, false)] }
    };
    (m, d)
}
fn script(r: &mut Rng, me: Key, metas: &[(Key, bool, bool)], lens: &[usize; 3], depth: u64, kind: u64) -> Vec<Step> {
    let mut s = vec![]; let hd = |o: u64| HEAP + o;
    let len = |k: Key| match k { 0 => 7000, 1 => lens[0], 2 => lens[1], 11 => 40, 12 => 17, _ => 0 };
    let lay = layout(metas, &len); let has = |k: Key| metas.iter().any(|m| m.0 == k); let rec = |k: Key| lay.iter().find(|x| x.0 == k).unwrap().1;
    let steps = 1 + r.to(if depth == 1 { 5 } else { 3 });
    for _ in 0..steps {
        match (kind, r.to(10)) {
            (0, _) => crypto(r, &mut s),
            (_, 0..=2) => small(r, &mut s),
            (_, 3) => { // lamports by hand, between accounts that are passed
                let (x, y) = (r.of(metas).0, r.of(metas).0); if x == y || x >= 8 && x < 14 || y >= 8 && y < 14 { continue }
                // all of what an account has after a transfer is not known here: amounts are small, or the whole start balance
                let v = r.of(&[1u64, 1000, 99_999_000_000]); let (p, q) = (rec(x) + 72, rec(y) + 72);
                if matches!(x, 0 | 1 | 2) { s.push(Step::Put(p, 100_000_000_000 - v)); s.push(Step::Get(q)); if matches!(y, 0 | 1 | 2 | 3) { s.push(Step::Put(q, 100_000_000_000 + v)) } else { s.push(Step::Put(q, v)) } } }
            (_, 4) => { let k = r.of(metas).0; if matches!(k, 8 | 9 | 10 | 13) { continue } s.push(Step::Get(rec(k) + r.of(&[72u64, 80, 40, 0, 88]))) ; }
            (_, 5) => { let k = if me == 9 { 1 } else { 2 }; if has(k) { let l = r.of(&[0u64, 8, 64, 200, 10_304]); s.push(Step::Put(rec(k) + 80, l)); if r.p(40) { s.push(Step::Put(rec(k) + 88 + r.to(8) * 8, r.n())) } } }
            (_, 6) => { let k = if me == 9 { 1 } else { 2 }; if has(k) { let o = if r.p(80) { r.to(lens[k - 1].max(8) as u64 / 8) * 8 } else { 8 * r.to(200) }; s.push(Step::Put(rec(k) + 88 + o, r.n())) } }
            _ => {
                let mut c;
                if r.p(50) || depth >= 5 {
                    let (m, d) = system(r); c = Call { rust: r.p(50), prog: 8, metas: m, data: Data::Raw(d), infos: vec![], seeds: vec![], bad: None };
                } else {
                    let prog = if r.p(70) { if r.p(50) { me } else { 19 - me } } else { 9 };
                    let mut m: Vec<(Key, bool, bool)> = vec![];
                    for x in metas { if x.0 != 0 && r.p(75) { let y = (x.0, x.1 && r.p(90), x.2 && r.p(90)); m.push(y); if r.p(6) { m.push((y.0, r.p(50) && y.1, r.p(50) && y.2)) } } }
                    if !m.iter().any(|x| x.0 == prog) { m.push((prog, false, false)) }
                    for p in [5, 6] { if let Some(x) = m.iter_mut().find(|x| x.0 == p) { if r.p(30) && p == if me == 9 { 5 } else { 6 } { x.1 = true } } }
                    let st = script(r, prog, &m, lens, depth + 1, kind);
                    c = Call { rust: r.p(50), prog, metas: m, data: Data::Script(st), infos: vec![], seeds: vec![], bad: None };
                }
                let mine = if me == 9 { A } else { B };
                if c.metas.iter().any(|x| x.1 && x.0 == if me == 9 { 5 } else { 6 }) || r.p(5) { let b = bump(&mine); c.seeds.push(vec![b"v".to_vec(), vec![if r.p(98) { b } else { b - 1 }]]); if r.p(5) { c.seeds.push(vec![]) } }
                for l in &lay { if matches!(l.0, 8 | 9 | 10 | 13) { continue } if c.metas.iter().any(|m| m.0 == l.0) && !r.p(1) || r.p(15) { c.infos.push(l.0) } }
                if r.p(10) { c.infos.reverse() } if r.p(2) && !c.infos.is_empty() { c.bad = Some((r.to(c.infos.len() as u64) as usize, r.to(4) as u8)) }
                s.push(Step::Call(Box::new(c)));
                if r.p(40) { s.push(Step::S(id("sol_get_return_data"), [hd(0x900), 64, hd(0xe00), 0, 0])) }
            }
        }
    }
    if r.p(3) { s.push(Step::Exit(r.of(&[1u64, 1 << 32, 3 << 32, 99 << 32, (3 << 32) + 1]))) }
    if depth == 1 && has(0) {
        s.push(Step::S(id("sol_memcpy_"), [rec(0) + 88, NOTES, 1024, 0, 0])); s.push(Step::S(id("sol_memcpy_"), [rec(0) + 88 + 1024, HEAP, 0x1200, 0, 0]));
    } else if r.p(70) { s.push(Step::S(id("sol_set_return_data"), [NOTES, r.of(&[8u64, 64, 200]), 0, 0, 0])) }
    s
}
fn gen(r: &mut Rng) -> Case {
    let kind = if r.p(40) { 0 } else { 1 };
    let lens = [r.of(&[0usize, 8, 64, 200]), r.of(&[0usize, 8, 64, 200]), 0];
    let n = if kind == 0 { 1 } else { 1 + r.to(3) };
    let ixs = (0..n).map(|_| {
        if kind == 1 && r.p(20) { let (m, d) = system(r); return Ix { prog: 8, metas: m.into_iter().map(|x| (x.0, x.1 && matches!(x.0, 3 | 4), x.2)).collect(), data: Data::Raw(d) } }
        let prog = if kind == 0 || r.p(80) { 9 } else { 10 };
        let mut m: Vec<(Key, bool, bool)> = if prog == 9 { vec![(0, false, true)] } else { vec![] };
        if kind == 1 { for k in [1, 2, 3, 4, 5, 6, 7, 14, 15, 16, 11, 12, 13] { let k: Key = k; if r.p(if k < 8 { 75 } else { 25 }) { m.push((k, matches!(k, 3 | 4) && r.p(93), !matches!(k, 11..=13) && r.p(93))); if r.p(4) { let y = *m.last().unwrap(); m.push(y) } } } m.extend([(8, false, false), (9, false, false), (10, false, false)]) }
        let st = script(r, prog, &m, &lens, 1, kind);
        Ix { prog, metas: m, data: Data::Script(st) }
    }).collect();
    Case { ixs, lens, cu: if r.p(97) { 1_400_000 } else { 1000 + r.to(20_000) as u32 } }
}
fn norm(e: &str) -> String { let t = e.trim_start_matches("InstructionError("); let t = if t.len() < e.len() { t.split_once(", ").unwrap().1.trim_end_matches(')') } else { e }; t.to_string() }
fn diff(c: &Case, mode: JitMode) -> Option<(String, Out, Out)> {
    let x = run!(Ref::new(), c); let y = run!(Jit::new().with_jit_mode(mode), c);
    let k = if x.ok != y.ok { format!("RESULT litesvm {} here {}", if x.ok { "ok".into() } else { norm(&x.err) }, if y.ok { "ok" } else { &y.err }) }
        else if x.accts != y.accts { let w = x.accts.iter().zip(&y.accts).position(|(p, q)| p != q).unwrap(); let at = match (&x.accts[w], &y.accts[w]) { (Some(p), Some(q)) => p.1.iter().zip(&q.1).position(|(a, b)| a != b), _ => None }; format!("ACCOUNTS #{w} at {:?}, syscalls {:?}", at.map(|a| a / 256), used(c)) } else if x.ret != y.ret { "RETURN".into() } else if x.ok && x.cu != y.cu { format!("CU {:+}", y.cu as i64 - x.cu as i64) }
        else if x.ok && x.logs != y.logs { "LOGS".into() } else if !x.ok && x.cu != y.cu { format!("failed CU ({} / {})", norm(&x.err), y.err) } else if !x.ok && !y.err.contains(&norm(&x.err)) { format!("failed NAME {} / {}", norm(&x.err), y.err) } else { return None };
    Some((k, x, y))
}
/// The crypto syscalls of a case, to tell the kinds apart.
fn used(c: &Case) -> Vec<(u8, u64, u64)> { let mut o = vec![]; for i in &c.ixs { if let Data::Script(s) = &i.data { for t in s { if let Step::S(n, v) = t { if (9..=18).contains(n) { o.push((*n, v[0].min(300), v[1].min(3))) } } } } } o.dedup(); o }
/// Every case that is one step shorter.
fn shorter(steps: &[Step]) -> Vec<Vec<Step>> {
    let mut o = vec![];
    for i in 0..steps.len() {
        let mut v = steps.to_vec(); v.remove(i); o.push(v);
        if let Step::Call(c) = &steps[i] {
            if let Data::Script(st) = &c.data { for t in shorter(st) { let mut v = steps.to_vec(); let mut d = c.clone(); d.data = Data::Script(t); v[i] = Step::Call(d); o.push(v) } }
            if !c.seeds.is_empty() { let mut v = steps.to_vec(); let mut d = c.clone(); d.seeds.pop(); v[i] = Step::Call(d); o.push(v) }
            for j in 0..c.metas.len() { if matches!(c.data, Data::Script(_)) { let mut v = steps.to_vec(); let mut d = c.clone(); d.metas.remove(j); v[i] = Step::Call(d); o.push(v) } }
        }
    }
    o
}
fn main() {
    let v: Vec<String> = std::env::args().collect();
    let (from, secs): (u64, u64) = (v[1].parse().unwrap(), v[2].parse().unwrap()); let t = std::time::Instant::now();
    let only: Option<u64> = v.get(3).map(|_| 1);
    let mut kinds: BTreeMap<String, (u64, u64)> = BTreeMap::new(); let mut errs: BTreeMap<String, u64> = BTreeMap::new(); let (mut n, mut oks) = (0u64, 0u64);
    while t.elapsed().as_secs() < secs && only.is_none_or(|k| n < k) {
        let s = from + n; n += 1;
        let mut c = gen(&mut Rng(s.wrapping_mul(0x9E3779B97F4A7C15) | 1)); let mode = if s % 2 == 0 { JitMode::Eager } else { JitMode::OnTheFly };
        let d = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| diff(&c, mode)));
        let Ok(d) = d else { println!("PANIC seed {s}"); kinds.entry("PANIC".into()).or_insert((0, s)).0 += 1; continue };
        let Some((k, x, _)) = d else { let x = run!(Ref::new(), &c); oks += x.ok as u64; *errs.entry(norm(&x.err)).or_default() += 1; continue };
        oks += x.ok as u64; let e = kinds.entry(k.clone()).or_insert((0, s)); e.0 += 1;
        if e.0 > if k.starts_with("failed") { 1 } else { 2 } { continue }
        'again: loop {
            for i in 0..c.ixs.len() {
                let mut tries = vec![]; if c.ixs.len() > 1 { let mut d = c.clone(); d.ixs.remove(i); tries.push(d) }
                if let Data::Script(st) = &c.ixs[i].data { for t in shorter(st) { let mut d = c.clone(); d.ixs[i].data = Data::Script(t); tries.push(d) } }
                for j in 0..c.ixs[i].metas.len() { if matches!(c.ixs[i].data, Data::Script(_)) { let mut d = c.clone(); d.ixs[i].metas.remove(j); tries.push(d) } }
                for d in tries { let ok = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| diff(&d, mode))); if ok.ok().flatten().is_some_and(|z| z.0 == k) { c = d; continue 'again } }
            }
            break;
        }
        let (_, x, y) = diff(&c, mode).unwrap();
        println!("seed {s} {mode:?} {k}\n  {c:?}\n  litesvm: {} cu {} ret {:x?}\n  here:    {} cu {} ret {:x?}", x.err, x.cu, x.ret, y.err, y.cu, y.ret);
        for (i, (p, q)) in x.accts.iter().zip(&y.accts).enumerate() { if p != q { let (Some(p), Some(q)) = (p, q) else { println!("  account #{i}: {:?} / {:?}", p.as_ref().map(|p| (p.0, p.1.len())), q.as_ref().map(|p| (p.0, p.1.len()))); continue }; let f = p.1.iter().zip(&q.1).position(|(a, b)| a != b); println!("  account #{i}: lamports {} {} len {} {} owner {} first byte {:?}", p.0, q.0, p.1.len(), q.1.len(), p.2 == q.2, f.map(|f| (f, &p.1[f..(f + 32).min(p.1.len())], &q.1[f..(f + 32).min(q.1.len())]))) } }
        if x.logs != y.logs { println!("  logs {:?}\n       {:?}", x.logs, y.logs) }
    }
    println!("== {n} cases, {oks} ok; differences (count, first seed): {kinds:#?}\nsame errors: {errs:?}");
}
