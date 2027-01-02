// Random token instructions through two builds of the same program.
// play A.so B.so token|token2022 seconds seed
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::{address, Address};
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::collections::BTreeMap;
struct Rng(u64);
impl Rng {
    fn n(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 11 }
    fn to(&mut self, k: usize) -> usize { (self.n() % k as u64) as usize }
    fn p(&mut self, pct: u64) -> bool { self.n() % 100 < pct }
    fn of<T: Clone>(&mut self, v: &[T]) -> T { v[self.to(v.len())].clone() }
}
const TOK: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const T22: Address = address!("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const RENT: Address = address!("SysvarRent111111111111111111111111111111111");
const NAMES: [&str; 24] = ["payer","o1","o2","mint","mint2","nativemint","a1","a2","a3frozen","a4closeauth","n1","n2","ams","amu","amx","ms","msuninit","msother","uninitacc","uninitmint","rent","a5mint2","dest","uninitms"];
fn ta(mint: &Address, owner: &Address, amt: u64, del: Option<(Address, u64)>, native: Option<u64>, state: u8, close: Option<Address>) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    d[..32].copy_from_slice(mint.as_ref()); d[32..64].copy_from_slice(owner.as_ref()); d[64..72].copy_from_slice(&amt.to_le_bytes());
    if let Some((k, a)) = del { d[72] = 1; d[76..108].copy_from_slice(k.as_ref()); d[121..129].copy_from_slice(&a.to_le_bytes()); }
    d[108] = state;
    if let Some(r) = native { d[109] = 1; d[113..121].copy_from_slice(&r.to_le_bytes()); }
    if let Some(c) = close { d[129] = 1; d[133..165].copy_from_slice(c.as_ref()); }
    d
}
fn mint(auth: Option<Address>, freeze: Option<Address>, supply: u64, dec: u8) -> Vec<u8> {
    let mut d = vec![0u8; 82];
    if let Some(a) = auth { d[0] = 1; d[4..36].copy_from_slice(a.as_ref()); }
    d[36..44].copy_from_slice(&supply.to_le_bytes()); d[44] = dec; d[45] = 1;
    if let Some(a) = freeze { d[46] = 1; d[50..82].copy_from_slice(a.as_ref()); }
    d
}
fn ms(m: u8, s: &[Address], init: bool) -> Vec<u8> {
    let mut d = vec![0u8; 355]; d[0] = m; d[1] = s.len() as u8; d[2] = init as u8;
    for (i, k) in s.iter().enumerate() { d[3 + 32 * i..35 + 32 * i].copy_from_slice(k.as_ref()); } d
}
struct W { prog: Address, k: Vec<Address>, kp: Vec<Keypair> }
impl W {
    fn new(prog: Address) -> W {
        let kp: Vec<_> = (0..3u8).map(|i| Keypair::new_from_array([i + 40; 32])).collect();
        let mut k: Vec<Address> = kp.iter().map(|x| x.pubkey()).collect();
        for i in 3..24u8 { k.push(Address::new_from_array([i + 100; 32])); }
        k[5] = if prog == TOK { address!("So11111111111111111111111111111111111111112") } else { address!("9pan9bMn5HatX4EJdBwg9VgCa7Uz5HL8N1m5D3NdXejP") };
        k[20] = RENT;
        W { prog, k, kp }
    }
    fn world(&self, base: &LiteSVM) -> LiteSVM {
        let mut s = base.clone(); let k = &self.k; let r = |n: usize| s.minimum_balance_for_rent_exemption(n);
        let (ra, rm, rs) = (r(165), r(82), r(355));
        let other = if self.prog == TOK { T22 } else { TOK };
        let mut put = |i: usize, l: u64, d: Vec<u8>, o: Address| s.set_account(k[i], Account { lamports: l, data: d, owner: o, executable: false, rent_epoch: u64::MAX }).unwrap();
        for i in 0..3 { put(i, 10_000_000_000, vec![], Address::default()); }
        put(3, rm + 777, mint(Some(k[1]), Some(k[1]), 100_000, 6), self.prog);
        put(4, rm, mint(Some(k[15]), None, 100_000, 9), self.prog);
        put(5, rm, mint(None, None, 0, 9), self.prog);
        put(6, ra, ta(&k[3], &k[1], 1000, None, None, 1, None), self.prog);
        put(7, ra + 5_000, ta(&k[3], &k[2], 500, Some((k[1], 200)), None, 1, None), self.prog);
        put(8, ra, ta(&k[3], &k[1], 50, None, None, 2, None), self.prog);
        put(9, ra, ta(&k[3], &k[1], 0, None, None, 1, Some(k[2])), self.prog);
        put(10, ra + 90_000, ta(&k[5], &k[1], 50_000, Some((k[2], 20_000)), Some(ra), 1, None), self.prog);
        // a wrapped-SOL account made when rent was higher: its reserve is above today's minimum
        put(11, 2_039_280 + 30_000, ta(&k[5], &k[2], 30_000, None, Some(2_039_280), 1, Some(k[1])), self.prog);
        put(12, ra, ta(&k[3], &k[15], 300, None, None, 1, None), self.prog);
        put(13, ra, ta(&k[3], &k[16], 300, None, None, 1, None), self.prog);
        put(14, ra, ta(&k[3], &k[17], 300, None, None, 1, None), self.prog);
        put(15, rs + 999, ms(1, &[k[1], k[2]], true), self.prog);
        put(16, rs, ms(0, &[], false), self.prog);
        put(17, rs, ms(1, &[k[1], k[2]], true), other);
        put(18, ra, vec![0; 165], self.prog);
        put(19, rm, vec![0; 82], self.prog);
        put(21, ra, ta(&k[4], &k[1], 1000, None, None, 1, None), self.prog);
        put(22, 1_000_000, vec![], Address::default());
        put(23, rs, vec![0; 355], self.prog);
        s
    }
    // one instruction: tag, data and account indexes with flags
    fn ix(&self, r: &mut Rng, depth: u8) -> (Vec<u8>, Vec<(usize, bool, bool)>) {
        let tas = [6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 21]; let mints = [3, 4, 5, 19]; let auths = [1, 2, 15, 16, 17, 0];
        let tag = if depth == 0 && r.p(6) { 255 } else { r.of(&[0u8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 38, 45]) };
        let amt = r.of(&[0u64, 1, 50, 200, 300, 500, 1000, 20_000, 50_000, 90_000, u64::MAX]); let dec = r.of(&[6u8, 6, 9, 9, 0]);
        let key = self.k[r.of(&[1usize, 2, 15, 16, 22])];
        let mut d = vec![tag]; let mut a: Vec<(usize, bool, bool)> = vec![];
        let t = r.of(&tas); let t2 = r.of(&tas); let m = r.of(&mints); let au = r.of(&auths); let mut auth = false;
        match tag {
            0 | 20 => { d.push(dec); d.extend(key.as_ref()); if r.p(50) { d.push(1); d.extend(key.as_ref()); } else { d.push(0); } a.push((r.of(&[19, 3, 18]), false, true)); if tag == 0 { a.push((20, false, false)); } }
            1 => { a = vec![(r.of(&[18, 6, 19]), false, true), (m, false, false), (au, false, false), (20, false, false)]; }
            16 => { d.extend(key.as_ref()); a = vec![(18, false, true), (m, false, false), (20, false, false)]; }
            18 => { d.extend(key.as_ref()); a = vec![(18, false, true), (m, false, false)]; }
            2 | 19 => { d.push(r.of(&[1, 1, 2, 0, 3])); a.push((r.of(&[23, 15, 16]), false, true)); if tag == 2 { a.push((20, false, false)); } for _ in 0..r.to(4) { a.push((r.of(&[1, 2, 0]), false, false)); } }
            3 => { d.extend(amt.to_le_bytes()); a = vec![(t, false, true), (t2, false, true)]; auth = true; }
            4 => { d.extend(amt.to_le_bytes()); a = vec![(t, false, true), (r.of(&[1, 2, 22, 15]), false, false)]; auth = true; }
            5 => { a = vec![(t, false, true)]; auth = true; }
            6 => { d.push(r.to(5) as u8); if r.p(70) { d.push(1); d.extend(key.as_ref()); } else { d.push(0); } a = vec![(if r.p(70) { t } else { m }, false, true)]; auth = true; }
            7 | 14 => { d.extend(amt.to_le_bytes()); if tag == 14 { d.push(dec); } a = vec![(m, false, true), (t, false, true)]; auth = true; }
            8 | 15 => { d.extend(amt.to_le_bytes()); if tag == 15 { d.push(dec); } a = vec![(t, false, true), (m, false, true)]; auth = true; }
            9 => { a = vec![(t, false, true), (r.of(&[22, 1, t2]), false, true)]; auth = true; }
            10 | 11 => { a = vec![(t, false, true), (m, false, false)]; auth = true; }
            12 => { d.extend(amt.to_le_bytes()); d.push(dec); a = vec![(t, false, true), (m, false, false), (t2, false, true)]; auth = true; }
            13 => { d.extend(amt.to_le_bytes()); d.push(dec); a = vec![(t, false, true), (m, false, false), (r.of(&[1, 2, 22]), false, false)]; auth = true; }
            17 => { a = vec![(t, false, true)]; if r.p(40) { a.push((20, false, false)); } }
            21 | 22 => { a = vec![(r.of(&[t, m]), false, tag == 22)]; }
            23 => { d.extend(amt.to_le_bytes()); a = vec![(m, false, false)]; }
            24 => { d.extend(r.of(&["1", "0.5", "1.000001", "12.", ".", "99999999999999999999", "-1", ""]).as_bytes()); a = vec![(m, false, false)]; }
            38 => { a = vec![(r.of(&[t, m, 15, 23, 16]), false, true), (r.of(&[22, t2, 1]), false, true)]; auth = true; }
            45 => { if r.p(50) { d.push(1); d.extend(amt.to_le_bytes()); } else { d.push(0); } a = vec![(r.of(&[10, 11, t]), false, true), (r.of(&[22, 10, 11, t2]), false, true)]; auth = true; }
            _ => { for _ in 0..1 + r.to(3) { let (dd, aa) = self.ix(r, 1); d.push(aa.len() as u8); d.push(dd.len() as u8); d.extend(dd); a.extend(aa); } }
        }
        if auth { a.push((au, au < 3 && r.p(92), false)); if au > 14 && r.p(80) { a.push((r.of(&[1, 2]), true, false)); } }
        if tag != 255 && r.p(4) { d.truncate(1 + r.to(d.len())); } if tag != 255 && r.p(3) { a.pop(); }
        if r.p(3) && !a.is_empty() { let i = r.to(a.len()); a[i].2 = false; }
        (d, a)
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect(); let prog = if a[3] == "token" { TOK } else { T22 };
    let w = W::new(prog); let l = solana_sdk_ids::bpf_loader_upgradeable::id();
    let mk = |f: &str| { let mut s = LiteSVM::new().with_transaction_history(0).with_sigverify(false); s.add_program_with_loader(prog, &std::fs::read(f).unwrap(), l).unwrap(); w.world(&s) };
    let (sa, sb) = (mk(&a[1]), mk(&a[2])); let mut r = Rng(a[5].parse::<u64>().unwrap() * 0x9E3779B97F4A7C15 | 1);
    let end = std::time::Instant::now() + std::time::Duration::from_secs(a[4].parse().unwrap());
    let (mut n, mut okk, mut pertag) = (0u64, 0u64, BTreeMap::<u8, (u64, u64)>::new()); let mut diff: BTreeMap<String, (u64, String)> = BTreeMap::new(); let mut cu: BTreeMap<u8, (u64, u64, u64)> = BTreeMap::new();
    while std::time::Instant::now() < end {
        let (mut x, mut y) = (sa.clone(), sb.clone()); let mut story = vec![];
        for step in 0..1 + r.to(8) {
            let (d, ac) = w.ix(&mut r, 0);
            let show = format!("tag {} data {:?} accounts {:?}", d[0], &d[1..d.len().min(12)], ac.iter().map(|(i, s, wr)| format!("{}{}{}", NAMES[*i], if *s { "+s" } else { "" }, if *wr { "+w" } else { "" })).collect::<Vec<_>>());
            let ix = Instruction { program_id: prog, accounts: ac.iter().map(|(i, s, wr)| AccountMeta { pubkey: w.k[*i], is_signer: *s, is_writable: *wr }).collect(), data: d.clone() };
            let mut msg = Message::new(&[ix], Some(&w.k[0])); msg.recent_blockhash = x.latest_blockhash();
            let mut tx = Transaction::new_unsigned(msg); let _ = tx.try_partial_sign(&w.kp.iter().filter(|k| tx.message.account_keys[..tx.message.header.num_required_signatures as usize].contains(&k.pubkey())).collect::<Vec<_>>(), x.latest_blockhash()); let _ = step;
            let (p, q) = (x.send_transaction(tx.clone()), y.send_transaction(tx)); n += 1; let e = pertag.entry(d[0]).or_default(); e.0 += 1;
            let st = |s: &LiteSVM| w.k.iter().map(|k| s.get_account(k).map(|a| (a.lamports, a.data, a.owner))).collect::<Vec<_>>();
            let kind = match (&p, &q) {
                (Ok(m), Ok(o)) => { okk += 1; e.1 += 1; let c = cu.entry(d[0]).or_default(); c.0 += 1; c.1 += m.compute_units_consumed; c.2 += o.compute_units_consumed;
                    let (s, t) = (st(&x), st(&y)); if s != t { Some(format!("tag {} both ok, accounts differ: {:?}", d[0], (0..24).filter(|i| s[*i] != t[*i]).map(|i| (NAMES[i], s[i].as_ref().map(|v| v.0), t[i].as_ref().map(|v| v.0), (0..165).filter(|j| s[i].as_ref().and_then(|v| v.1.get(*j).copied()) != t[i].as_ref().and_then(|v| v.1.get(*j).copied())).collect::<Vec<_>>())).collect::<Vec<_>>())) } else if m.return_data.data != o.return_data.data { Some(format!("tag {} return data differs", d[0])) } else { None } }
                (Ok(_), Err(f)) => Some(format!("tag {} A ok, B refuses {:?}", d[0], f.err)), (Err(f), Ok(_)) => Some(format!("tag {} A refuses {:?}, B ok", d[0], f.err)),
                (Err(f), Err(g)) => if f.err != g.err { Some(format!("z tag {} other error {:?} / {:?}", d[0], f.err, g.err)) } else { None },
            };
            story.push(show);
            if let Some(k) = kind { let hard = !k.starts_with('z'); let e = diff.entry(k).or_insert((0, story.join("\n        "))); e.0 += 1; if story.len() < e.1.split("\n        ").count() { e.1 = story.join("\n        "); } if hard { break; } }
        }
    }
    println!("{n} transactions, {okk} accepted by both; per tag (sent, accepted): {pertag:?}");
    println!("mean CU per accepted (A, B): {:?}", cu.iter().map(|(t, c)| (t, c.1 / c.0, c.2 / c.0)).collect::<Vec<_>>());
    for (k, (c, s)) in &diff { println!("{c:>7} x {}", &k[..k.len().min(330)]); if !k.starts_with('z') { println!("        {s}"); } }
}
