// Random transactions through two engines, same accounts, same features. duo seconds seed elfdir
use litesvm::LiteSVM;
use solana_account::{Account, AccountSharedData, ReadableAccount};
use solana_address::{address, Address};
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{v0, v1, Message, VersionedMessage};
use solana_runtime::{bank::Bank, genesis_utils::activate_feature};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use std::collections::BTreeMap;
struct Rng(u64);
impl Rng {
    fn n(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 11 }
    fn to(&mut self, k: usize) -> usize { (self.n() % k.max(1) as u64) as usize }
    fn p(&mut self, pct: u64) -> bool { self.n() % 100 < pct }
    fn of<T: Clone>(&mut self, v: &[T]) -> T { v[self.to(v.len())].clone() }
}
const SYS: Address = Address::new_from_array([0; 32]);
const CB: Address = address!("ComputeBudget111111111111111111111111111111");
const V3: Address = address!("BPFLoaderUpgradeab1e11111111111111111111111");
const TOK: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const RECENT: Address = address!("SysvarRecentB1ockHashes11111111111111111111");
const RENT: Address = address!("SysvarRent111111111111111111111111111111111");
const PB: u64 = 2575;
fn rent(n: usize) -> u64 { (128 + n as u64) * PB }
fn k(b: u8) -> Address { Address::new_from_array([b; 32]) }
const N: usize = 30;
const NAMES: [&str; N] = ["rich", "poor", "s1", "s2", "new1", "new2", "nonce", "dA", "dA2", "dB", "dAbig", "sysdata", "nobody", "incin", "A", "B", "system", "token", "cb", "rent", "recent", "instr", "clock", "noexec", "natloader", "missing", "ta1", "ta2", "mint", "v3"];
struct W { keys: Vec<Address>, kps: Vec<Keypair> }
fn world() -> W {
    let kps: Vec<_> = (0..7u8).map(|i| Keypair::new_from_array([i + 60; 32])).collect();
    let mut keys: Vec<Address> = kps.iter().map(|x| x.pubkey()).collect();
    keys.extend([k(101), k(102), k(103), k(104), k(105), k(106), address!("1nc1nerator11111111111111111111111111111111"), k(0xA1), k(0xB1), SYS, TOK, CB, RENT, RECENT,
        address!("Sysvar1nstructions1111111111111111111111111"), address!("SysvarC1ock11111111111111111111111111111111"), k(110), address!("NativeLoader1111111111111111111111111111111"), k(111), k(112), k(113), k(114), V3]);
    assert_eq!(keys.len(), N); W { keys, kps }
}
fn acc(l: u64, d: Vec<u8>, o: Address) -> Account { Account { lamports: l, data: d, owner: o, executable: false, rent_epoch: u64::MAX } }
fn program(id: Address, elf: &[u8]) -> Vec<(Address, Account)> {
    let (pd, _) = Address::find_program_address(&[id.as_ref()], &V3);
    let mut d = vec![3u8, 0, 0, 0]; d.extend([0u8; 8]); d.push(0); d.extend([0u8; 32]); d.extend(elf);
    let mut p = vec![2u8, 0, 0, 0]; p.extend(pd.as_ref());
    vec![(pd, acc(rent(d.len()), d, V3)), (id, Account { executable: true, ..acc(rent(36), p, V3) })]
}
fn ta(mint: Address, owner: Address, amt: u64) -> Vec<u8> { let mut d = vec![0u8; 165]; d[..32].copy_from_slice(mint.as_ref()); d[32..64].copy_from_slice(owner.as_ref()); d[64..72].copy_from_slice(&amt.to_le_bytes()); d[108] = 1; d }
fn start(w: &W, r: &mut Rng) -> Vec<(Address, Option<Account>)> {
    let pat = |n: usize, s: u8| (0..n).map(|i| (i as u8).wrapping_mul(7).wrapping_add(s) | 1).collect::<Vec<u8>>();
    let (a, b) = (w.keys[14], w.keys[15]); let near = |r: &mut Rng, n: usize| r.of(&[rent(n), rent(n) + 1, rent(n) + 5000, rent(n) + 1_000_000, rent(n) - 1, rent(n) / 2, 1]);
    let mut v: Vec<Option<Account>> = vec![None; N];
    v[0] = Some(acc(1_000_000_000_000, vec![], SYS));
    v[1] = r.of(&[None, Some(1), Some(4999), Some(5000), Some(5001), Some(10_000), Some(rent(0)), Some(rent(0) + 4999), Some(rent(0) + 5000), Some(rent(0) + 5001), Some(rent(0) + 10_000), Some(rent(0) / 2)]).map(|l| acc(l, vec![], SYS));
    v[2] = Some(acc(5_000_000_000, vec![], SYS)); v[3] = Some(acc(near(r, 0), vec![], SYS));
    if r.p(30) { v[4] = Some(acc(near(r, 0), vec![], SYS)); }
    v[6] = Some(acc(r.of(&[rent(80), rent(80) + 5000, rent(80) + 4999, 10_000_000]), vec![0; 80], SYS));
    let sz = |r: &mut Rng| r.of(&[0usize, 1, 8, 40, 200, 500]);
    for (i, o) in [(7, a), (8, a), (9, b)] { let n = sz(r); let l = near(r, n); v[i] = Some(acc(l, pat(n, i as u8), o)); }
    let n = r.of(&[10_240usize, 20_000, 300]); v[10] = Some(acc(rent(n) + r.of(&[0, 50_000_000]), pat(n, 10), a));
    v[11] = Some(acc(rent(50), pat(50, 11), SYS)); v[13] = if r.p(50) { Some(acc(1, vec![], SYS)) } else { None };
    v[23] = Some(acc(rent(100), pat(100, 3), a)); v[26] = Some(acc(rent(165), ta(w.keys[28], w.keys[2], 500), TOK)); v[27] = Some(acc(rent(165), ta(w.keys[28], w.keys[3], 5), TOK));
    let mut m = vec![0u8; 82]; m[0] = 1; m[4..36].copy_from_slice(w.keys[2].as_ref()); m[36] = 250; m[37] = 2; m[44] = 6; m[45] = 1; v[28] = Some(acc(rent(82), m, TOK));
    w.keys.iter().cloned().zip(v).enumerate().filter(|(i, _)| ![14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 29].contains(i)).map(|(_, x)| x).collect()
}
// a script for the script program: 8-byte words, see acct/prog
fn script(r: &mut Rng, depth: usize, out: &mut Vec<u64>) {
    let top = if r.p(60) { 2 } else { 6 }; for _ in 0..1 + r.to(top) {
        let op = r.of(&[0u64, 1, 1, 2, 3, 4, 4, 5, 6, 7, 8, 10, 10, 11, 12, 12, 13, 13, 14, 14, 14, 15, 15, 16]); let a = r.to(8) as u64; let off = r.of(&[0u64, 1, 7, 8, 39, 100, 499]);
        let w = |op: u64, a: u64, off: u64, val: u64| op | a << 8 | off << 16 | val << 32;
        match op {
            4 | 5 => { let v = r.of(&[0u64, 1, 8, 100, 500, 1000, 10_240, 10_440, 20_000, 30_300]); out.push(w(op, a, 0, v)) }
            6 => { let v = r.to(300) as u64; out.push(w(op, a, off, v)) }
            7 => { let v = (r.to(8) as u64) << 24 | (r.to(64) as u64) << 12 | r.to(100) as u64; out.push(w(op, a, off, v)) }
            8 => { let v = (r.to(200) as u64) << 16 | r.to(200) as u64; out.push(w(op, a, off, v)) }
            10 => { let (o, v) = (r.to(8) as u64, r.of(&[0u64, 1, 5000, 329_600, 1_000_000])); out.push(w(op, a, o, v)) }
            11 => { let v = r.to(2) as u64; out.push(w(op, a, 0, v)) }
            14 => { if depth > 5 { continue; } let mut s = vec![]; script(r, depth + 1, &mut s); let (fl, mask) = (r.to(4) as u64, (r.of(&[0xffu64, 0xffff, 0x00ff, r.0 & 0xffff]))); out.push(w(14, fl, mask, s.len() as u64)); out.extend(s) }
            15 => { let (fl, o, v) = ((r.to(3) as u64) << 4 | (r.to(2) as u64) << 1, r.to(8) as u64, r.of(&[0u64, 1, 100, 329_600, 2_000_000, 10_240, 20_000])); out.push(w(15, fl, o, v)) }
            _ => { let v = r.to(256) as u64; out.push(w(op, a, off, v)) }
        }
    }
}
fn ixs(w: &W, r: &mut Rng, uniq: u64) -> Vec<Instruction> {
    let m = |i: usize, s: bool, wr: bool| AccountMeta { pubkey: w.keys[i], is_signer: s, is_writable: wr }; let mut v = vec![];
    if r.p(92) { let mut u = [7u8; 32]; u[..8].copy_from_slice(&uniq.to_le_bytes()); let mut d = vec![4u8]; d.extend((64u32 << 20).to_le_bytes()); if r.p(6) { d[1..5].copy_from_slice(&(r.of(&[0u32, 1, 9_500, 20_000, 200_000])).to_le_bytes()); } v.push(Instruction { program_id: CB, accounts: vec![AccountMeta::new_readonly(Address::new_from_array(u), false)], data: d }); }
    if r.p(25) { let t = r.of(&[1u8, 2, 2, 2, 3]); let mut d = vec![t]; match t { 1 => d.extend(r.of(&[32u32 * 1024, 256 * 1024, 40 * 1024, 1000, 257 * 1024]).to_le_bytes()), 2 => d.extend(r.of(&[0u32, 1, 150, 300, 3_000, 20_000, 300_000, 1_400_000, 2_000_000]).to_le_bytes()), _ => d.extend(r.of(&[1u64, 1_000_000, 5]).to_le_bytes()) } if r.p(3) { d.pop(); } v.push(Instruction { program_id: CB, accounts: vec![], data: d }); }
    for _ in 0..1 + r.to(3) {
        let kind = r.to(100);
        v.push(if kind < 62 {
            let mut s = vec![]; script(r, 0, &mut s); s.truncate(90); let data: Vec<u8> = s.iter().flat_map(|x| x.to_le_bytes()).collect();
            let mut acs = vec![]; for _ in 0..4 { let i = r.of(&[7usize, 7, 8, 9, 10, 11, 12, 13, 2, 5, 23, 26]); acs.push(m(i, false, r.p(85))); }
            let s4 = r.of(&[2usize, 3, 4, 5, 0]); acs.push(m(s4, r.p(95), r.p(95))); for _ in 0..r.to(3) { let i = r.to(N); acs.push(m(i, false, r.p(40))); }
            acs.extend([m(16, false, false), m(14, false, false), m(15, false, false)]); Instruction { program_id: w.keys[r.of(&[14usize, 15])], accounts: acs, data }
        } else if kind < 82 {
            let t = r.of(&[0u32, 0, 1, 2, 2, 2, 4, 5, 6, 7, 8, 8, 12, 3, 11]); let mut d = t.to_le_bytes().to_vec(); let from = r.of(&[2usize, 3, 4, 0, 1, 11, 6]); let to = r.of(&[2usize, 3, 4, 5, 7, 12, 13, 16, 26]);
            let lam = r.of(&[0u64, 1, 5000, rent(0), rent(0) - 1, rent(40), rent(200), 1_000_000, 5_000_000_000]); let sp = r.of(&[0u64, 40, 200, 80, 10_240, 10 << 20, (10 << 20) + 1]); let ow = w.keys[r.of(&[14usize, 15, 16, 17])];
            let acs = match t {
                0 => { d.extend(lam.to_le_bytes()); d.extend(sp.to_le_bytes()); d.extend(ow.as_ref()); vec![m(from, r.p(96), r.p(97)), m(r.of(&[4usize, 5, 3]), r.p(96), r.p(97))] }
                1 => { d.extend(ow.as_ref()); vec![m(from, r.p(95), true)] } 2 => { d.extend(lam.to_le_bytes()); vec![m(from, r.p(96), r.p(97)), m(to, false, r.p(97))] }
                8 => { d.extend(sp.to_le_bytes()); vec![m(from, r.p(95), true)] }
                4 => vec![m(6, false, true), m(20, false, false), m(r.of(&[2usize, 0]), r.p(95), false)],
                5 => { d.extend(lam.to_le_bytes()); vec![m(6, false, true), m(to, false, true), m(20, false, false), m(19, false, false), m(r.of(&[2usize, 0, 6]), r.p(95), false)] }
                6 => { d.extend(w.keys[2].as_ref()); vec![m(6, r.p(20), true), m(20, false, false), m(19, false, false)] }
                7 => { d.extend(w.keys[r.of(&[2usize, 0])].as_ref()); vec![m(6, false, true), m(2, r.p(95), false)] } 12 => vec![m(6, false, true)],
                _ => { for _ in 0..r.to(60) { d.push(r.n() as u8 & 3); } (0..r.to(4)).map(|_| m(r.to(N), false, r.p(50))).collect() }
            };
            Instruction { program_id: SYS, accounts: acs, data: d }
        } else if kind < 98 {
            let t = r.of(&[3u8, 9, 7, 5, 17]); let mut d = vec![t]; if t == 3 || t == 7 { d.extend(r.of(&[0u64, 5, 500, 501]).to_le_bytes()); }
            let acs = match t { 7 => vec![m(28, false, true), m(26, false, true), m(2, true, false)], 9 => vec![m(r.of(&[26usize, 27]), false, true), m(r.of(&[2usize, 5, 27, 12]), false, true), m(r.of(&[2usize, 3]), true, false)], 17 | 5 => vec![m(26, false, true), m(2, true, false)], _ => vec![m(26, false, true), m(r.of(&[27usize, 26]), false, true), m(2, r.p(95), false)] };
            Instruction { program_id: TOK, accounts: acs, data: d }
        } else { Instruction { program_id: w.keys[r.of(&[23usize, 25, 7, 19, 29, 18, 21, 0, 13, 28])], accounts: (0..r.to(3)).map(|_| m(r.to(N), false, r.p(50))).collect(), data: vec![r.n() as u8 & 7, 0, 0, 0, 0] } });
    }
    v
}
type St = Vec<Option<(u64, Vec<u8>, Address, bool)>>;
fn main() {
    let a: Vec<String> = std::env::args().collect(); let secs: u64 = a[1].parse().unwrap(); let mut r = Rng(a[2].parse::<u64>().unwrap().wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let w = world(); let script_elf = std::fs::read(format!("{}/acctscript.so", a[3])).unwrap(); let tok = std::fs::read(format!("{}/tok.so", a[3])).unwrap();
    // the Bank
    let mut g = solana_genesis_config::GenesisConfig { rent: solana_rent::Rent::with_lamports_per_byte(PB), ..Default::default() };
    g.fee_rate_governor = solana_fee_calculator::FeeRateGovernor { lamports_per_signature: 5000, target_lamports_per_signature: 5000, target_signatures_per_slot: 0, min_lamports_per_signature: 5000, max_lamports_per_signature: 5000, burn_percent: 50 };
    g.accounts.insert(k(0xEE), acc(1_000_000_000_000_000, vec![], SYS));
    let fs = LiteSVM::mainnet_feature_set(); for id in fs.active().keys() { activate_feature(&mut g, *id); }
    for (id, ac) in [program(w.keys[14], &script_elf), program(w.keys[15], &script_elf), program(TOK, &tok)].into_iter().flatten() { g.accounts.insert(id, ac); }
    let (b0, forks) = Bank::new_with_bank_forks_for_tests(&g); let mut bank = b0;
    for s in 1..5 { bank.fill_bank_with_ticks_for_tests(); bank = Bank::new_from_parent_with_bank_forks(&forks, bank, solana_leader_schedule::SlotLeader::new_unique(), s); }
    let miss: Vec<_> = fs.active().keys().filter(|i| !bank.feature_set.is_active(i)).collect(); println!("features missing in the bank: {miss:?}; extra: {:?}", bank.feature_set.active().keys().filter(|i| !fs.is_active(i)).collect::<Vec<_>>());
    // LiteSVM with the Bank's sysvars and programs
    let mut base = LiteSVM::new().with_transaction_history(0).with_sigverify(false).with_blockhash_check(false).with_log_bytes_limit(Some(1_000_000));
    for (id, ac) in [program(w.keys[14], &script_elf), program(w.keys[15], &script_elf), program(TOK, &tok)].into_iter().flatten() { base.set_account(id, ac).unwrap(); }
    for s in ["SysvarC1ock11111111111111111111111111111111", "SysvarRent111111111111111111111111111111111", "SysvarRecentB1ockHashes11111111111111111111", "SysvarS1otHashes111111111111111111111111111", "SysvarEpochSchedu1e111111111111111111111111", "SysvarStakeHistory1111111111111111111111111", "SysvarLastRestartS1ot1111111111111111111111", "SysvarEpochRewards1111111111111111111111111"] {
        let id: Address = s.parse().unwrap(); match bank.get_account(&id) { Some(x) => { let l = base.get_account(&id); let x: Account = x.into(); if l.as_ref().map(|l| (&l.data, l.lamports)) != Some((&x.data, x.lamports)) { println!("sysvar {s}: bank {} bytes {} lamports, LiteSVM {:?}", x.data.len(), x.lamports, l.map(|l| (l.data.len(), l.lamports))); } base.set_account(id, x).unwrap() }, None => println!("bank has no {s}") }
    }
    for i in 14..N { if let (Some(x), y) = (bank.get_account(&w.keys[i]), base.get_account(&w.keys[i])) { let x: Account = x.into(); if y.as_ref().map(|y| (&y.data, y.lamports, y.owner, y.executable)) != Some((&x.data, x.lamports, x.owner, x.executable)) { println!("{}: bank {} bytes {} lamports {} {}, LiteSVM {:?}", NAMES[i], x.data.len(), x.lamports, x.owner, x.executable, y.map(|y| (y.data.len(), y.lamports, y.owner, y.executable))); base.set_account(w.keys[i], x).unwrap_or_else(|e| println!("   not set: {e:?}")); } } }
    let fixed: Vec<(Address, AccountSharedData)> = (14..N).filter_map(|i| bank.get_account(&w.keys[i]).map(|a| (w.keys[i], a))).collect(); let end = std::time::Instant::now() + std::time::Duration::from_secs(secs); let (mut n, mut ok, mut uniq) = (0u64, 0u64, 0u64); let mut errs: BTreeMap<String, u64> = BTreeMap::new(); let mut diff: BTreeMap<String, (u64, usize, String)> = BTreeMap::new();
    while std::time::Instant::now() < end {
        let mut l = base.clone(); for (id, a) in &fixed { if bank.get_account(id).as_ref() != Some(a) { bank.store_account(id, a); } } for (id, ac) in start(&w, &mut r) { let ac = ac.unwrap_or_default(); bank.store_account(&id, &AccountSharedData::from(ac.clone())); l.set_account(id, ac).unwrap(); }
        let mut story: Vec<String> = vec![];
        for _ in 0..1 + r.to(5) {
            uniq += 1; let is = ixs(&w, &mut r, uniq); let payer = w.keys[r.of(&[0usize, 0, 0, 0, 0, 1, 1, 2, 3, 4, 5, 6, 7])]; let bh = bank.last_blockhash();
            let ver = r.to(100); let msg = if ver < 50 { let mut m = Message::new(&is, Some(&payer)); m.recent_blockhash = bh; VersionedMessage::Legacy(m) } else if ver < 75 {
                let o = |r: &mut Rng, v: &[u32]| if r.p(50) { Some(r.of(v)) } else { None };
                let c = v1::TransactionConfig { priority_fee: o(&mut r, &[0, 1, 5000, 1_000_000]).map(u64::from), compute_unit_limit: if r.p(80) { Some(1_400_000) } else { o(&mut r, &[0, 150, 3000, 20_000, 1_400_001, u32::MAX]) }, loaded_accounts_data_size_limit: if r.p(80) { Some(64 << 20) } else { o(&mut r, &[0, 1, 9_500, 20_000, 65 << 20, u32::MAX]) }, heap_size: o(&mut r, &[0, 32 * 1024, 64 * 1024, 256 * 1024, 257 * 1024, 1000, 33 * 1024 + 1]) };
                match v1::Message::try_compile_with_config(&payer, &is, bh, c) { Ok(m) => VersionedMessage::V1(m), Err(_) => continue } } else { match v0::Message::try_compile(&payer, &is, &[], bh) { Ok(m) => VersionedMessage::V0(m), Err(_) => continue } };
            let nsig = msg.header().num_required_signatures as usize; let tx = VersionedTransaction { signatures: (0..nsig).map(|i| { let mut s = [0u8; 64]; s[..8].copy_from_slice(&uniq.to_le_bytes()); s[9] = i as u8; s.into() }).collect(), message: msg };
            let show = format!("{} payer {} {}", match &tx.message { VersionedMessage::Legacy(_) => "legacy".to_string(), VersionedMessage::V0(_) => "v0".into(), VersionedMessage::V1(m) => format!("v1 {:?}", m.config) }, NAMES[w.keys.iter().position(|x| *x == payer).unwrap()], is.iter().map(|i| format!("[{} {:?} {}]", w.keys.iter().position(|x| *x == i.program_id).map_or("?", |p| NAMES[p]), i.accounts.iter().map(|a| format!("{}{}{}", w.keys.iter().position(|x| *x == a.pubkey).map_or("u", |p| NAMES[p]), if a.is_signer { "+s" } else { "" }, if a.is_writable { "+w" } else { "" })).collect::<Vec<_>>(), i.data.iter().take(160).map(|b| format!("{b:02x}")).collect::<String>())).collect::<Vec<_>>().join(" "));
            let x = l.send_transaction(tx.clone()); let y = bank.process_transaction_with_metadata(tx); n += 1;
            let (xe, xm) = match &x { Ok(m) => (None, m.clone()), Err(f) => (Some(f.err.clone()), f.meta.clone()) };
            let (ye, yu, yl, yr, yf, ys) = match &y { Ok(c) => (c.status.clone().err(), c.executed_units, c.log_messages.clone().unwrap_or_default(), c.return_data.clone().map(|d| (d.program_id, d.data)), c.fee_details.total_fee(), c.loaded_account_stats.loaded_accounts_data_size), Err(e) => (Some(e.clone()), 0, vec![], None, 0, 0) };
            if xe.is_none() { ok += 1; } *errs.entry(ye.as_ref().map_or("ok".into(), |e| format!("{e:?}").split(|c: char| c == '{' || c.is_ascii_digit()).collect::<String>())).or_default() += 1;
            let sl: St = w.keys.iter().map(|i| l.get_account(i).filter(|a| a.lamports > 0).map(|a| (a.lamports, a.data, a.owner, a.executable))).collect(); let sb: St = w.keys.iter().map(|i| bank.get_account(i).filter(|a| a.lamports() > 0).map(|a| (a.lamports(), a.data().to_vec(), *a.owner(), a.executable()))).collect();
            if matches!(ye, Some(solana_transaction::TransactionError::AlreadyProcessed)) { break; } let cut = |x: &Option<(u64, Vec<u8>, Address, bool)>| x.clone().map(|mut v| { if v.1.len() == 80 { v.1[40..72].fill(0); } v }); story.push(show); let bad = |i: &usize| if *i == 6 { cut(&sl[6]) != cut(&sb[6]) } else { sl[*i] != sb[*i] }; let norm = |e: &Option<_>| e.as_ref().map_or("ok".to_string(), |e: &solana_transaction::TransactionError| format!("{e:?}"));
            let kind = if xe.is_none() != ye.is_none() { Some(format!("1 status: LiteSVM {} / Bank {}", norm(&xe), norm(&ye))) } else if (0..N).any(|i| bad(&i)) { Some(format!("2 accounts after {}: {:?}", norm(&ye), (0..N).filter(bad).map(|i| (NAMES[i], sl[i].as_ref().map(|v| (v.0, v.1.len())), sb[i].as_ref().map(|v| (v.0, v.1.len())))).collect::<Vec<_>>())) }
                else if xe != ye { Some(format!("3 error: LiteSVM {} / Bank {}", norm(&xe), norm(&ye))) } else if y.is_ok() && xm.compute_units_consumed != yu { Some(format!("4 units after {}", norm(&ye))) } else if y.is_ok() && xm.fee != yf { Some(format!("5 fee {} / {}", xm.fee, yf)) } else if y.is_ok() && xm.loaded_accounts_data_size != ys { Some(format!("6 loaded size after {}: {} / {}", norm(&ye), xm.loaded_accounts_data_size, ys)) }
                else if xe.is_none() && Some((xm.return_data.program_id, xm.return_data.data.clone())).filter(|d| !d.1.is_empty()) != yr.clone().filter(|d| !d.1.is_empty()) { Some("7 return data".into()) } else if y.is_ok() && xm.logs != yl { Some(format!("8 logs: {:?} / {:?}", xm.logs.iter().zip(&yl).find(|(a, b)| a != b), (xm.logs.len(), yl.len()))) } else { None };
            if let Some(kd) = kind { let key: String = kd.split(|c: char| c.is_ascii_digit()).collect::<Vec<_>>().join("#").chars().take(170).collect(); let len = story.iter().map(|s| s.len()).sum(); let e = diff.entry(format!("{}{key}", &kd[..1])).or_insert((0, usize::MAX, String::new())); e.0 += 1; if len < e.1 { e.1 = len; e.2 = format!("{kd}\n      units {} / {yu}\n      {}", xm.compute_units_consumed, story.join("\n      ")); } if kd.as_bytes()[0] < b'3' { break; } }
        }
    }
    println!("{n} transactions, {ok} accepted by LiteSVM; the Bank says: {errs:?}"); for (d, (c, _, s)) in &diff { println!("{c:>6} x {}\n      {}", d, s.chars().take(2600).collect::<String>()); }
}
