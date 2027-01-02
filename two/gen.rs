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
pub const N: usize = 30;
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
    for _ in 0..1 + r.to(6) {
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
        v.push(if kind < 55 {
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
        } else if kind < 92 {
            let t = r.of(&[3u8, 9, 7, 5, 17]); let mut d = vec![t]; if t == 3 || t == 7 { d.extend(r.of(&[0u64, 5, 500, 501]).to_le_bytes()); }
            let acs = match t { 7 => vec![m(28, false, true), m(26, false, true), m(2, true, false)], 9 => vec![m(r.of(&[26usize, 27]), false, true), m(r.of(&[2usize, 5, 27, 12]), false, true), m(r.of(&[2usize, 3]), true, false)], 17 | 5 => vec![m(26, false, true), m(2, true, false)], _ => vec![m(26, false, true), m(r.of(&[27usize, 26]), false, true), m(2, r.p(95), false)] };
            Instruction { program_id: TOK, accounts: acs, data: d }
        } else { Instruction { program_id: w.keys[r.of(&[23usize, 24, 25, 7, 19, 29, 18, 21, 0, 13, 28])], accounts: (0..r.to(3)).map(|_| m(r.to(N), false, r.p(50))).collect(), data: vec![r.n() as u8 & 7, 0, 0, 0, 0] } });
    }
    v
}

fn h(b: &[u8]) -> u64 { b.iter().fold(0xcbf29ce484222325u64, |a, x| (a ^ *x as u64).wrapping_mul(0x100000001b3)) }
fn one(a: Option<&Account>) -> String { match a { Some(a) if a.lamports > 0 => format!("{}/{}/{:x}/{}/{}", a.lamports, a.data.len(), h(&a.data), &a.owner.to_string()[..4], a.executable as u8), _ => "-".into() } }
fn story(w: &W, is: &[Instruction]) -> String { let nm = |x: &Address| w.keys.iter().position(|y| y == x).map_or("?", |p| NAMES[p]); is.iter().map(|i| format!("[{} {:?} {}]", nm(&i.program_id), i.accounts.iter().map(|a| format!("{}{}{}", nm(&a.pubkey), if a.is_signer { "+s" } else { "" }, if a.is_writable { "+w" } else { "" })).collect::<Vec<_>>(), i.data.iter().take(300).map(|b| format!("{b:02x}")).collect::<String>())).collect::<Vec<_>>().join(" ") }
fn case(w: &W, seed: u64, n: u64) -> (Vec<(Address, Option<Account>)>, Vec<Instruction>) { let mut r = Rng((seed << 40 | n).wrapping_mul(0x9E3779B97F4A7C15) | 1); for _ in 0..8 { r.n(); } let st = start(w, &mut r); let is = ixs(w, &mut r, n).into_iter().filter(|i| i.program_id != CB && i.program_id != w.keys[24]).collect(); (st, is) }
