//! Own rebuild of the story, only real instructions after the coins are given out.
use super::*;
use crate::incentives_kit::*;
use crate::world::elf;

const S: u64 = 1_000_000_000_000; // 1,000,000 coins, 6 decimals
const C: u64 = 1_000_000;
const MINT: u64 = 1_000 * C; // coins per epoch

struct Man { kp: Keypair, coin: Address, escrow: Keypair }
struct G { svm: LiteSVM, payer: Keypair, gov: Address, inc: Address, cfg: Address, mint: Address, realm: Address,
    vault: Address, men: Vec<Man>, period: u64, len: u64, delay: u64, genesis: u64, base: Address, own_program: Address }

fn r(k: Address) -> AccountMeta { AccountMeta::new_readonly(k, false) }
fn w(k: Address) -> AccountMeta { AccountMeta::new(k, false) }
fn rs(k: Address) -> AccountMeta { AccountMeta::new_readonly(k, true) }
fn ws(k: Address) -> AccountMeta { AccountMeta::new(k, true) }
fn short(e: Result<u64, String>) -> String {
    match e { Ok(_) => "OK".into(), Err(e) => { let i = e.find("err: ").unwrap_or(0); e[i..].chars().take(52).collect() } }
}

impl G {
    /// Shares in hundredths of a percent of all coins. Man 2 also earns the rewards of the base target.
    fn new(shares: &[u64], period: u64, len: u64, delay: u64, max_targets: u64) -> G {
        assert_eq!(shares.iter().sum::<u64>(), 10_000);
        let mut svm = mainnet_svm();
        let payer = Keypair::new();
        svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
        let (gov, inc, own_program, vaults) = (Address::new_unique(), Address::new_unique(), Address::new_unique(), Address::new_unique());
        svm.add_program(gov, &elf(&std::env::var("GOV").unwrap_or("governance_module.so".into()))).unwrap();
        svm.add_program(inc, &elf("incentives_module.so")).unwrap();
        set_slot(&mut svm, 1_000);
        let cfg = create_prog_acc_kp(&mut svm, &inc, CFG_SIZE);
        let mint = Address::new_unique();
        svm.set_account(mint, Account { lamports: 10_000_000, data: make_spl_mint(6, S, &mint_auth(inc, cfg.pubkey())),
            owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
        let realm = create_prog_acc_kp(&mut svm, &gov, 88);
        let auth = Address::find_program_address(&[b"govv", realm.pubkey().as_ref()], &gov).0;
        let vault = create_tok_acc(&mut svm, &mint, &auth, 0);
        let ix = Instruction::new_with_bytes(gov, &[&[0u8][..], &period.to_le_bytes()].concat(),
            vec![ws(realm.pubkey()), r(mint), r(vault), r(auth)]);
        send_ok(&mut svm, ix, &payer, &[&payer, &realm]);
        let men: Vec<Man> = shares.iter().map(|s| {
            let kp = Keypair::new();
            svm.airdrop(&kp.pubkey(), 10_000_000_000).unwrap();
            let coin = create_tok_acc(&mut svm, &mint, &kp.pubkey(), S / 10_000 * s);
            Man { coin, escrow: create_prog_acc_kp(&mut svm, &gov, 88), kp }
        }).collect();
        let base = Address::new_unique();
        let schedule = Schedule { init_mint: MINT, ramp: 0, terminal: MINT, epoch_len: len, delay, max_targets };
        init_with_targets(&mut svm, inc, &payer, &cfg, mint, &schedule, gov, realm.pubkey(),
            &[First { key: base, kind: 0, program: vaults, weight: 5_000 }]);
        let genesis = get_slot(&svm);
        set_vault_receipt(&mut svm, base_receipt(), vaults, base, men[2].kp.pubkey(), 1_000, 0, genesis);
        G { svm, payer, gov, inc, cfg: cfg.pubkey(), mint, realm: realm.pubkey(), vault, men, period, len, delay, genesis, base, own_program }
    }
    fn go(&mut self, ix: Instruction, signers: &[Keypair]) -> Result<u64, String> {
        let payer = self.payer.insecure_clone();
        let mut all = vec![&payer]; all.extend(signers.iter());
        send_ixs_try(&mut self.svm, &[ix], &payer, &all)
    }
    fn now(&self) -> u64 { get_slot(&self.svm) }
    fn epoch(&self) -> u64 { (self.now() - self.genesis) / self.len }
    fn wait(&mut self, n: u64) { let s = self.now(); set_slot(&mut self.svm, s + n); }
    fn to(&mut self, slot: u64) { assert!(slot >= self.now()); set_slot(&mut self.svm, slot); }
    fn start(&self, e: u64) -> u64 { self.genesis + e * self.len }
    fn has(&self, i: usize) -> u64 { token_amount(&self.svm, &self.men[i].coin) }
    fn pay(&mut self, a: usize, b: usize, x: u64) {
        let ix = Instruction::new_with_bytes(TOKEN_PROGRAM_ID, &[&[3u8][..], &x.to_le_bytes()].concat(),
            vec![w(self.men[a].coin), w(self.men[b].coin), rs(self.men[a].kp.pubkey())]);
        let k = self.men[a].kp.insecure_clone(); self.go(ix, &[k]).unwrap();
    }
    fn lock_all(&mut self, i: usize) {
        let x = self.has(i); if x == 0 { return; }
        let new = read_u32(&self.svm, &self.men[i].escrow.pubkey(), 0) == 0;
        let m = &self.men[i];
        let e = if new { ws(m.escrow.pubkey()) } else { w(m.escrow.pubkey()) };
        let ix = Instruction::new_with_bytes(self.gov, &[&[1u8][..], &x.to_le_bytes()].concat(),
            vec![r(self.realm), e, rs(m.kp.pubkey()), w(m.coin), r(self.mint), w(self.vault), r(TOKEN_PROGRAM_ID)]);
        let mut s = vec![m.kp.insecure_clone()]; if new { s.push(m.escrow.insecure_clone()); }
        self.go(ix, &s).unwrap();
    }
    fn unlock_all(&mut self, i: usize) -> Result<u64, String> {
        let m = &self.men[i];
        let x = read_u64(&self.svm, &m.escrow.pubkey(), 72);
        let auth = Address::find_program_address(&[b"govv", self.realm.as_ref()], &self.gov).0;
        let ix = Instruction::new_with_bytes(self.gov, &[&[2u8][..], &x.to_le_bytes()].concat(),
            vec![r(self.realm), w(m.escrow.pubkey()), rs(m.kp.pubkey()), w(m.coin), r(self.mint), w(self.vault), r(auth), r(TOKEN_PROGRAM_ID)]);
        let k = m.kp.insecure_clone(); self.go(ix, &[k])
    }
    fn propose(&mut self, kind: u8, value: u64, key: Address) -> Address {
        let p = create_prog_acc_kp(&mut self.svm, &self.gov, 144);
        let mut d = vec![3u8, kind, 0]; d.extend_from_slice(&value.to_le_bytes());
        d.extend_from_slice(key.as_ref()); d.extend_from_slice(self.own_program.as_ref());
        let ix = Instruction::new_with_bytes(self.gov, &d, vec![w(self.realm), ws(p.pubkey()), r(self.mint)]);
        self.go(ix, &[p.insecure_clone()]).unwrap(); p.pubkey()
    }
    fn vote(&mut self, p: Address, i: usize) {
        let m = &self.men[i];
        if read_u32(&self.svm, &m.escrow.pubkey(), 0) == 0 || read_u64(&self.svm, &m.escrow.pubkey(), 72) == 0 { return; }
        let rec = Address::find_program_address(&[b"govr", p.as_ref(), m.kp.pubkey().as_ref()], &self.gov).0;
        let ix = Instruction::new_with_bytes(self.gov, &[4], vec![w(p), w(m.escrow.pubkey()), w(rec), ws(m.kp.pubkey()), r(SYS), r(self.realm)]);
        let k = m.kp.insecure_clone(); self.go(ix, &[k]).unwrap();
    }
    fn decide(&mut self, p: Address) -> Result<u64, String> {
        self.go(Instruction::new_with_bytes(self.gov, &[5], vec![w(p), r(self.realm), r(self.mint)]), &[])
    }
    fn pass(&mut self, kind: u8, value: u64, key: Address, who: &[usize]) -> Address {
        let p = self.propose(kind, value, key); for &i in who { self.vote(p, i); } self.decide(p).unwrap(); p
    }
    fn veto(&mut self, p: Address, who: &[usize]) -> Result<u64, String> {
        let n = read_u64(&self.svm, &p, 40);
        let v = self.propose(3, n, p); for &i in who { self.vote(v, i); }
        self.go(Instruction::new_with_bytes(self.gov, &[9], vec![w(v), w(p), r(self.realm), r(self.mint)]), &[])
    }
    fn target(&self, key: Address) -> Address { target_of(self.inc, self.cfg, key) }
    fn add(&mut self, p: Address, key: Address) -> Result<u64, String> {
        self.go(ix_add_target(self.inc, self.cfg, p, self.payer.pubkey(), key), &[])
    }
    fn weight(&mut self, p: Address, key: Address) -> Result<u64, String> {
        self.go(ix_apply_weight(self.inc, self.cfg, p, self.payer.pubkey(), self.target(key)), &[])
    }
    /// The loan: lender 1 gives `b` to Alice 0; she votes, decides and applies in this one slot.
    fn loan(&mut self, b: u64, votes: &[(u8, u64, Address)]) -> Vec<Address> {
        let slot = self.now();
        if b > 0 { self.pay(1, 0, S / 10_000 * b); }
        self.lock_all(0);
        let ps = votes.iter().map(|&(k, v, key)| { let p = self.pass(k, v, key, &[0]); self.add(p, key).unwrap(); p }).collect();
        assert_eq!(slot, self.now());
        ps
    }
    /// One voting period later the coins are free, not a slot earlier; the loan goes back at once.
    fn give_back(&mut self, b: u64) {
        let p = self.period; self.wait(p - 1); self.unlock_all(0).unwrap_err(); self.wait(1); self.unlock_all(0).unwrap();
        if b > 0 { self.pay(0, 1, S / 10_000 * b); }
    }
    /// Epoch `e` for the owner `i` of `receipt`: open its pool, points in the last slot. The claim comes with `claim`.
    fn earn(&mut self, key: Address, receipt: Address, i: usize, e: u64) -> bool {
        let t = self.target(key); let (s, end) = (self.start(e), self.start(e + 1));
        if self.now() < s { self.to(s); }
        let _ = self.go(ix_open_pool(self.inc, self.cfg, t, self.payer.pubkey(), e), &[]);
        let k = self.men[i].kp.insecure_clone(); let chk = checkpoint_of(self.inc, self.cfg, receipt);
        if self.svm.get_account(&chk).is_none() { let _ = self.go(ix_open_checkpoint(self.inc, self.cfg, t, receipt, k.pubkey()), &[k.insecure_clone()]); }
        self.to(end - 1);
        self.go(ix_submit(self.inc, self.cfg, t, pool_of(self.inc, t, e), chk, receipt, k.pubkey(), true), &[k]).is_ok()
    }
    fn claim(&mut self, key: Address, receipt: Address, i: usize, e: u64) -> u64 {
        let t = self.target(key); let k = self.men[i].kp.insecure_clone(); let had = self.has(i);
        let ix = ix_claim(self.inc, self.cfg, pool_of(self.inc, t, e), checkpoint_of(self.inc, self.cfg, receipt), k.pubkey(), self.mint, self.men[i].coin);
        let _ = self.go(ix, &[k]); self.has(i) - had
    }
    /// Alice's receipt of her own program: nobody else can get one.
    fn own_receipt(&mut self, key: Address) -> Address {
        let a = Address::new_unique(); let (p, o, s) = (self.own_program, self.men[0].kp.pubkey(), self.now());
        set_vault_receipt(&mut self.svm, a, p, key, o, 1_000, 0, s); a
    }
    /// What Alice gets in each epoch from `e0` on, whole coins.
    fn harvest(&mut self, key: Address, receipt: Address, e0: u64, n: u64) -> Vec<u64> {
        let mut out = vec![];
        for e in e0..e0 + n {
            let ok = self.earn(key, receipt, 0, e);
            // the claim opens in the middle of the next epoch; the next pool opens there too
            let (t, next) = (self.target(key), self.start(e + 1)); self.to(next);
            let _ = self.go(ix_open_pool(self.inc, self.cfg, t, self.payer.pubkey(), e + 1), &[]);
            let half = self.len / 2; self.wait(half);
            out.push(if ok { self.claim(key, receipt, 0, e) / C } else { 0 });
        }
        out
    }
}
fn base_receipt() -> Address { Address::new_from_array([7; 32]) }

/// Who can: own share a, loan b, in hundredths of a percent; everybody else votes for the veto.
#[test]
fn t1_who_can() {
    for (a, b) in [(3400, 1601), (3400, 3199), (3400, 3200), (3400, 3300), (2500, 4999), (2500, 5000), (1000, 7999), (1000, 8000),
        (4500, 999), (4500, 1000), (4900, 199), (4900, 200), (100, 9799), (100, 9800), (0, 10000)] {
        let rest = 10_000 - a - b;
        let mut g = G::new(&[a, b, rest], 100, 100, 2, 4);
        let key = Address::new_unique();
        let p = g.loan(b, &[(0, 1500, key)])[0];
        g.give_back(b);
        for i in [1, 2] { g.lock_all(i); }
        let v = g.veto(p, &[1, 2]);
        println!("own {a} lent {b}: others {} against {}: {}", 10_000 - a, a + b, short(v.clone()));
        let repaired = std::env::var("GOV").is_ok();
        assert_eq!(v.is_ok(), if repaired { 10_000 - a > 5_000 } else { 10_000 - a > a + b || a == 0 });
    }
    // two lenders instead of one: the same sum
    for b in [1599, 1600] {
        let mut g = G::new(&[3400, b, 5000 - b, 1600], 100, 100, 2, 4);
        g.pay(3, 0, S / 10_000 * 1600);
        let p = g.loan(b, &[(0, 1500, Address::new_unique())])[0];
        g.give_back(b); g.pay(0, 3, S / 10_000 * 1600);
        for i in 1..4 { g.lock_all(i); }
        println!("two lenders 1600 + {b}: {}", short(g.veto(p, &[1, 2, 3])));
    }
}

/// Every other way out, own 34 %, lent 33 %.
#[test]
fn t2_ways_out() {
    let key = Address::new_unique();
    for late in [false, true] {
        println!("--- vote in the {} slot of an epoch", if late { "last" } else { "first" });
        let begin = |shares: &[u64]| { let mut g = G::new(shares, 100, 100, 2, 4); let s = g.start(if late { 2 } else { 1 }) - u64::from(late); g.to(s); g };
        let others = [1usize, 2];
        // A: weight votes, opened before hers and after
        let mut g = begin(&[3400, 3300, 3300]);
        let early = g.propose(1, 0, g.target(key));
        g.loan(3300, &[(0, 1500, key)]);
        let e0 = g.epoch(); let starts = read_u64(&g.svm, &g.target(key), 120);
        let receipt = g.own_receipt(key);
        g.give_back(3300);
        for i in others { g.lock_all(i); }
        println!("applied in epoch {e0}, starts with {starts}; coins free in epoch {} (slot {} of it)", g.epoch(), (g.now() - g.genesis) % 100);
        if late { println!("A weight vote opened before hers: vote is over"); } else {
            // its voting ends in the slot in which the coins are free
            println!("A weight vote opened before hers: voting ends {}, now {}", read_u64(&g.svm, &early, 120), g.now()); }
        let cut = g.pass(1, 0, g.target(key), &others);
        println!("A weight 0 before the start: {}", short(g.weight(cut, key)));
        let p2 = g.pass(0, 0, key, &others);
        println!("A second AddTarget of the same key: {}", short(g.add(p2, key)));
        g.to(g.start(starts) - 1);
        println!("A weight 0 in the last slot before the start: {}", short(g.weight(cut, key)));
        g.wait(1);
        println!("A weight 0 in the first slot of the start: {}; then waits until epoch {}", short(g.weight(cut, key)), read_u64(&g.svm, &g.target(key), 120));
        println!("A minted to Alice per epoch from {starts}: {:?}", g.harvest(key, receipt, starts, 5));

        // B: the rate to 0 for everybody
        let mut g = begin(&[3400, 3300, 3300]);
        g.loan(3300, &[(0, 1500, key)]);
        let receipt = g.own_receipt(key);
        g.give_back(3300);
        for i in others { g.lock_all(i); }
        let rate = g.pass(2, 0, key, &others);
        let cut = g.pass(1, 0, g.target(key), &others);
        println!("B rate 0: {}; starts with epoch {}", short(g.go(ix_apply_rate(g.inc, g.cfg, rate, g.payer.pubkey()), &[])), read_u64(&g.svm, &g.cfg, 176));
        g.to(g.start(starts)); g.weight(cut, key).unwrap();
        println!("B minted to Alice per epoch from {starts}: {:?}", g.harvest(key, receipt, starts, 5));
    }
}

/// Coins minted to others after the vote count for the veto: at exactly 32 % the rewards of one epoch are enough.
#[test]
fn t3_new_coins() {
    for b in [3200, 3204, 3205, 3300] {
        let mut g = G::new(&[3400, b, 6600 - b], 100, 100, 2, 4);
        assert!(g.earn(g.base, base_receipt(), 2, 0));
        let s = g.start(1); g.to(s);
        let p = g.loan(b, &[(0, 1500, Address::new_unique())])[0];
        g.wait(50); let got = g.claim(g.base, base_receipt(), 2, 0);
        g.wait(49); g.unlock_all(0).unwrap_err(); g.wait(1); g.unlock_all(0).unwrap(); g.pay(0, 1, S / 10_000 * b);
        for i in [1, 2] { g.lock_all(i); }
        println!("lent {b}: others got {} new coins of 1,000,000: {}", got / C, short(g.veto(p, &[1, 2])));
    }
    // burning by the others before the veto opens
    let mut g = G::new(&[3400, 3200, 3400], 100, 100, 2, 4);
    let p = g.loan(3200, &[(0, 1500, Address::new_unique())])[0]; g.give_back(3200);
    let ix = Instruction::new_with_bytes(TOKEN_PROGRAM_ID, &[&[8u8][..], &(S / 10).to_le_bytes()].concat(), vec![w(g.men[2].coin), w(g.mint), rs(g.men[2].kp.pubkey())]);
    let k = g.men[2].kp.insecure_clone(); g.go(ix, &[k]).unwrap();
    for i in [1, 2] { g.lock_all(i); }
    println!("others burn 10 % first: {}", short(g.veto(p, &[1, 2])));
}

/// One loan, all free places, weight 0. Afterwards the others want a target of their own.
#[test]
fn t4_all_places() {
    for b in [3100, 3300] {
        let mut g = G::new(&[3400, b, 6600 - b], 100, 100, 2, 4);
        let keys: Vec<Address> = (0..3).map(|_| Address::new_unique()).collect();
        let ps = g.loan(b, &keys.iter().map(|k| (0, 0, *k)).collect::<Vec<_>>());
        g.give_back(b);
        for i in [1, 2] { g.lock_all(i); }
        for (p, k) in ps.iter().zip(&keys) {
            let v = g.veto(*p, &[1, 2]); let ok = v.is_ok();
            println!("lent {b}: veto of an empty target: {}", short(v));
            if ok { let ix = ix_veto_add(g.inc, g.cfg, *p, g.target(*k), g.payer.pubkey()); g.go(ix, &[]).unwrap(); }
        }
        for e in [4, 40] {
            let s = g.start(e); g.to(s);
            let key = Address::new_unique(); let p = g.pass(0, 1500, key, &[1, 2]);
            println!("   epoch {e}: places {} of {}; the others add their target: {}", read_u64(&g.svm, &g.cfg, 184), read_u64(&g.svm, &g.cfg, 152), short(g.add(p, key)));
        }
    }
}

/// A raise of a target that has weight 0 waits untouched too. First everybody else adds the target with weight 0.
#[test]
fn t5_raise_from_zero() {
    for b in [3100, 3300] {
        let mut g = G::new(&[3400, b, 6600 - b], 100, 100, 2, 4);
        let key = Address::new_unique();
        for i in [1, 2] { g.lock_all(i); }
        let p = g.pass(0, 0, key, &[1, 2]); g.add(p, key).unwrap();
        let s = g.start(5); g.to(s);
        for i in [1, 2] { g.unlock_all(i).unwrap(); }
        g.pay(1, 0, S / 10_000 * b); g.lock_all(0);
        let t = g.target(key); let raise = g.pass(1, 1500, t, &[0]); g.weight(raise, key).unwrap();
        g.give_back(b);
        for i in [1, 2] { g.lock_all(i); }
        let cut = g.pass(1, 0, t, &[1, 2]);
        println!("raise from 0 with lent {b}: a later vote for 0: {}; veto: {}", short(g.weight(cut, key)), short(g.veto(raise, &[1, 2])));
    }
}

/// The same for a target that has weight: a later vote takes the place of the raise at once.
#[test]
fn t6_raise_of_a_live_target() {
    let mut g = G::new(&[3400, 3300, 3300], 100, 100, 2, 4);
    g.pay(1, 0, S / 10_000 * 3300); g.lock_all(0);
    let (key, t) = (g.base, g.target(g.base));
    let raise = g.pass(1, 9000, t, &[0]); g.weight(raise, key).unwrap();
    g.give_back(3300);
    for i in [1, 2] { g.lock_all(i); }
    let cut = g.pass(1, 5000, t, &[1, 2]);
    println!("raise of a live target: veto: {}; a later vote: {}", short(g.veto(raise, &[1, 2])), short(g.weight(cut, key)));
}

/// What a veto still needs: exactly half is not enough, one coin more is (only with the repair).
#[test]
fn t7_half() {
    for (kind, veto) in [(0u8, 5000u64), (0, 5001), (0, 6700), (0, 6701), (1, 5000), (1, 5001), (2, 5001), (2, 6700), (2, 6701)] {
        // 0 votes 67 % for, the veto comes from other coins of the same people later
        let mut g = G::new(&[6700, 3300, 0], 100, 100, 2, 4);
        let key = Address::new_unique();
        g.lock_all(0);
        let of = if kind == 1 { g.target(g.base) } else { key };
        let p = g.pass(kind, 100, of, &[0]);
        g.wait(100); g.unlock_all(0).unwrap();
        g.pay(0, 2, S / 10_000 * veto.min(6700)); if veto > 6700 { g.pay(1, 2, S / 10_000 * (veto - 6700)); }
        g.lock_all(2);
        println!("kind {kind}, passed with 6700, veto {veto}: {}", short(g.veto(p, &[2])));
    }
}

/// Other schedules (voting period 100): Alice's paid epochs with only the weight cut, and with the rate at 0 as well.
#[test]
fn t8_schedules() {
    let key = Address::new_unique();
    for (len, delay) in [(200u64, 1u64), (100, 2), (50, 4), (1000, 2)] { for late in [false, true] { for rate0 in [false, true] {
        let mut g = G::new(&[3400, 3300, 3300], 100, len, delay, 4);
        let s = g.start(if late { 2 } else { 1 }) - u64::from(late); g.to(s);
        g.loan(3300, &[(0, 1500, key)]);
        let starts = read_u64(&g.svm, &g.target(key), 120); let left = g.start(starts) - g.now();
        let receipt = g.own_receipt(key); g.give_back(3300);
        for i in [1, 2] { g.lock_all(i); }
        if rate0 { let p = g.pass(2, 0, key, &[1, 2]); let ix = ix_apply_rate(g.inc, g.cfg, p, g.payer.pubkey()); g.go(ix, &[]).unwrap(); }
        let cut = g.pass(1, 0, g.target(key), &[1, 2]);
        let s = g.start(starts); g.to(s); g.weight(cut, key).unwrap();
        println!("epoch {len}, delay {delay}, {} slot, start {left} slots after the apply, rate 0 {rate0}: {:?}", if late { "last" } else { "first" }, g.harvest(key, receipt, starts, delay + 3));
    } } }
}
