//! Spot checks of sentences of the pages, on the certified programs.
use super::*;
use crate::incentives_kit::*;
use crate::world::*;
use crate::amm::*;
use crate::new_market::{market_at, Terms};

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
    fn new(shares: &[u64], period: u64, len: u64, delay: u64, max_targets: u64) -> G { G::with(shares, period, len, delay, max_targets, true) }
    /// Without `rewards` there is only a realm, and the payer can mint.
    fn with(shares: &[u64], period: u64, len: u64, delay: u64, max_targets: u64, rewards: bool) -> G {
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
        svm.set_account(mint, Account { lamports: 10_000_000, data: make_spl_mint(6, S, &if rewards { mint_auth(inc, cfg.pubkey()) } else { payer.pubkey() }),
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
        if rewards {
        init_with_targets(&mut svm, inc, &payer, &cfg, mint, &schedule, gov, realm.pubkey(),
            &[First { key: base, kind: 0, program: vaults, weight: 5_000 }]);
        }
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
}
fn base_receipt() -> Address { Address::new_from_array([7; 32]) }

impl G {
    fn all_lock(&mut self) { for i in 0..self.men.len() { self.lock_all(i); } }
    fn mint_to(&mut self, i: usize, x: u64) {
        let ix = Instruction::new_with_bytes(TOKEN_PROGRAM_ID, &[&[7u8][..], &x.to_le_bytes()].concat(),
            vec![w(self.mint), w(self.men[i].coin), rs(self.payer.pubkey())]);
        self.go(ix, &[]).unwrap();
    }
    fn burn(&mut self, i: usize, x: u64) {
        let ix = Instruction::new_with_bytes(TOKEN_PROGRAM_ID, &[&[8u8][..], &x.to_le_bytes()].concat(),
            vec![w(self.men[i].coin), w(self.mint), rs(self.men[i].kp.pubkey())]);
        let k = self.men[i].kp.insecure_clone(); self.go(ix, &[k]).unwrap();
    }
    fn vote_try(&mut self, p: Address, i: usize) -> Result<u64, String> {
        let m = &self.men[i];
        let rec = Address::find_program_address(&[b"govr", p.as_ref(), m.kp.pubkey().as_ref()], &self.gov).0;
        let ix = Instruction::new_with_bytes(self.gov, &[4], vec![w(p), w(m.escrow.pubkey()), w(rec), ws(m.kp.pubkey()), r(SYS), r(self.realm)]);
        let k = m.kp.insecure_clone(); self.go(ix, &[k])
    }
    fn close_record(&mut self, p: Address, i: usize) -> Result<u64, String> {
        let m = &self.men[i];
        let rec = Address::find_program_address(&[b"govr", p.as_ref(), m.kp.pubkey().as_ref()], &self.gov).0;
        let ix = Instruction::new_with_bytes(self.gov, &[7], vec![w(rec), r(p), ws(m.kp.pubkey())]);
        let k = m.kp.insecure_clone(); self.go(ix, &[k])
    }
    fn cfg_word(&self, at: usize) -> u64 { read_u64(&self.svm, &self.cfg, at) }
    fn rate(&mut self, p: Address) -> Result<u64, String> {
        self.go(ix_apply_rate(self.inc, self.cfg, p, self.payer.pubkey()), &[])
    }
}

const LOADER: &str = "BPFLoaderUpgradeab1e11111111111111111111111";

/// The real deploy instruction of the upgradeable loader, at the address of `at`, which has SOL already.
fn deploy_at(svm: &mut LiteSVM, payer: &Keypair, at: &Keypair) -> Result<u64, String> {
    let loader: Address = LOADER.parse().unwrap();
    let code = elf("noop.so");
    let mut data = vec![1u8, 0, 0, 0, 1]; data.extend_from_slice(payer.pubkey().as_ref()); data.extend_from_slice(&code);
    let buffer = Keypair::new().pubkey();
    svm.set_account(buffer, Account { lamports: 100_000_000, data, owner: loader, executable: false, rent_epoch: 0 }).unwrap();
    let place = Address::find_program_address(&[at.pubkey().as_ref()], &loader).0;
    let allocate = Instruction::new_with_bytes(SYS, &[&8u32.to_le_bytes()[..], &36u64.to_le_bytes()].concat(), vec![ws(at.pubkey())]);
    let assign = Instruction::new_with_bytes(SYS, &[&1u32.to_le_bytes()[..], loader.as_ref()].concat(), vec![ws(at.pubkey())]);
    let deploy = Instruction::new_with_bytes(loader, &[&2u32.to_le_bytes()[..], &(code.len() as u64).to_le_bytes()].concat(), vec![
        ws(payer.pubkey()), w(place), w(at.pubkey()), w(buffer),
        r("SysvarRent111111111111111111111111111111111".parse().unwrap()),
        r("SysvarC1ock11111111111111111111111111111111".parse().unwrap()), r(SYS), rs(payer.pubkey())]);
    send_ixs_try(svm, &[allocate, assign, deploy], payer, &[payer, at])
}

/// Op 11 with a payer that is a plain account, and with one that holds a program by then.
#[test]
fn p01_payer_kinds() {
    for kind in 0..3 {
        let mut g = G::new(&[4000, 3000, 3000], 100, 100, 2, 4);
        let key = Address::new_unique();
        g.all_lock();
        let from = Keypair::new();
        g.svm.airdrop(&from.pubkey(), 50_000_000).unwrap();
        let p = g.pass(0, 5_000, key, &[0, 1]);
        let ix = ix_add_target(g.inc, g.cfg, p, from.pubkey(), key);
        g.go(ix, &[from.insecure_clone()]).unwrap();
        let t = g.target(key);
        assert_eq!(&g.svm.get_account(&t).unwrap().data[136..168], from.pubkey().as_ref());
        let payer = g.payer.insecure_clone();
        match kind {
            1 => println!("p01 deploy: {}", short(deploy_at(&mut g.svm, &payer, &from))),
            2 => { let mut a = g.svm.get_account(&from.pubkey()).unwrap(); a.executable = true; g.svm.set_account(from.pubkey(), a).unwrap(); }
            _ => {}
        }
        let now = g.svm.get_account(&from.pubkey()).unwrap();
        println!("p01 kind {kind}: executable {} owner {} bytes {}", now.executable, now.owner, now.data.len());
        g.wait(1);
        println!("p01 kind {kind}: decision: {}", short(g.veto(p, &[0, 1, 2])));
        let ix = ix_veto_add(g.inc, g.cfg, p, t, from.pubkey());
        let sent = g.go(ix, &[]);
        let got = lamports(&g.svm, &from.pubkey()) - now.lamports;
        println!("p01 kind {kind}: Op 11: {}; SOL to the payer {got}; target left {}", short(sent), lamports(&g.svm, &t));
        g.to(g.start(6));
        let e = g.epoch();
        let ix = ix_open_pool(g.inc, g.cfg, t, g.payer.pubkey(), e);
        println!("p01 kind {kind}: a pool for it later: {}", short(g.go(ix, &[])));
    }
}

/// Shares of a vote when the number of coins changes. In hundredths of a percent of the first supply.
#[test]
fn p02_supply() {
    let u = S / 10_000;
    // (yes of the first supply, minted to man 2 during the vote and voting, burned by man 2 later, votes of the second)
    for (name, before, minted, yes, burned, against) in [
        ("minted while it runs", true, 10_000u64, 12_000u64, 8_000u64, 11_999u64),
        ("minted while it runs, all coins", true, 10_000, 12_000, 8_000, 12_000),
        ("minted before it was opened", false, 10_000, 12_000, 8_000, 7_201),
        ("no mint", true, 0, 6_000, 0, 6_001),
        ("supply doubles afterwards", true, 0, 9_900, 0, 10_001),
    ] {
        // man 0 votes yes, man 1 against later, man 2 holds the rest and burns
        let mut g = G::with(&[10_000, 0, 0], 100, 100, 2, 4, false);
        let late = name.starts_with("supply");
        if !before { g.mint_to(0, minted * u); }
        let p = g.propose(2, 100, Address::new_unique());
        if before && minted > 0 { g.mint_to(0, minted * u); }
        let all = 10_000 + minted;
        g.pay(0, 2, (all - yes) * u); g.lock_all(0); g.vote(p, 0);
        println!("p02 {name}: {yes} of {all}: {}", short(g.decide(p)));
        g.wait(100); g.unlock_all(0).unwrap();
        g.pay(0, 2, yes * u);
        if late { g.mint_to(2, 10_000 * u); }
        if burned > 0 { g.burn(2, burned * u); }
        g.pay(2, 1, against * u); g.lock_all(1);
        let now = read_u64(&g.svm, &g.mint, 36) / u;
        println!("p02 {name}: {against} of {now} against it: {}", short(g.veto(p, &[1])));
    }
}

/// A decision in the first slot of a vote: who can still act.
#[test]
fn p03_first_slot() {
    for early in [true, false] {
        let mut g = G::with(&[5_010, 3_990, 1_000], 1_000, 100, 2, 4, false);
        g.all_lock();
        let p = g.propose(2, 100, Address::new_unique());
        g.vote(p, 0);
        g.wait(1);
        if early { g.decide(p).unwrap(); }
        println!("p03 early {early}: second voter: {}", short(g.vote_try(p, 1)));
        println!("p03 early {early}: record back: {}", short(g.close_record(p, 0)));
        if !early { g.decide(p).unwrap(); }
        println!("p03 early {early}: yes {}", read_u64(&g.svm, &p, 136) / (S / 10_000));
        println!("p03 early {early}: everybody but the first against it (4990): {}", short(g.veto(p, &[1, 2])));
        g.wait(1_000);
        println!("p03 early {early}: record back after the end: {}", short(g.close_record(p, 0)));
        // coins change hands: how many are needed
        g.unlock_all(0).unwrap(); g.pay(0, 2, 30 * (S / 10_000));
        g.unlock_all(2).unwrap(); g.lock_all(2);
        println!("p03 early {early}: 5020 against it: {}", short(g.veto(p, &[1, 2])));
    }
}

/// Which of three rates waits at the end.
#[test]
fn p04_numbers() {
    for (name, third, first_used) in [("without a third", false, false), ("with a third", true, false), ("first one used first", true, true)] {
        let mut g = G::new(&[4000, 3000, 3000], 100, 100, 2, 4);
        g.all_lock();
        let _zero = g.propose(2, 1, Address::new_unique());
        let a = g.pass(2, 10_000, Address::new_unique(), &[0, 1]);
        let b = g.pass(2, 500, Address::new_unique(), &[0, 1]);
        if first_used { g.rate(a).unwrap(); }
        g.rate(b).unwrap();
        let e = g.cfg_word(176); g.to(g.start(e));
        if third {
            let c = g.pass(2, 400, Address::new_unique(), &[0, 1]);
            g.rate(c).unwrap(); g.veto(c, &[0, 1, 2]).unwrap();
            let ix = ix_veto_rate(g.inc, g.cfg, c); g.go(ix, &[]).unwrap();
        }
        println!("p04 {name}: {}; active {} waiting {} from epoch {} number {}", short(g.rate(a)), g.cfg_word(160), g.cfg_word(168), g.cfg_word(176), g.cfg_word(184 + 8));
        if third && !first_used {
            println!("p04 {name}: decision on the first: {}", short(g.veto(a, &[0, 1, 2])));
            let ix = ix_veto_rate(g.inc, g.cfg, a);
            println!("p04 {name}: taken out: {}; active {} waiting {}", short(g.go(ix, &[])), g.cfg_word(160), g.cfg_word(168));
        }
    }
}

const M: u64 = 1_000_000 * U; // a price of $1,000,000: the smallest unit is worth a dollar

/// A side that was cut: 21 units stand for 10 contracts. Three small longs of two units each, and Dan with 15.
struct Cut { w: World, mkt: Address, small: Vec<Owner>, dan: Owner, cat: Owner }
fn cut() -> Cut {
    let mut w = World::new();
    let terms = Terms { min_mm: 1, ..w.terms() };
    let (dex, mint) = (w.dex, w.mint);
    let mkt = market_at(&mut w.svm, &w.payer, w.core, dex, mint, &w.admin, M, &terms);
    w.markets.push(mkt);
    let small: Vec<Owner> = (0..3).map(|_| w.owner(400_000)).collect();
    let (dan, bob, cat) = (w.owner(1_000 * U), w.owner(1_200_000), w.owner(1_000 * U));
    for s in &small { w.trade(mkt, s, &bob, 2).unwrap(); }
    w.trade(mkt, &dan, &bob, 5).unwrap();
    w.trade(mkt, &dan, &cat, 10).unwrap();
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, mkt, 100 * U);
    for _ in 0..40 {
        let p = w.of_market(mkt, "markPrice"); w.wait(2); w.price(mkt, p + p * 70 / 10_000); w.keeper_if();
        let ix = w.whole_portfolio_ix(vec![12], bob.pfl);
        if w.send(ix, &[]).is_ok() && w.markets_of(bob.pfl).is_empty() { break; }
    }
    assert!(w.markets_of(bob.pfl).is_empty());
    println!("cut: contracts {} units {} price {}", w.of_market(mkt, "oiLong"), w.of_market(mkt, "rawBasisLong"), w.of_market(mkt, "markPrice") / U);
    Cut { w, mkt, small, dan, cat }
}
fn worth(c: &Cut, o: &Owner) -> u64 {
    c.w.units(o, c.mkt) * c.w.of_market(c.mkt, "oiLong") / c.w.of_market(c.mkt, "rawBasisLong")
}

/// A position of less than one contract of a cut side, when little is left of its lock.
#[test]
fn p05_less_than_one() {
    for end in ["Op 12", "Op 13", "takeover", "Op 12 and 27"] {
        let mut c = cut();
        let (mkt, pfl) = (c.mkt, c.small[0].pfl);
        // only what the margin needs stays in the portfolio
        c.w.refresh(pfl);
        let free = c.w.of_portfolio(pfl, "capital");
        for part in [100u64, 90, 80, 70, 60, 50] { if c.w.withdraw(&c.small[0], free * part / 100).is_ok() { break; } }
        let mut closed = false;
        for _ in 0..400 {
            let p = c.w.of_market(mkt, "markPrice"); c.w.wait(2); c.w.price(mkt, p - p / 1_000);
            if c.w.send(c.w.whole_portfolio_ix(vec![10], pfl), &[]).is_err() { break; }
            let lock = c.w.of_position(&c.small[0], mkt, "lockedMm");
            if c.w.of_portfolio(pfl, "capital") == 0 && lock < 4_000 {
                let (taker, money) = (c.w.owner(1_000 * U), c.w.money(&c.small[0]));
                let b = c.w.of_market(mkt, "bankruptcyBuffer");
                let sent = match end {
                    "Op 13" => c.w.send(c.w.clear_ix(mkt, pfl), &[]),
                    "takeover" => c.w.takeover(mkt, &c.small[0], &taker),
                    "Op 12" => c.w.send(c.w.whole_portfolio_ix(vec![12], pfl), &[]),
                    _ => { let ixs = [c.w.whole_portfolio_ix(vec![12], pfl), c.w.close_emptied_ix(pfl, taker.kp.pubkey())]; c.w.send_all(&ixs, &[]) }
                };
                let gone = c.w.svm.get_account(&pfl).map_or(true, |a| a.lamports == 0);
                println!("p05 {end}: worth {} contracts, lock {lock} of a dollar's 1000000, money {money}: {}; money after {}, buffer +{}; account gone {gone}",
                    worth(&c, &c.small[0]), short(sent.map(|x| x.0)), if gone { 0 } else { c.w.money(&c.small[0]) },
                    c.w.of_market(mkt, "bankruptcyBuffer") - b);
                closed = true; break;
            }
        }
        println!("p05 {end}: reached {closed}");
    }
}

/// One contract changes hands on a cut side: the positions of the others, each rounded for itself.
#[test]
fn p09_rounded_each() {
    let mut c = cut();
    let eve = c.w.owner(1_000 * U);
    c.w.refresh(c.dan.pfl); c.w.refresh(c.cat.pfl);
    let before: Vec<u64> = c.small.iter().map(|s| worth(&c, s)).collect();
    let (mkt, sent) = (c.mkt, c.w.trade(c.mkt, &eve, &c.dan, 1));
    let after: Vec<u64> = c.small.iter().map(|s| worth(&c, s)).collect();
    println!("p09 trade: {}; contracts {} units {}; each before {before:?} after {after:?}", short(sent.map(|x| x.0)),
        c.w.of_market(mkt, "oiLong"), c.w.of_market(mkt, "rawBasisLong"));
}

/// Places an order of any kind in place 0 of a book.
fn place(w: &mut World, b: &Amm, mkt: Address, kind: u8, flags: u8, limit: u64, trigger: u64, qty: u64, param: u64) -> Sent {
    let mut data = vec![1, 0, kind, 0, flags, 0xFF];
    for word in [w.of_market(mkt, "marketId"), limit, trigger, qty, 0, param] { data.extend(word.to_le_bytes()); }
    let owner = b.owner.kp.pubkey();
    w.send(Instruction { program_id: b.program, accounts: vec![AccountMeta::new(b.context, false), AccountMeta::new_readonly(owner, true)], data }, &[&b.owner.kp])
}

/// Slices with the two other marks. Kind 4 is a slice every `param` slots; mark 2 is all-or-nothing, 4 only-reduce.
#[test]
fn p06_slices() {
    for (name, kind, flags, holds) in [("limit, all-or-nothing", 0u8, 2u8, 100u64), ("slices", 4, 0, 100), ("slices, all-or-nothing", 4, 2, 100),
        ("slices, only-reduce", 4, 4, 1), ("slices, both", 4, 6, 1)] {
        let mut w = World::new();
        let btc = w.market();
        let program = Address::new_unique();
        w.svm.add_program(program, &elf("limit_book.so")).unwrap();
        let book = limit_book(&mut w, program, 100_000 * U);
        let (bob, dan) = (w.owner(100_000 * U), w.owner(100_000 * U));
        w.trade(btc, &book.owner, &dan, holds).unwrap();
        println!("p06 {name}: placed: {}", short(place(&mut w, &book, btc, kind, flags, PRICE, 10, 100, 1_000).map(|x| x.0)));
        for ask in [1u64, 9, 10, 100] {
            let sent = fill(&mut w, &book, &bob, &[buy(btc, ask)]);
            println!("p06 {name}: ask {ask}: {}; left {} last {}", short(sent.map(|x| x.0)), read_u64(&w.svm, &book.context, 256 + 32), read_u64(&w.svm, &book.context, 256 + 56));
        }
        if holds == 1 {
            w.trade(btc, &book.owner, &dan, 50).unwrap();
            println!("p06 {name}: holds 50 more, ask 10: {}", short(fill(&mut w, &book, &bob, &[buy(btc, 10)]).map(|x| x.0)));
            for _ in 0..30 { w.wait(38); w.prices(&[(btc, PRICE)]); }
            println!("p06 {name}: after the interval, ask 10: {}", short(fill(&mut w, &book, &bob, &[buy(btc, 10)]).map(|x| x.0)));
        }
    }
}

/// Points of the last epoch while the next one runs: when they can be collected.
#[test]
fn p08_first_half() {
    let mut g = G::new(&[4000, 3000, 3000], 100, 1_000, 2, 4);
    let (b, rc) = (g.base, base_receipt());
    assert!(g.earn(b, rc, 2, 0));
    let t = g.target(b); let chk = checkpoint_of(g.inc, g.cfg, rc); let k = g.men[2].kp.insecure_clone();
    let s = g.start(1); g.to(s);
    let ix = ix_open_pool(g.inc, g.cfg, t, g.payer.pubkey(), 1); g.go(ix, &[]).unwrap();
    for at in [400u64, 499, 500] {
        g.to(s + at);
        let got = g.claim(b, rc, 2, 0);
        let mut ix = ix_submit(g.inc, g.cfg, t, pool_of(g.inc, t, 1), chk, rc, k.pubkey(), true); ix.data[1] = 0;
        println!("p08 slot {at} of the next epoch: collected {}; points of this epoch without giving up the old ones: {}", got / C, short(g.go(ix, &[k.insecure_clone()])));
    }
}

/// The bankruptcy buffer of a market that asks for no share of it.
#[test]
fn p10_no_share() {
    for out in [false, true] {
        let mut w = World::new();
        let key = Keypair::new();
        let terms = Terms { bankruptcy_buffer_auth: key.pubkey(), ..w.terms() };
        let btc = w.market_with(&terms);
        let tok = create_tok_acc(&mut w.svm, &w.mint, &key.pubkey(), 0);
        let (ann, bob, dan) = (w.owner(100 * U), w.owner(2_000 * U), w.owner(10 * U));
        w.trade(btc, &ann, &bob, 10 * U).unwrap();
        w.trade(btc, &dan, &bob, 1).unwrap();
        w.donate(DEPOSIT_BANKRUPTCY_BUFFER, btc, 50 * U);
        if out {
            w.prices(&[(btc, 90_400_000)]);
            let ix = w.whole_portfolio_ix(vec![12], ann.pfl); w.send(ix, &[]).unwrap();
        }
        let all = w.of_market(btc, "bankruptcyBuffer");
        let pay = |w: &World, x: u64| w.pay_ix(WITHDRAW_BANKRUPTCY_BUFFER, btc, key.pubkey(), tok, x);
        println!("p10 put out {out}: contracts {} units {}", w.of_market(btc, "oiLong"), w.of_market(btc, "rawBasisLong"));
        for x in [1, all] { let ix = pay(&w, x); println!("p10 put out {out}: take {x} of {all}: {}", short(w.send(ix, &[&key]).map(|x| x.0))); }
        if out {
            for o in [&dan, &bob] { w.refresh(o.pfl); let ix = w.clear_ix(btc, o.pfl); w.send(ix, &[]).unwrap(); }
            let ix = pay(&w, all); println!("p10 put out {out}: after Op 13 for both, take {all}: {}", short(w.send(ix, &[&key]).map(|x| x.0)));
        }
    }
}
