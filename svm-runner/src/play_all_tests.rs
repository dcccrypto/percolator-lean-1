//! Random play with every part at once: Core with two dexes, matchers (Op 23), both kinds of buffer pool, Reward,
//! Governance and Incentives. Every step draws from its own seed, so a game can be played again with steps left out.
use super::*;
use crate::amm::*;
use crate::incentives_kit::*;
use crate::new_market::*;
use crate::world::*;
use std::collections::BTreeMap;
use std::hash::{DefaultHasher, Hash, Hasher};

const ZERO: i128 = 1 << 62; // the stored premium of 0
const PER_UNIT: i128 = 1_000_000_000_000 / 10_000 * 72_000;
const KS: i128 = 10_000;
const TOL: i128 = 60;

struct Rng(u64);
impl Rng {
    fn new(seed: u64, step: u64) -> Rng {
        let mut z = seed.wrapping_mul(0x9E3779B97F4A7C15) ^ step.wrapping_mul(0xD1B54A32D192ED03);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        Rng((z ^ (z >> 31)) | 1)
    }
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 7
    }
    fn below(&mut self, n: u64) -> u64 { self.next() % n.max(1) }
    fn one<T: Copy>(&mut self, of: &[T]) -> T { of[self.below(of.len() as u64) as usize] }
    fn size(&mut self) -> u64 {
        match self.below(8) {
            0 => 1 + self.below(3),
            1 => 1 + self.below(2_000),
            2 | 3 => 1 + self.below(U),
            _ => 1 + self.below(30 * U),
        }
    }
}

fn env(name: &str, or: u64) -> u64 { std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(or) }
fn rd(k: Address) -> AccountMeta { AccountMeta::new_readonly(k, false) }
fn wr(k: Address) -> AccountMeta { AccountMeta::new(k, false) }
fn sg(k: Address) -> AccountMeta { AccountMeta::new_readonly(k, true) }
fn sw(k: Address) -> AccountMeta { AccountMeta::new(k, true) }
fn mul(a: u64, b: u64, c: u64) -> u64 { if c == 0 { 0 } else { (a as u128 * b as u128 / c as u128) as u64 } }

#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind { Plain, Prop, Book, Bad }

struct Man { a: Amm, honest: bool, kind: Kind }

/// A pool for the cross-margin buffer or the bankruptcy buffer (`bk`) of market `m`.
struct Pl { bk: bool, m: Address, key: Address, wait: u64, own: bool, locked: Option<u64>, receipts: Vec<Keypair> }

struct Bid { epoch: usize, who: usize, key: Keypair, open: bool }
struct Rw { cfg: Keypair, auth: Address, m: Address, quote: Address, target: Address, escrow: Address,
    epochs: Vec<Keypair>, bids: Vec<Bid>, bidders: Vec<(Keypair, Address, Address)> }

struct Dx { dex: Address, vault: Address, markets: Vec<Address>, portfolios: Vec<Address>, men: Vec<Man>, pools: Vec<Pl>,
    rew: Rw, own: Option<Address>, worth: Vec<i128>, bad: Vec<bool>, hash: u64, orders: [Option<(Address, bool, u64)>; 8] }

/// Stakers of the pools, who are also voters. 0, 1, 3 are honest; 2 and 4 are the strangers.
struct Staker { kp: Keypair, tok: Address, coin: Address, escrow: Keypair, honest: bool }
struct Prop { key: Address, kind: u64, honest: bool, target: usize, val: u64, honest_yes: u64, about: usize }

struct Gov { gov: Address, inc: Address, realm: Address, coin: Address, vault: Address, auth: Address, cfg: Address,
    /// The pools that can be targets: dex and place of the pool.
    targets: Vec<(usize, usize)>, props: Vec<Prop>, epochs: Vec<(usize, u64)>, supply: u64, len: u64, genesis: u64 }

struct Game { w: World, ds: Vec<Dx>, cur: usize, bp: Address, rw: Address, men: Vec<Staker>, g: Gov, all: Vec<Address>,
    /// Shares times slots of each receipt in each epoch, counted from outside.
    held: BTreeMap<(Address, u64), u128>, keeper: bool, seed: u64, swapped: Option<String>, swaps: u64,
    tally: BTreeMap<String, (u64, u64)>, notes: Vec<(String, String)>, log: Vec<String>, earned: i128, quote: [i128; 2], buffers: BTreeMap<Address, u64>, other: Option<Address>, debts: [i128; 2] }

fn word(w: &World, k: Address, at: usize) -> u64 {
    w.svm.get_account(&k).filter(|a| a.data.len() >= at + 8).map_or(0, |a| u64::from_le_bytes(a.data[at..at + 8].try_into().unwrap()))
}
fn alive(w: &World, k: Address, tag: &[u8; 4]) -> bool {
    w.svm.get_account(&k).is_some_and(|a| a.lamports > 0 && a.data.len() > 4 && a.data[..4] == *tag)
}
fn blank(w: &mut World, prog: Address, size: usize) -> Keypair { create_prog_acc_kp(&mut w.svm, &prog, size) }
fn coins(w: &World, k: Address) -> u64 { word(w, k, 64) }

/// As `note_marks`, with every real price at this many ten-thousandths of the mark.
fn note_off(w: &mut World, amm: &Amm, part: u64) {
    let context = w.data(amm.context);
    let word = |at: usize| u64::from_le_bytes(context[at..at + 8].try_into().unwrap());
    let key = |at: usize| Address::new_from_array(context[at..at + 32].try_into().unwrap());
    for place in 0..context[201] as usize {
        let Some(market) = w.markets.iter().copied().find(|m| w.of_market(*m, "marketId") == word(208 + 8 * place)) else { continue };
        let adapter = key(328 + 32 * place);
        let record = adapter_record(word(208 + 8 * place), 0, w.of_market(market, "markPrice") * part / 10_000, get_slot(&w.svm));
        set_record(w, adapter, key(296), record);
        w.send(note_ix(amm, adapter, place as u8), &[]).unwrap();
    }
}

/// Contracts now, signed, in millionths.
fn contracts(w: &World, o: &Owner, m: Address) -> i128 {
    let units = w.of_position(o, m, "rawBasis") as i128;
    let (oi, all, sign) = match w.of_position(o, m, "side") {
        1 => ("oiLong", "rawBasisLong", 1),
        2 => ("oiShort", "rawBasisShort", -1),
        _ => return 0,
    };
    let (oi, all) = (w.of_market(m, oi) as i128, w.of_market(m, all) as i128);
    if all == 0 { 0 } else { sign * units * oi / all }
}

fn raw(w: &World, o: &Owner) -> i128 {
    token_amount(&w.svm, &o.tok) as i128 + w.money(o) as i128 + w.markets_of(o.pfl).iter().map(|m| {
        let gain = w.of_position(o, *m, "posPnl") as i128;
        let den = w.of_market(*m, "resolvedDen") as i128;
        if w.of_market(*m, "status") == RESOLVED && den > 0 { gain * w.of_market(*m, "resolvedNum") as i128 / den } else { gain }
    }).sum::<i128>()
}

/// The results that are not booked yet: of a portfolio that a refresh refuses. Negative if losses are missing.
fn unbooked(w: &World, o: &Owner) -> i128 {
    w.markets_of(o.pfl).iter().map(|m| {
        let k = match w.of_position(o, *m, "side") { 1 => "kLong", 2 => "kShort", _ => return 0 };
        w.of_position(o, *m, "rawBasis") as i128 * (w.of_market(*m, k) as i128 - w.of_position(o, *m, "entryK") as i128) / (U as i128 * KS)
    }).sum()
}

/// What a price update gives to a long contract, in ten-thousandths: the move, less the funding that is owed.
/// Written from the Funding page, slot by slot.
fn long_step(w: &World, m: Address, price: u64) -> i128 {
    let f = |n: &str| w.of_market(m, n) as i128;
    let (now, last, since, old) = (get_slot(&w.svm) as i128, f("lastOracleSlot"), f("premiumSlot"), f("markPrice"));
    let (cfg, step) = (w.of_market(m, "fundingCfg"), f("maxMoveBps"));
    let top = ((cfg >> 32 & 0xFFFF) as i128).min(step) * 100_000_000;
    let fade = (cfg >> 48) as i128;
    let speed = if fade == 0 { 0 } else { top / fade };
    let premium = f("premiumEwma") - ZERO;
    let mut owed = f("fundingOwed") - ZERO;
    for s in last.max(since)..now { owed += premium.signum() * (premium.abs() - speed * (s - since)).max(0); }
    let moved = (price as i128 - old) * KS;
    let empty = ["oiLong", "oiShort", "rawBasisLong", "rawBasisShort"].iter().all(|n| f(n) == 0);
    let step = if now == last + 1 && step > 1 { step / 2 } else { step };
    let room = old * step / 10_000 * KS - moved.abs();
    let funding = if empty { 0 } else { (owed.abs() * old / PER_UNIT).min(room) };
    moved - owed.signum() * funding
}

impl Game {
    fn new(seed: u64) -> Game {
        let mut r = Rng::new(seed, u64::MAX);
        let mut w = World::new();
        w.svm.airdrop(&w.payer.pubkey(), 1_000_000_000_000).unwrap();
        let [bp, rw, gov, inc] = [(); 4].map(|_| Address::new_unique());
        for (p, f) in [(bp, "buffer_pools.so"), (rw, "reward_module.so"), (gov, "governance_module.so"), (inc, "incentives_module.so")] {
            w.svm.add_program(p, &elf(f)).unwrap();
        }
        let book = Address::new_unique();
        w.svm.add_program(book, &elf("limit_book.so")).unwrap();
        let bad = Address::new_unique();
        w.svm.add_program(bad, &elf("test_matcher.so")).unwrap();
        let mut ds = vec![];
        for d in 0..2 {
            if d == 1 { w.new_dex(); }
            ds.push(Game::dex(&mut w, &mut r, d, bp, rw, book, bad));
        }
        // the coin of the votes
        let cfg = blank(&mut w, inc, CFG_SIZE);
        let coin = Address::new_unique();
        let parts = [22u64, 22, 20, 17, 19];
        let supply: u64 = parts.iter().map(|p| p * 10_000 * U).sum();
        let mint = Account { lamports: 10_000_000, data: make_spl_mint(6, supply, &mint_auth(inc, cfg.pubkey())),
            owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 };
        w.svm.set_account(coin, mint).unwrap();
        let realm = blank(&mut w, gov, 88);
        let auth = Address::find_program_address(&[b"govv", realm.pubkey().as_ref()], &gov).0;
        let vault = create_tok_acc(&mut w.svm, &coin, &auth, 0);
        let period = r.one(&[60u64, 120]);
        let ix = Instruction { program_id: gov, accounts: vec![sw(realm.pubkey()), rd(coin), rd(vault), rd(auth)],
            data: [&[0u8][..], &period.to_le_bytes()].concat() };
        w.send(ix, &[&realm]).unwrap();
        let mint_of = w.mint;
        let men: Vec<Staker> = parts.iter().enumerate().map(|(i, p)| {
            let kp = Keypair::new();
            w.svm.airdrop(&kp.pubkey(), 100_000_000_000).unwrap();
            let tok = create_tok_acc(&mut w.svm, &mint_of, &kp.pubkey(), 5_000 * U);
            let coin = create_tok_acc(&mut w.svm, &coin, &kp.pubkey(), p * 10_000 * U);
            Staker { kp, tok, coin, escrow: blank(&mut w, gov, 88), honest: i != 2 && i != 4 }
        }).collect();
        // the pools of both dexes can be targets; the first two are from the start
        let targets: Vec<(usize, usize)> = (0..2).flat_map(|d| (0..ds[d].pools.len()).map(move |p| (d, p))).collect();
        let len = r.one(&[40u64, 60]);
        let s = Schedule { init_mint: 1_000 * U, ramp: r.one(&[0, 10 * U]), terminal: 2_000 * U, epoch_len: len,
            delay: 1 + r.below(2), max_targets: 4 };
        let first: Vec<First> = targets[..2].iter().zip([r.one(&[5_000u64, 3_333]), 3_000]).map(|((d, p), weight)|
            First { key: ds[*d].pools[*p].key, kind: 1, program: bp, weight }).collect();
        let payer = w.payer.insecure_clone();
        init_with_targets(&mut w.svm, inc, &payer, &cfg, coin, &s, gov, realm.pubkey(), &first);
        let genesis = get_slot(&w.svm);
        let g = Gov { gov, inc, realm: realm.pubkey(), coin, vault, auth, cfg: cfg.pubkey(), targets, props: vec![], epochs: vec![],
            supply, len, genesis };
        let mut game = Game { w, ds, cur: 1, bp, rw, men, g, all: vec![], held: BTreeMap::new(), keeper: r.below(2) == 0, seed,
            swapped: None, swaps: 0, tally: BTreeMap::new(), notes: vec![], log: vec![], earned: 0, quote: [0; 2], buffers: BTreeMap::new(), other: None, debts: [0; 2] };
        if let Ok(k) = std::env::var("KEEPER") { game.keeper = k == "1"; }
        for i in 0..5 { let x = coins(&game.w, game.men[i].coin); let ix = game.lock_ix(i, x - x / 50); let s = [game.men[i].kp.insecure_clone(), game.men[i].escrow.insecure_clone()]; game.send(vec![ix], &s).unwrap(); }
        game.known();
        for d in 0..2 { game.enter(d); let (v, b, _) = game.measure(); game.ds[d].worth = v; game.ds[d].bad = b; game.ds[d].hash = game.hash(d); }
        game
    }

    fn dex(w: &mut World, r: &mut Rng, d: usize, bp: Address, rw: Address, book: Address, bad: Address) -> Dx {
        let cfg = blank(w, rw, REW_SIZE);
        let auth = Address::find_program_address(&[b"rewm", cfg.pubkey().as_ref()], &rw).0;
        let n = if d == 0 { 1 + r.below(3) } else { 1 } as usize;
        let own = n > 1 && r.below(2) == 0;
        let mut pools = vec![];
        for j in 0..n {
            let key = create_prog_acc_kp(&mut w.svm, &w.core, size("Market"));
            let m = key.pubkey();
            let mut t = Terms { max_front_bps: r.one(&[0, 5_000, 10_000]), reward_recipient: if j == 0 { auth } else { w.admin.pubkey() }, ..w.terms() };
            t.trade_fee_bps = r.one(&[0, 1, 10, 50]);
            if env("FUNDING", 1) == 1 { t.funding_cfg = pack_funding_cfg(r.one(&[0, 100]), r.one(&[0, 50]), r.one(&[5, 80, 100]), r.one(&[0, 10, 1_000])); }
            t.min_mm = r.one(&[1, 10_000, U]);
            t.liq_fee_bps = r.one(&[0, 50, 100]);
            if r.below(4) == 0 { t.im_bps = 2_000; }
            for bk in [false, true] {
                if j > 0 && r.below(3) == 0 { continue; }
                let (cool, wait) = (r.one(&[0u64, 0, 8]), r.one(&[0u64, 6, 25]));
                let tag = if bk { b"bufp" } else { b"insp" };
                let pool = Address::find_program_address(&[tag, m.as_ref(), &cool.to_le_bytes(), &wait.to_le_bytes()], &bp).0;
                if bk { t.bankruptcy_buffer_auth = pool; t.min_bankruptcy_buffer_bps = r.one(&[0, 100, 1_000]); } else { t.cross_margin_buffer_auth = pool; }
                let receipts = (0..3).map(|_| blank(w, bp, 128)).collect();
                pools.push((Pl { bk, m, key: pool, wait, own: own && j + 1 == n, locked: None, receipts }, cool));
            }
            w.send(ix_new_market(w.core, w.dex, m, w.mint, w.admin.pubkey(), &t), &[&key]).unwrap();
            w.markets.push(m);
            w.wait(1);
            w.price(m, PRICE);
            for (p, cool) in pools.iter().filter(|(p, _)| p.m == m) {
                let data = [&[if p.bk { 7u8 } else { 0 }][..], &cool.to_le_bytes(), &p.wait.to_le_bytes()].concat();
                let accounts = vec![wr(p.key), sw(w.payer.pubkey()), rd(m), rd(w.dex), rd(w.mint), rd(w.core), rd(SYSTEM_PROGRAM_ID)];
                w.send(Instruction { program_id: bp, accounts, data }, &[]).unwrap();
            }
        }
        let markets = w.markets.clone();
        let m = markets[0];
        // the reward of the first market
        let target = Address::new_unique();
        let someone = Address::new_unique();
        w.svm.set_account(target, Account { lamports: 10_000_000, data: make_spl_mint(6, 3_000_000 * U, &someone), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
        let mint = w.mint;
        let quote = create_tok_acc(&mut w.svm, &mint, &auth, 0);
        let escrow = create_tok_acc(&mut w.svm, &target, &auth, 0);
        let bidders = (0..3).map(|_| { let kp = Keypair::new(); w.svm.airdrop(&kp.pubkey(), 10_000_000_000).unwrap();
            let (a, b) = (create_tok_acc(&mut w.svm, &target, &kp.pubkey(), 1_000_000 * U), create_tok_acc(&mut w.svm, &mint, &kp.pubkey(), 0)); (kp, a, b) }).collect();
        let numbers = [32, r.one(&[1u64, 1_000, 100_000]), U, r.one(&[1u64, 300_000])];
        let ix = Instruction { program_id: rw, data: [vec![0u8], numbers.iter().flat_map(|n| n.to_le_bytes()).collect()].concat(),
            accounts: vec![sw(cfg.pubkey()), rd(w.core), rd(w.dex), rd(m), rd(auth), rd(mint), rd(quote), rd(target), rd(escrow), rd(TOKEN_PROGRAM_ID)] };
        w.send(ix, &[&cfg]).unwrap();
        let rew = Rw { cfg, auth, m, quote, target, escrow, epochs: vec![], bids: vec![], bidders };
        // honest: two traders and the matchers PropAMM and limit book. Strangers: two or three traders and a false matcher.
        let mut men: Vec<Man> = vec![];
        for honest in if d == 0 { vec![true, true, false, false] } else { vec![true, false] } {
            let owner = w.owner(20 * U + r.below(1_500 * U));
            men.push(Man { a: Amm { program: Address::default(), context: Address::default(), owner }, honest, kind: Kind::Plain });
        }
        men.push(Man { a: prop_amm(w, 200 * U + r.below(1_500 * U), &markets), honest: true, kind: Kind::Prop });
        if d == 0 { men.push(Man { a: limit_book(w, book, 200 * U + r.below(1_500 * U)), honest: true, kind: Kind::Book }); }
        let owner = w.owner(20 * U + r.below(1_500 * U));
        let context = create_prog_acc(&mut w.svm, &bad, PROP_AMM_SIZE);
        w.send(ix_set_portfolio_matcher(w.core, owner.pfl, owner.kp.pubkey(), Some(context)), &[&owner.kp]).unwrap();
        men.push(Man { a: Amm { program: bad, context, owner }, honest: false, kind: Kind::Bad });
        for m in &men { let x = r.below(500 * U); poke(w, m.a.owner.tok, 64, x as i64); }
        Dx { dex: w.dex, vault: w.vault, own: own.then(|| *markets.last().unwrap()), markets, portfolios: w.portfolios.clone(), men,
            pools: pools.into_iter().map(|p| p.0).collect(), rew, worth: vec![], bad: vec![], hash: 0, orders: [None; 8] }
    }

    fn enter(&mut self, d: usize) {
        self.cur = d;
        let x = &self.ds[d];
        (self.w.dex, self.w.vault) = (x.dex, x.vault);
        self.w.markets = x.markets.clone();
        self.w.portfolios = x.portfolios.clone();
    }

    /// Every account that somebody could pass in the place of another.
    fn known(&mut self) {
        let mut v = vec![self.g.realm, self.g.coin, self.g.vault, self.g.auth, self.g.cfg, self.w.mint, self.w.core, self.bp, self.rw, self.g.gov, self.g.inc];
        for m in &self.men { v.extend([m.tok, m.coin, m.escrow.pubkey(), m.kp.pubkey()]); }
        for x in &self.ds {
            v.extend([x.dex, x.vault, x.rew.cfg.pubkey(), x.rew.auth, x.rew.quote, x.rew.target, x.rew.escrow]);
            v.extend(x.markets.iter().chain(&x.portfolios));
            for m in &x.men { v.extend([m.a.owner.tok, m.a.context]); }
            for p in &x.pools { v.push(p.key); v.extend(p.receipts.iter().map(|k| k.pubkey())); v.push(target_of(self.g.inc, self.g.cfg, p.key)); }
            v.extend(x.rew.epochs.iter().map(|k| k.pubkey()));
            v.extend(x.rew.bids.iter().map(|k| k.key.pubkey()));
            for b in &x.rew.bidders { v.extend([b.1, b.2]); }
        }
        v.extend(self.g.props.iter().map(|p| p.key));
        for (t, e) in &self.g.epochs { let (d, p) = self.g.targets[*t]; v.push(pool_of(self.g.inc, target_of(self.g.inc, self.g.cfg, self.ds[d].pools[p].key), *e)); }
        for (d, p) in &self.g.targets { for k in &self.ds[*d].pools[*p].receipts { v.push(checkpoint_of(self.g.inc, self.g.cfg, k.pubkey())); } }
        v.retain(|k| *k != Address::default() && self.w.svm.get_account(k).is_some());
        self.all = v;
    }

    fn hash(&self, d: usize) -> u64 {
        let x = &self.ds[d];
        let mut h = DefaultHasher::new();
        let toks: Vec<Address> = x.men.iter().map(|m| m.a.owner.tok).collect();
        for k in [x.dex, x.vault].iter().chain(&x.markets).chain(&x.portfolios).chain(&toks) {
            if let Some(a) = self.w.svm.get_account(k) { a.data.hash(&mut h); }
        }
        h.finish()
    }

    /// Worth of everybody in the current dex on a copy, who is broke, and for each market what it owes beyond what it has.
    fn measure(&mut self) -> (Vec<i128>, Vec<bool>, Vec<i128>) {
        let w = &mut self.w;
        let men = &self.ds[self.cur].men;
        let saved: Vec<_> = w.markets.iter().chain(w.portfolios.iter()).map(|k| (*k, w.svm.get_account(k))).collect();
        let mut bad = vec![false; men.len()];
        for round in 0..2 {
            for (i, m) in men.iter().enumerate() {
                if w.svm.get_account(&m.a.owner.pfl).is_none_or(|a| a.data.is_empty()) { continue; }
                let ix = w.whole_portfolio_ix(vec![10], m.a.owner.pfl);
                if w.send(ix, &[]).is_err() && round == 1 { bad[i] = true; }
            }
        }
        let v = men.iter().zip(&bad).map(|(m, b)| raw(w, &m.a.owner) + if *b { unbooked(w, &m.a.owner) } else { 0 }).collect();
        let over = w.markets.iter().map(|m| if w.of_market(*m, "status") != ACTIVE { 0 } else {
            w.of_market(*m, "totalPosPnl") as i128 + w.of_market(*m, "crossMarginLent") as i128 - w.of_market(*m, "realizedPool") as i128 }).collect();
        for (k, a) in saved { if let Some(a) = a { w.svm.set_account(k, a).unwrap(); } }
        (v, bad, over)
    }

    fn send(&mut self, ixs: Vec<Instruction>, who: &[Keypair]) -> Sent {
        let refs: Vec<&Keypair> = who.iter().collect();
        self.w.send_all(&ixs, &refs)
    }

    /// Strangers send this. Sometimes one account of the last instruction is another one of the same shape.
    fn sly(&mut self, r: &mut Rng, mut ixs: Vec<Instruction>, who: &[Keypair]) -> Sent {
        if env("SWAP", 1) == 1 && r.below(8) == 0 {
            let ix = ixs.last_mut().unwrap();
            let at = r.below(ix.accounts.len() as u64) as usize;
            let old = ix.accounts[at].pubkey;
            let shape = |w: &World, k: Address| w.svm.get_account(&k).map(|a| (a.owner, a.data.len()));
            let like: Vec<Address> = self.all.iter().copied().filter(|k| *k != old && (shape(&self.w, *k) == shape(&self.w, old))).collect();
            if !ix.accounts[at].is_signer {
                let new = if !like.is_empty() && r.below(8) != 0 { r.one(&like) } else { r.one(&self.all) };
                ix.accounts[at].pubkey = new;
                let what = format!("[account {at} of op {} is another one]", ix.data[0]);
                let done = self.send(ixs, who);
                let t = self.tally.entry("swapped account".into()).or_default();
                if done.is_ok() { t.0 += 1; self.swaps += 1; self.swapped = Some(what); self.other = Some(new); } else { t.1 += 1; }
                return done;
            }
        }
        if env("SWAP", 1) == 1 && r.below(16) == 0 && ixs.last().unwrap().data.len() >= 9 {
            // or a number in the data is another one
            let ix = ixs.last_mut().unwrap();
            let at = if ix.program_id == self.w.core && [11, 23].contains(&ix.data[0]) { 3 + 18 * r.below((ix.data.len() as u64 - 1) / 18) as usize + 8 * r.below(2) as usize }
                else { 1 + 8 * r.below((ix.data.len() as u64 - 1) / 8) as usize };
            if ix.data[0] != 3 || ix.program_id != self.g.gov {
                let old = u64::from_le_bytes(ix.data[at..at + 8].try_into().unwrap());
                let new = match r.below(7) { 0 => 0, 1 => 1, 2 => u64::MAX, 3 => 1 << 63, 4 => old.wrapping_add(1), 5 => old.wrapping_sub(1), _ => old.saturating_mul(1 + r.below(1_000)) };
                ix.data[at..at + 8].copy_from_slice(&new.to_le_bytes());
                let what = format!("[number at {at} of op {} is {new}]", ix.data[0]);
                let done = self.send(ixs, who);
                let t = self.tally.entry("changed number".into()).or_default();
                if done.is_ok() { t.0 += 1; self.swapped = Some(what); } else { t.1 += 1; }
                return done;
            }
        }
        self.send(ixs, who)
    }

    fn act(&mut self, r: &mut Rng, honest: bool, ixs: Vec<Instruction>, who: &[Keypair]) -> Sent {
        if honest { self.send(ixs, who) } else { self.sly(r, ixs, who) }
    }

    /// Time passes, and the shares of every receipt are counted for it.
    fn wait(&mut self, n: u64) {
        let from = get_slot(&self.w.svm);
        for x in &self.ds { for p in &x.pools { for k in &p.receipts {
            if !alive(&self.w, k.pubkey(), b"INSR") { continue; }
            let q = word(&self.w, k.pubkey(), 8).saturating_sub(word(&self.w, k.pubkey(), 88)) as u128;
            for s in from..from + n { *self.held.entry((k.pubkey(), (s - self.g.genesis) / self.g.len)).or_default() += q; }
        } } }
        self.w.wait(n);
    }

    fn money_of(&self, p: &Pl) -> (u64, u64) {
        if p.bk { (self.w.of_market(p.m, "bankruptcyBuffer"), 0) } else { (self.w.of_market(p.m, "crossMarginBuffer"), self.w.of_market(p.m, "crossMarginLent")) }
    }

    fn note(&mut self, kind: &str, text: String) {
        let tail = self.log[self.log.len().saturating_sub(5)..].join(" | ");
        let swap = self.swapped.clone().unwrap_or_default();
        self.notes.push((kind.to_string(), format!("seed {} keeper {} {kind}: {text} {swap} :: {tail}", self.seed, self.keeper as u8)));
    }

    fn lock_ix(&self, i: usize, x: u64) -> Instruction {
        let (g, m) = (&self.g, &self.men[i]);
        let first = !alive(&self.w, m.escrow.pubkey(), b"GVES");
        Instruction { program_id: g.gov, data: [&[1u8][..], &x.to_le_bytes()].concat(), accounts: vec![rd(g.realm), AccountMeta::new(m.escrow.pubkey(), first),
            sg(m.kp.pubkey()), wr(m.coin), rd(g.coin), wr(g.vault), rd(TOKEN_PROGRAM_ID)] }
    }
    fn unlock_ix(&self, i: usize, x: u64) -> Instruction {
        let (g, m) = (&self.g, &self.men[i]);
        Instruction { program_id: g.gov, data: [&[2u8][..], &x.to_le_bytes()].concat(), accounts: vec![rd(g.realm), wr(m.escrow.pubkey()),
            sg(m.kp.pubkey()), wr(m.coin), rd(g.coin), wr(g.vault), rd(g.auth), rd(TOKEN_PROGRAM_ID)] }
    }

    // ---- pools ----

    /// The pool that this receipt names; for an unused one the pool where it is kept here.
    fn real(&self, d: usize, p: usize, i: usize) -> usize {
        let k = self.ds[d].pools[p].receipts[i].pubkey();
        if !alive(&self.w, k, b"INSR") { return p; }
        let named = self.w.data(k)[16..48].to_vec();
        self.ds[d].pools.iter().position(|l| l.key.as_ref() == &named[..]).unwrap_or(p)
    }

    fn pool_ix(&self, d: usize, p: usize, i: usize, op: u8, numbers: &[u64]) -> Instruction {
        let (x, l, m) = (&self.ds[d], &self.ds[d].pools[self.real(d, p, i)], &self.men[i]);
        let receipt = self.ds[d].pools[p].receipts[i].pubkey();
        let first = !alive(&self.w, receipt, b"INSR");
        let me = m.kp.pubkey();
        let accounts = match op {
            1 => vec![wr(l.key), AccountMeta::new(receipt, first), sg(me), wr(x.dex), wr(l.m), wr(m.tok), rd(self.w.mint), wr(x.vault), rd(TOKEN_PROGRAM_ID), rd(self.w.core)],
            2 | 8 => vec![wr(l.key), wr(receipt), sg(me), rd(x.dex), wr(l.m), wr(m.tok), rd(self.w.mint), wr(x.vault), rd(TOKEN_PROGRAM_ID), rd(self.w.core)],
            3 => vec![wr(receipt), sw(me)],
            4 => vec![rd(l.key), wr(receipt), sg(me), rd(l.m)],
            5 => vec![wr(receipt), sg(me)],
            _ => vec![wr(l.key), wr(receipt), sg(me), rd(l.m)],
        };
        Instruction { program_id: self.bp, accounts, data: [vec![op], numbers.iter().flat_map(|n| n.to_le_bytes()).collect()].concat() }
    }

    fn pool_step(&mut self, r: &mut Rng, d: usize) -> Option<(String, Sent)> {
        let p = r.below(self.ds[d].pools.len() as u64) as usize;
        let i = if self.ds[d].pools[p].own { 2 } else { r.below(3) as usize };
        let q = self.real(d, p, i);
        let (bk, wait, key, m) = { let l = &self.ds[d].pools[q]; (l.bk, l.wait, l.key, l.m) };
        let (me, honest) = (self.men[i].kp.insecure_clone(), self.men[i].honest);
        let receipt = self.ds[d].pools[p].receipts[i].insecure_clone();
        let open = alive(&self.w, receipt.pubkey(), b"INSR");
        let get = |at| word(&self.w, receipt.pubkey(), at);
        let (held, asked, cap) = if open { (get(8), get(88), get(112)) } else { (0, 0, 0) };
        let total = word(&self.w, key, 16);
        let (cash, _) = self.money_of(&self.ds[d].pools[q]);
        let name = format!("pool{d}.{p}{}", if bk { "B" } else { "X" });
        let k = r.below(100);
        let tok = self.men[i].tok;
        let had = coins(&self.w, tok);
        if !open || held == 0 || k < 35 {
            let x = (r.size() * r.one(&[1, 1, 10])).min(had).max(1);
            let mut signers = vec![me];
            if !open { signers.push(receipt.insecure_clone()); }
            let done = { let ix = self.pool_ix(d, p, i, 1, &[x, 0]); self.act(r, honest, vec![ix], &signers) };
            if done.is_ok() && self.swapped.is_none() {
                let minted = word(&self.w, receipt.pubkey(), 8) - held;
                let should = if total == 0 { x - 1_000 } else { mul(x, total, cash) };
                if minted != should { self.note("SHARES", format!("{minted} shares for {x}, not {should}")); }
                if total == 0 { self.ds[d].pools[q].locked = Some(word(&self.w, key, 16) - minted); }
            }
            return Some((format!("{name} deposit {i} {x}"), done));
        }
        if wait > 0 && asked == 0 {
            let s = if r.below(2) == 0 { held } else { 1 + r.below(held) };
            let ix = self.pool_ix(d, p, i, 4, &[s]);
            return Some((format!("{name} request {i} {s} of {held}"), self.act(r, honest, vec![ix], &[me])));
        }
        if wait > 0 && k < 42 {
            let ix = self.pool_ix(d, p, i, 5, &[]);
            return Some((format!("{name} cancel {i}"), self.act(r, honest, vec![ix], &[me])));
        }
        if k < 45 {
            let ix = self.pool_ix(d, p, i, 6, &[]);
            return Some((format!("{name} forfeit {i}"), self.act(r, honest, vec![ix], &[me])));
        }
        let most = if wait > 0 { asked } else { held };
        let s = if r.below(2) == 0 { most } else { 1 + r.below(most) };
        let part = mul(s, cash, total);
        let should = if wait > 0 { part.min(mul(s, cap, asked)) } else { part };
        // somebody honest names what they expect; nobody honest leaves while the money is lent, unless little is
        let lent = if bk { 0 } else { self.w.of_market(m, "crossMarginLent") };
        if honest && lent > cash / 50 { return None; }
        let mut ix = self.pool_ix(d, p, i, if bk { 8 } else { 2 }, &[s, if honest { should.max(1) } else { 1 }]);
        if r.below(12) == 0 { ix.data[0] = if bk { 2 } else { 8 }; }
        let done = self.act(r, honest, vec![ix], &[me]);
        if done.is_ok() && self.swapped.is_none() {
            let got = coins(&self.w, tok) - had;
            if got != should { self.note("PAYOUT", format!("{got} for {s} shares, not {should}")); }
        }
        Some((format!("{name} withdraw {i} {s} of {held}"), done))
    }

    // ---- reward ----

    fn rew_ix(&self, d: usize, op: u8, epoch: usize, bid: usize, x: u64) -> Instruction {
        let (w, dx) = (&self.w, &self.ds[d]);
        let q = &dx.rew;
        let c = q.cfg.pubkey();
        let e = q.epochs.get(epoch).map_or(c, |k| k.pubkey());
        let accounts = match op {
            1 => vec![wr(c), sw(e), wr(dx.dex), wr(q.m), rd(q.auth), rd(w.mint), wr(dx.vault), wr(q.quote), rd(TOKEN_PROGRAM_ID), rd(w.core)],
            3 => vec![wr(c), wr(e), rd(q.auth), wr(q.escrow), wr(q.target), rd(TOKEN_PROGRAM_ID)],
            _ => {
                let b = &q.bids[bid];
                let (kp, from, to) = &q.bidders[b.who];
                if op == 2 { vec![rd(c), wr(e), AccountMeta::new(b.key.pubkey(), !b.open), sg(kp.pubkey()), wr(*from), wr(q.escrow), rd(TOKEN_PROGRAM_ID)] }
                else { vec![wr(c), rd(e), wr(b.key.pubkey()), sw(kp.pubkey()), rd(q.auth), wr(q.quote), wr(*to), rd(w.mint), rd(TOKEN_PROGRAM_ID)] }
            }
        };
        let data = if op == 2 { [&[2u8][..], &x.to_le_bytes()].concat() } else { vec![op] };
        Instruction { program_id: self.rw, accounts, data }
    }

    fn reward_step(&mut self, r: &mut Rng, d: usize, honest_only: bool) -> Option<(String, Sent)> {
        let active = word(&self.w, self.ds[d].rew.cfg.pubkey(), 296) > 0;
        let n = self.ds[d].rew.epochs.len();
        let k = r.below(10);
        if !active && (k < 5 || n == 0) {
            let key = blank(&mut self.w, self.rw, EPOCH_SIZE);
            self.ds[d].rew.epochs.push(key.insecure_clone());
            let ix = self.rew_ix(d, 1, n, 0, 0);
            let done = self.act(r, honest_only, vec![ix], &[key]);
            // the table follows the record of the program: which epoch is the active one
            let active = self.w.data(self.ds[d].rew.cfg.pubkey())[232..264].to_vec();
            if done.is_err() || self.ds[d].rew.epochs[n].pubkey().as_ref() != &active[..] { self.ds[d].rew.epochs.pop(); }
            return Some((format!("reward{d} start"), done));
        }
        if active && k < 6 {
            let who = r.below(3) as usize;
            let e = n - 1;
            let old = self.ds[d].rew.bids.iter().position(|b| b.epoch == e && b.who == who && b.open);
            let at = old.unwrap_or_else(|| { let key = blank(&mut self.w, self.rw, BID_SIZE); self.ds[d].rew.bids.push(Bid { epoch: e, who, key, open: false }); self.ds[d].rew.bids.len() - 1 });
            let pot = word(&self.w, self.ds[d].rew.cfg.pubkey(), 296);
            let x = match r.below(4) { 0 => 1 + r.below(100), 1 => r.size(), _ => 1 + r.below(2 * pot + 1) };
            let (kp, key) = (self.ds[d].rew.bidders[who].0.insecure_clone(), self.ds[d].rew.bids[at].key.insecure_clone());
            let ix = self.rew_ix(d, 2, e, at, x);
            let signers = if self.ds[d].rew.bids[at].open { vec![kp] } else { vec![kp, key] };
            let done = self.act(r, who != 2, vec![ix], &signers);
            if done.is_ok() && alive(&self.w, self.ds[d].rew.bids[at].key.pubkey(), b"BIDR") { self.ds[d].rew.bids[at].open = true; }
            return Some((format!("reward{d} bid {who} {x}"), done));
        }
        if active && k < 8 {
            let ix = self.rew_ix(d, 3, n - 1, 0, 0);
            return Some((format!("reward{d} settle"), self.act(r, honest_only, vec![ix], &[])));
        }
        let open: Vec<usize> = (0..self.ds[d].rew.bids.len()).filter(|i| self.ds[d].rew.bids[*i].open).collect();
        if open.is_empty() { return None; }
        let at = r.one(&open);
        let (e, who, key) = { let b = &self.ds[d].rew.bids[at]; (b.epoch, b.who, b.key.pubkey()) };
        // a stranger also asks with another epoch
        let e2 = if who == 2 && r.below(4) == 0 { r.below(n as u64) as usize } else { e };
        let (pot, bids, amount) = { let k = self.ds[d].rew.epochs[e].pubkey(); (word(&self.w, k, 48), word(&self.w, k, 56) + word(&self.w, k, 64), word(&self.w, key, 112)) };
        let (kp, _, to) = { let b = &self.ds[d].rew.bidders[who]; (b.0.insecure_clone(), b.1, b.2) };
        let had = coins(&self.w, to);
        let ix = self.rew_ix(d, 4, e2, at, 0);
        let done = self.act(r, who != 2, vec![ix], &[kp]);
        if done.is_ok() {
            if self.swapped.is_none() || !alive(&self.w, key, b"BIDR") { self.ds[d].rew.bids[at].open = false; }
            let (got, should) = (coins(&self.w, to) - had, mul(pot, amount, bids));
            if self.swapped.is_none() && got != should { self.note("QUOTE", format!("{got} for a bid of {amount}, not {should}")); }
        }
        Some((format!("reward{d} claim {who} epoch {e2}"), done))
    }

    // ---- votes and incentives ----

    fn target_key(&self, t: usize) -> Address { let (d, p) = self.g.targets[t]; target_of(self.g.inc, self.g.cfg, self.ds[d].pools[p].key) }

    fn vote_ix(&self, p: usize, i: usize) -> Instruction {
        let (g, m) = (&self.g, &self.men[i]);
        let prop = g.props[p].key;
        let record = Address::find_program_address(&[b"govr", prop.as_ref(), m.kp.pubkey().as_ref()], &g.gov).0;
        Instruction { program_id: g.gov, data: vec![4], accounts: vec![wr(prop), wr(m.escrow.pubkey()), wr(record), sw(m.kp.pubkey()), rd(SYSTEM_PROGRAM_ID)] }
    }

    fn vote_step(&mut self, r: &mut Rng) -> Option<(String, Sent)> {
        let (gov, inc, cfg, payer) = (self.g.gov, self.g.inc, self.g.cfg, self.w.payer.pubkey());
        let n = self.g.props.len() as u64;
        let mut last = n.saturating_sub(1 + r.below(4)) as usize;
        let k = r.below(100);
        let now = get_slot(&self.w.svm);
        let state = |g: &Game, i: usize| { let a = g.w.data(g.g.props[i].key); if a.len() == 144 { (a[4], word(&g.w, g.g.props[i].key, 120), word(&g.w, g.g.props[i].key, 136)) } else { (9, 0, 0) } };
        if k < 8 || n == 0 {
            let i = r.below(5) as usize;
            let honest = self.men[i].honest;
            let t = r.below(self.g.targets.len() as u64) as usize;
            let (d, p) = self.g.targets[t];
            let kind = if n > 0 && r.below(5) == 0 { 3 } else { r.below(3) };
            let passed: Vec<usize> = (0..n as usize).filter(|i| self.g.props[*i].kind < 3 && self.w.data(self.g.props[*i].key)[4] == 1).collect();
            let kind = if !passed.is_empty() && r.below(3) == 0 { 3 } else { kind };
            let about = if passed.is_empty() { last } else { *passed.last().unwrap() };
            let val = match kind { 0 => r.one(&[1u64, 500, 2_000, 10_000]), 1 => r.one(&[0u64, 1_000, 5_000, 10_000]), 2 => r.one(&[0u64, 5_000, 10_000, 10_001]), _ => word(&self.w, self.g.props[about].key, 40) };
            let key = match kind { 0 => self.ds[d].pools[p].key, 1 => self.target_key(t), 2 => cfg, _ => self.g.props[about].key };
            let prop = blank(&mut self.w, gov, 144);
            let data = [&[3u8, kind as u8, 1][..], &val.to_le_bytes(), key.as_ref(), self.bp.as_ref()].concat();
            let ix = Instruction { program_id: gov, data, accounts: vec![wr(self.g.realm), sw(prop.pubkey()), rd(self.g.coin)] };
            let done = self.act(r, honest, vec![ix], &[prop.insecure_clone()]);
            if done.is_ok() { self.g.props.push(Prop { key: prop.pubkey(), kind, honest, target: t, val, honest_yes: 0, about }); }
            return Some((format!("propose#{n} {i} kind {kind} pool {t} value {val}"), done));
        }
        if k < 52 {
            let i = r.below(5) as usize;
            let honest = self.men[i].honest;
            let can: Vec<usize> = (0..n as usize).filter(|p| { let x = state(self, *p); x.0 == 0 && x.1 > now && (!honest || self.g.props[*p].honest)
                && !alive(&self.w, self.vote_ix(*p, i).accounts[2].pubkey, b"GVVT") }).collect();
            if can.is_empty() { return None; }
            last = r.one(&can);
            let ix = self.vote_ix(last, i);
            let kp = self.men[i].kp.insecure_clone();
            let done = self.act(r, honest, vec![ix], &[kp]);
            if done.is_ok() && honest { self.g.props[last].honest_yes += 1; }
            return Some((format!("vote#{last} {i}"), done));
        }
        if k < 60 {
            let i = r.below(5) as usize;
            let (free, held) = (coins(&self.w, self.men[i].coin), word(&self.w, self.men[i].escrow.pubkey(), 72));
            let (kp, honest) = (self.men[i].kp.insecure_clone(), self.men[i].honest);
            let lock = r.below(3) != 0;
            let x = if lock { 1 + r.below(free) } else { 1 + r.below(held) };
            let ix = if lock { self.lock_ix(i, x) } else { self.unlock_ix(i, x) };
            return Some((format!("{} {i} {x}", if lock { "lock" } else { "unlock" }), self.act(r, honest, vec![ix], &[kp])));
        }
        {
            let half = word(&self.w, self.g.coin, 36) / 2;
            let ready: Vec<usize> = (0..n as usize).filter(|p| { let x = state(self, *p); let q = &self.g.props[*p];
                (x.0 == 0 && x.2 > half && (q.kind != 3 || x.2 > state(self, q.about).2)) || (q.kind != 3 && (x.0 == 2 || (x.0 == 1 && !alive(&self.w, applied_of(inc, cfg, q.key), b"INCA")))) }).collect();
            if !ready.is_empty() && r.below(4) != 0 { last = r.one(&ready); }
            let x = &self.g.props[last];
            let (key, kind, t, about) = (x.key, x.kind, x.target, x.about);
            let ix = Instruction { program_id: gov, data: vec![5], accounts: vec![wr(key), rd(self.g.realm), rd(self.g.coin)] };
            let passed = self.w.data(key)[4];
            if kind == 3 {
                let old = self.g.props[about].key;
                let ix = Instruction { program_id: gov, data: vec![9], accounts: vec![wr(key), wr(old), rd(self.g.realm), rd(self.g.coin)] };
                return Some((format!("veto#{last} against {about}"), self.act(r, false, vec![ix], &[])));
            }
            if passed == 0 { return Some((format!("decide#{last}"), self.act(r, false, vec![ix], &[]))); }
            let tkey = self.target_key(t);
            let (d, p) = self.g.targets[t];
            let ix = match (kind, passed) {
                (0, 1) => ix_add_target(inc, cfg, key, payer, self.ds[d].pools[p].key),
                (1, 1) => ix_apply_weight(inc, cfg, key, payer, tkey),
                (2, 1) => ix_apply_rate(inc, cfg, key, payer),
                (0, _) => ix_veto_add(inc, cfg, key, tkey, payer),
                (1, _) => ix_veto_weight(inc, cfg, key, tkey),
                _ => ix_veto_rate(inc, cfg, key),
            };
            // the payer signs only that he pays
            Some((format!("apply#{last} kind {kind} state {passed} value {}", self.g.props[last].val), self.act(r, false, vec![ix], &[])))
        }
    }

    fn score_step(&mut self, r: &mut Rng) -> Option<(String, Sent)> {
        let (inc, cfg) = (self.g.inc, self.g.cfg);
        let t = if r.below(3) == 0 { r.below(self.g.targets.len() as u64) } else { r.below(2) } as usize;
        let (d, p) = self.g.targets[t];
        let target = self.target_key(t);
        let now = (get_slot(&self.w.svm) - self.g.genesis) / self.g.len;
        let e = if r.below(3) == 0 { now.saturating_sub(1) } else { now };
        let pool = pool_of(inc, target, e);
        if !alive(&self.w, pool, b"INCP") {
            let ix = ix_open_pool(inc, cfg, target, self.w.payer.pubkey(), e);
            let done = self.act(r, false, vec![ix], &[]);
            if done.is_ok() && alive(&self.w, pool, b"INCP") { self.g.epochs.push((t, e)); }
            return Some((format!("epoch {e} of {t}"), done));
        }
        let i = r.below(3) as usize;
        let (kp, honest, coin) = (self.men[i].kp.insecure_clone(), self.men[i].honest, self.men[i].coin);
        let receipt = self.ds[d].pools[p].receipts[i].pubkey();
        let chk = checkpoint_of(inc, cfg, receipt);
        if !alive(&self.w, chk, b"INCK") {
            let ix = ix_open_checkpoint(inc, cfg, target, receipt, kp.pubkey());
            return Some((format!("checkpoint {t} {i}"), self.act(r, honest, vec![ix], &[kp])));
        }
        let ripe = word(&self.w, chk, 152) > 0 && self.w.data(chk)[4] == 0
            && get_slot(&self.w.svm) >= self.g.genesis + (word(&self.w, chk, 136) + 1) * self.g.len + self.g.len / 2;
        if r.below(4) < if ripe { 1 } else { 3 } {
            let mut ix = ix_submit(inc, cfg, target, pool, chk, receipt, kp.pubkey(), true);
            if !honest && r.below(3) == 0 { ix.data[1] = 1; }
            return Some((format!("submit {t} {i} epoch {e}"), self.act(r, honest, vec![ix], &[kp])));
        }
        if !honest && r.below(6) == 0 {
            let ix = ix_close_checkpoint(inc, cfg, chk, kp.pubkey(), true, &[6, 1]);
            return Some((format!("close checkpoint {t} {i}"), self.sly(r, vec![ix], &[kp])));
        }
        let e = word(&self.w, chk, 136);
        let pool = pool_of(inc, target, e);
        if !alive(&self.w, pool, b"INCP") { return None; }
        let (score, cap, total, had) = (word(&self.w, chk, 152), word(&self.w, pool, 48), word(&self.w, pool, 56), coins(&self.w, coin));
        let ix = ix_claim(inc, cfg, pool, chk, kp.pubkey(), self.g.coin, coin);
        let done = self.act(r, honest, vec![ix], &[kp]);
        if done.is_ok() && self.swapped.is_none() {
            let (got, should) = (coins(&self.w, coin) - had, mul(score, cap, total));
            if got != should { self.note("COINS", format!("{got}, not {should}")); }
        }
        Some((format!("claim {t} {i} epoch {e}"), done))
    }
}

// ---- Core, the judge, and the end ----

struct Step { what: String, done: Sent, d: usize, kind: &'static str, touched: Vec<Address>, steps: Vec<(Address, i128)>,
    /// What an honest man may lose here by his own agreement, and what of it goes to the strangers.
    loss_ok: Vec<i128>, gain_ok: i128, ended: bool }

fn poke(w: &mut World, k: Address, at: usize, by: i64) {
    let mut a = w.svm.get_account(&k).unwrap();
    let v = u64::from_le_bytes(a.data[at..at + 8].try_into().unwrap()).wrapping_add_signed(by);
    a.data[at..at + 8].copy_from_slice(&v.to_le_bytes());
    w.svm.set_account(k, a).unwrap();
}

impl Game {
    fn owner(&self, i: usize) -> &Owner { &self.ds[self.cur].men[i].a.owner }
    fn kp(&self, i: usize) -> Keypair { self.owner(i).kp.insecure_clone() }
    fn fresh(&self, i: usize) -> Instruction { self.w.whole_portfolio_ix(vec![10], self.owner(i).pfl) }

    /// The keeper settles everybody and closes what is broke or thin. Says whose portfolio was closed.
    fn keep(&mut self, step: u64) -> Vec<Address> {
        let mut closed = vec![];
        // A close can first have to pay out what others have paid in; then it closes nothing, and the next one does.
        let ops: &[u8] = if step >= env("KEEPFROM", 0) { &[10, 10, 12, 12, 10] } else { &[10, 12, 10] };
        for &op in ops { for i in 0..self.ds[self.cur].men.len() {
            let pfl = self.owner(i).pfl;
            let ix = self.w.whole_portfolio_ix(vec![op], pfl);
            if self.w.send(ix, &[]).is_ok() && op == 12 { if !closed.contains(&pfl) { closed.push(pfl); } }
        } }
        closed
    }

    fn core_step(&mut self, r: &mut Rng, d: usize, step: u64) -> Option<Step> {
        let n = self.ds[d].men.len() as u64;
        let markets = self.w.markets.clone();
        let mut m = r.one(&markets);
        let own = self.ds[d].own;
        let (mut a, b) = (r.below(n) as usize, r.below(n) as usize);
        let honest: Vec<bool> = self.ds[d].men.iter().map(|m| m.honest).collect();
        let plain = |g: &Game, i: usize| g.ds[d].men[i].kind == Kind::Plain || !honest[i];
        let was: Vec<bool> = markets.iter().map(|m| self.w.of_market(*m, "status") == ACTIVE).collect();
        let mut s = Step { what: String::new(), done: Ok((0, 0)), d, kind: "", touched: vec![], steps: vec![], loss_ok: vec![0; n as usize], gain_ok: 0, ended: false };
        let mut k = r.below(120); let _ = step;
        if self.w.of_market(m, "status") != ACTIVE && r.below(2) == 0 { k = r.one(&[55, 59, 89, 90, 91, 94, 96, 97]); }
        // what is rare otherwise: somebody weak is taken over or closed, and an ended market is cleared and paid out
        let weak: Vec<usize> = (0..n as usize).filter(|i| { let o = self.owner(*i); !self.w.markets_of(o.pfl).is_empty()
            && self.ds[d].worth[*i] - (token_amount(&self.w.svm, &o.tok) as i128) < self.w.of_portfolio(o.pfl, "totalMm") as i128 }).collect();
        let mut take = false;
        if !weak.is_empty() && r.below(5) == 0 { a = r.one(&weak); take = r.below(4) != 0; k = if take { 65 } else { 59 }; }
        else if let Some(x) = markets.iter().copied().find(|m| self.w.of_market(*m, "status") != ACTIVE && (0..n as usize).any(|i| self.w.position(self.owner(i).pfl, *m).is_some())) {
            if r.below(6) == 0 {
                m = x;
                let can: Vec<usize> = (0..n as usize).filter(|i| self.w.position(self.owner(*i).pfl, m).is_some()).collect();
                a = r.one(&can);
                k = if self.w.of_market(m, "status") == RESOLVED { 95 } else { r.one(&[55, 59, 87, 87, 93]) };
            }
        }
        let segment = Rng::new(self.seed, 1_000_000 + step / 150).below(6); // up, down, still, jumps up, jumps down, stop
        match k {
            0..=17 => {
                let can: Vec<usize> = (0..n as usize).filter(|i| plain(self, *i)).collect();
                let (a, b) = (r.one(&can), r.one(&can));
                if a == b { return None; }
                if Some(m) == own && (honest[a] || honest[b]) { m = markets[0]; }
                let mark = self.w.of_market(m, "markPrice");
                let price = if !honest[a] && !honest[b] && r.below(2) == 0 { mark * (9_000 + r.below(2_000)) / 10_000 } else { 0 };
                let free = [a, b].map(|i| self.w.of_portfolio(self.owner(i).pfl, "capital")).into_iter().min().unwrap();
                let im = self.w.of_market(m, "imBps");
                let most = (free as u128 * 10_000 / im as u128 * U as u128 / mark as u128) as u64;
                let size = if r.below(3) == 0 { r.size() } else { mul(most, 50 + r.below(50), 100) }.max(1);
                let mut o = Order { price, ..Order::of(m, size) };
                o.buyer_only_reduces = r.below(12) == 0;
                o.seller_only_reduces = r.below(12) == 0;
                let ix = self.w.trades_ix(self.owner(a), self.owner(b), &[o]);
                let fee = size as i128 * mark as i128 / U as i128 * self.w.of_market(m, "tradeFeeBps") as i128 / 10_000 + 3;
                for i in [a, b] { s.loss_ok[i] = fee; }
                let (ixs, who) = (vec![self.fresh(a), self.fresh(b), ix], [self.kp(a), self.kp(b)]);
                s.done = self.act(r, honest[a] || honest[b], ixs, &who);
                (s.kind, s.what) = ("trade", format!("trade {a}<-{b} {size} @{price} mark {mark}"));
            }
            18..=33 | 100..=109 => {
                // Op 23
                let can: Vec<usize> = (0..n as usize).filter(|i| plain(self, *i)).collect();
                let a = r.one(&can);
                let makers: Vec<usize> = (0..n as usize).filter(|i| self.ds[d].men[*i].kind != Kind::Plain && *i != a).collect();
                let b = r.one(&makers);
                if Some(m) == own && (honest[a] || honest[b]) { m = markets[0]; }
                let mark = self.w.of_market(m, "markPrice");
                let kind = self.ds[d].men[b].kind;
                let buys = r.below(2) == 0;
                let gap = mark * (if honest[a] { 40 + r.below(260) } else { r.below(490) }) / 10_000;
                let limit = if buys { mark + gap } else { (mark - gap).max(1) };
                let free = [a, b].map(|i| self.w.of_portfolio(self.owner(i).pfl, "capital")).into_iter().min().unwrap();
                let size = if r.below(2) == 0 { r.size() } else { (free as u128 * U as u128 * (1 + r.below(9)) as u128 / mark as u128) as u64 }.max(1);
                let mut asks = vec![Ask { mkt: m, buys, units: size, limit, only_reduces: r.below(12) == 0 }];
                if kind != Kind::Bad && markets.len() > 1 && r.below(4) == 0 {
                    let m2 = r.one(&markets);
                    if m2 != m && Some(m2) != own { let p = self.w.of_market(m2, "markPrice"); asks.push(Ask { mkt: m2, buys: !buys, units: size / 2 + 1, limit: if buys { 1 } else { 10 * p }, only_reduces: false }); }
                }
                if kind == Kind::Bad && markets.len() > 1 && r.below(3) == 0 {
                    let m2 = r.one(&markets);
                    if m2 != m && (Some(m2) != own || !honest[a]) {
                        let (p, up) = (self.w.of_market(m2, "markPrice"), r.below(2) == 0);
                        let gap = p * (if honest[a] { 40 + r.below(260) } else { r.below(490) }) / 10_000;
                        asks.push(Ask { mkt: m2, buys: up, units: size / (1 + r.below(3)) + 1, limit: if up { p + gap } else { (p - gap).max(1) }, only_reduces: false });
                    }
                }
                if kind == Kind::Prop { for q in &mut asks { q.units = q.units.min(20 * U); } }
                let context = self.ds[d].men[b].a.context;
                let mut says = "";
                if kind == Kind::Bad {
                    let (mut price, mut units, mut next) = (limit, size, 1u64);
                    match r.below(8) {
                        0 => { says = "silent"; next = 0; }
                        1 => { says = "too dear"; price = if buys { limit + 1 } else { limit - 1 }; }
                        2 => { says = "too much"; units = size + 1; }
                        3 => { says = "a part"; units = 1 + r.below(size); }
                        4 => { says = "a gift"; price = mark; }
                        5 => { says = "nothing"; units = 0; }
                        _ => says = "greedy",
                    }
                    let mut x = self.w.svm.get_account(&context).unwrap();
                    x.data[..4].copy_from_slice(b"MRET");
                    x.data[4..8].copy_from_slice(&(if r.below(20) == 0 { 7u32 } else { 0 }).to_le_bytes());
                    for (at, v) in [(200, price), (208, units), (216, next)] { x.data[at..at + 8].copy_from_slice(&v.to_le_bytes()); }
                    if asks.len() > 1 {
                        let (mut price, mut units) = (asks[1].limit, asks[1].units);
                        match r.below(6) { 0 => price = if asks[1].buys { price + 1 } else { price.max(2) - 1 }, 1 => units += 1, 2 => units = r.below(units + 1), 3 => price = self.w.of_market(asks[1].mkt, "markPrice"), _ => {} }
                        // the request names the markets in the order of their numbers
                        if self.w.of_market(asks[1].mkt, "marketId") < self.w.of_market(m, "marketId") {
                            let first = [200, 208].map(|at| u64::from_le_bytes(x.data[at..at + 8].try_into().unwrap()));
                            for (at, v) in [(200, price), (208, units)] { x.data[at..at + 8].copy_from_slice(&v.to_le_bytes()); }
                            [price, units] = first;
                        }
                        for (at, v) in [(32, price), (40, units)] { x.data[at..at + 8].copy_from_slice(&v.to_le_bytes()); }
                    }
                    self.w.svm.set_account(context, x).unwrap();
                }
                { let amm = &self.ds[d].men[b].a; note_marks(&mut self.w, amm);
                    // the real price is not always the mark: up to 1% off, and then the PropAMM quotes the worse of the two
                    if kind == Kind::Prop && r.below(2) == 0 { let off = r.below(201); note_off(&mut self.w, amm, 9_900 + off); } }
                let ix = { let men = &self.ds[d].men; fill_ix(&self.w, &men[b].a, &men[a].a.owner, &asks) };
                let had: Vec<[i128; 2]> = asks.iter().map(|q| [a, b].map(|i| contracts(&self.w, self.owner(i), q.mkt))).collect();
                let (ixs, who) = (vec![self.fresh(a), self.fresh(b), ix], [self.kp(a)]);
                s.done = self.act(r, honest[a], ixs, &who);
                let t = self.tally.entry(format!("  {kind:?} {says} x{}{}", asks.len(), if self.swapped.is_some() { " (call changed)" } else { "" })).or_default();
                if s.done.is_ok() { t.0 += 1 } else { t.1 += 1 }
                for (q, had) in asks.iter().zip(had) {
                    let p = self.w.of_market(q.mkt, "markPrice") as i128;
                    let moved = [a, b].iter().zip(had).map(|(i, h)| (contracts(&self.w, self.owner(*i), q.mkt) - h).abs()).max().unwrap() + 2;
                    let fee = moved * p / U as i128 * self.w.of_market(q.mkt, "tradeFeeBps") as i128 / 10_000 + 3;
                    // the taker agreed to his limit
                    let worse = if q.buys { q.limit as i128 - p } else { p - q.limit as i128 }.max(0) * moved / U as i128 + 2;
                    s.loss_ok[a] += fee + if q.limit == 1 || q.limit as i128 >= 5 * p { p * moved / U as i128 * (self.w.of_market(q.mkt, "imBps") - self.w.of_market(q.mkt, "mmBps")) as i128 / 10_000 } else { worse };
                    if honest[a] && !honest[b] { s.gain_ok += worse; }
                    // the limit book agreed to the prices of its orders; the PropAMM only sells dearer and buys cheaper than the mark
                    let resting = self.ds[d].orders.iter().flatten().filter(|o| o.0 == q.mkt && o.1 != q.buys)
                        .map(|o| if o.1 { o.2 as i128 - p } else { p - o.2 as i128 }).max().unwrap_or(0).max(0) * moved / U as i128;
                    s.loss_ok[b] += fee + if kind == Kind::Book { resting + 2 } else { 0 };
                    if !honest[a] && honest[b] && kind == Kind::Book { s.gain_ok += resting + 2; }
                }
                if kind == Kind::Book && self.swapped.is_some() {
                    let most = asks.iter().map(|q| q.units).max().unwrap() as i128;
                    let far = self.ds[d].orders.iter().flatten().map(|o| (self.w.of_market(o.0, "markPrice") as i128 - o.2 as i128).abs()).max().unwrap_or(0) * most / U as i128 + 2;
                    s.loss_ok[b] += far; s.gain_ok += far;
                }
                (s.kind, s.what) = ("fill", format!("fill {a} asks {b} ({kind:?} {says}) {}{}", if buys { "buys " } else { "sells " }, asks.iter().map(|q| format!("{} limit {} ", q.units, q.limit)).collect::<String>()));
            }
            34..=54 | 110..=119 => {
                let slots = if r.below(8) == 0 { 5 + r.below(30) } else { 1 + r.below(3) };
                self.wait(slots);
                (s.kind, s.what) = ("price", format!("{slots} slots, no price"));
                if segment == 5 { return Some(s); }
                let many = slots > 4 || r.below(3) == 0;
                for m in if many { markets.clone() } else { vec![m] } {
                    if self.w.of_market(m, "status") != ACTIVE { continue; }
                    let old = self.w.of_market(m, "markPrice");
                    let gap = get_slot(&self.w.svm) - self.w.of_market(m, "lastOracleSlot");
                    let most = old * MAX_MOVE_BPS / 10_000 / if gap < 2 { 2 } else { 1 };
                    let new = if Some(m) == own { if (step / 40) % 2 == 0 { old + most } else { old - most } } else {
                        let by = most * (8 + r.below(3)) / 10;
                        let up = r.below(5) != 0;
                        match segment { 0 => if up { old + by } else { old - by }, 1 => if up { old - by } else { old + by },
                            3 => old + most, 4 => old - most, _ => if r.below(4) == 0 { old + r.below(3) - 1 } else { old } }
                    };
                    let long = long_step(&self.w, m, new);
                    let done = self.w.price_if(m, new);
                    s.what += &format!(" {old}->{new}{}", if done.is_ok() { "" } else { " refused" });
                    if done.is_ok() { s.steps.push((m, long)); let f = (long - (new as i128 - old as i128) * KS) / KS;
                        self.earned += (0..n as usize).filter(|i| !honest[*i]).map(|i| contracts(&self.w, self.owner(i), m) * f / U as i128).sum::<i128>(); }
                }
                if self.keeper { s.touched = self.keep(step); }
            }
            55..=58 => { let ix = self.fresh(a); s.done = self.sly(r, vec![ix], &[]); (s.kind, s.what) = ("refresh", format!("refresh {a}")); }
            59..=64 => {
                let ix = self.w.whole_portfolio_ix(vec![12], self.owner(a).pfl);
                s.done = self.sly(r, vec![ix], &[]);
                (s.kind, s.what) = ("close12", format!("close12 {a}")); s.touched = vec![self.owner(a).pfl];
            }
            65..=74 => {
                let a = if take || r.below(4) == 0 { a } else { (0..n as usize).filter(|i| !self.w.markets_of(self.owner(*i).pfl).is_empty())
                    .min_by_key(|i| self.w.money(self.owner(*i)) as u128 * 1_000_000 / (1 + self.w.of_portfolio(self.owner(*i).pfl, "totalMm")) as u128).unwrap_or(a) };
                if a == b || !plain(self, b) { return None; }
                let held = self.w.markets_of(self.owner(a).pfl);
                let m = if held.is_empty() { m } else { r.one(&held) };
                let ix = self.w.takeover_ix(m, self.owner(a).pfl, self.owner(b), if r.below(2) == 0 { u64::MAX } else { r.size() });
                let (ixs, who) = (vec![self.fresh(a), self.fresh(b), ix], [self.kp(b)]);
                s.done = self.act(r, honest[b], ixs, &who);
                (s.kind, s.what) = ("takeover", format!("takeover {a} by {b}")); s.touched = vec![self.owner(a).pfl];
            }
            75..=80 => {
                let free = self.w.of_portfolio(self.owner(a).pfl, "capital");
                let x = if r.below(2) == 0 { free } else { r.size().min(free) }.max(1);
                let ix = { let o = self.owner(a); self.w.pay_ix(WITHDRAW, o.pfl, o.kp.pubkey(), o.tok, x) };
                let (ixs, who) = (vec![self.fresh(a), ix], [self.kp(a)]);
                s.done = self.act(r, honest[a], ixs, &who);
                (s.kind, s.what) = ("withdraw", format!("withdraw {a} {x}"));
            }
            81..=86 => {
                let x = r.size().min(token_amount(&self.w.svm, &self.owner(a).tok)).max(1);
                let ix = { let o = self.owner(a); self.w.pay_ix(DEPOSIT, o.pfl, o.kp.pubkey(), o.tok, x) };
                let who = [self.kp(a)];
                s.done = self.act(r, honest[a], vec![ix], &who);
                (s.kind, s.what) = ("deposit", format!("deposit {a} {x}"));
            }
            87..=91 => { let ix = self.w.clear_ix(m, self.owner(a).pfl); s.done = self.sly(r, vec![ix], &[]); (s.kind, s.what) = ("clear", format!("clear {a}")); }
            92 => {
                if r.below(5) != 0 || self.w.of_market(m, "status") != ACTIVE { return None; }
                self.wait(MAX_STALENESS + 60);
                let ix = self.w.market_ix(START_WIND_DOWN, m);
                s.done = self.sly(r, vec![ix], &[]);
                (s.kind, s.what) = ("winddown", "winddown".into());
            }
            93..=94 => { let ix = self.w.market_ix(RESOLVE, m); s.done = self.sly(r, vec![ix], &[]); (s.kind, s.what) = ("resolve", "resolve".into()); }
            95..=96 => {
                let m = markets.iter().copied().find(|m| self.w.of_market(*m, "status") == RESOLVED).unwrap_or(m);
                self.w.position(self.owner(a).pfl, m)?;
                let ix = self.w.claim_ix(m, self.owner(a).pfl);
                s.done = self.sly(r, vec![ix], &[]);
                (s.kind, s.what) = ("claim", format!("claim {a}"));
            }
            97..=98 => {
                let Some(b) = (0..n as usize).find(|i| self.ds[d].men[*i].kind == Kind::Book) else { return None };
                let place = r.below(8) as usize;
                let (m, buys) = (if Some(m) == own { markets[0] } else { m }, r.below(2) == 0);
                let mark = self.w.of_market(m, "markPrice");
                let gap = mark * (5 + r.below(150)) / 10_000;
                let price = if buys { mark - gap } else { mark + gap };
                let units = r.size();
                let mut data = vec![1, place as u8, 0, buys as u8, 0, 0xFF];
                for v in [self.w.of_market(m, "marketId"), price, 0, units, 0, 0] { data.extend(v.to_le_bytes()); }
                let (program, context, who) = { let x = &self.ds[d].men[b].a; (x.program, x.context, x.owner.kp.insecure_clone()) };
                let ix = Instruction { program_id: program, accounts: vec![wr(context), sg(who.pubkey())], data };
                s.done = self.send(vec![ix], &[who]);
                if s.done.is_ok() { self.ds[d].orders[place] = Some((m, buys, price)); }
                (s.kind, s.what) = ("order", format!("order {place} {} {units} at {price}", if buys { "buy" } else { "sell" }));
            }
            _ => {
                if k != 99 { return None; }
                let op = r.one(&[DEPOSIT_BANKRUPTCY_BUFFER, DEPOSIT_CROSS_MARGIN_BUFFER]);
                if self.w.of_market(m, "status") == RESOLVED { return None; }
                let x = r.size();
                self.w.donate(op, m, x);
                (s.kind, s.what) = ("donate", format!("donate op{op} {x}"));
            }
        }
        // a bankruptcy that no buffer covers ends the market: gains are cut at the end
        s.ended = s.kind != "winddown" && markets.iter().zip(was).any(|(m, w)| w && self.w.of_market(*m, "status") != ACTIVE);
        if s.ended { self.tally.entry("market ended by a bankruptcy".into()).or_default().0 += 1; }
        Some(s)
    }

    /// The books of every program against its vaults.
    fn books(&mut self) -> Vec<(&'static str, String)> {
        let mut out = vec![];
        let w = &self.w;
        let mark = |k: Address, n: &str| number(&w.data(k), 0, "Market", n);
        for (d, x) in self.ds.iter().enumerate() {
            let money: u64 = x.portfolios.iter().filter(|p| w.svm.get_account(p).is_some_and(|a| !a.data.is_empty()))
                .map(|p| w.of_portfolio(*p, "capital") + w.of_portfolio(*p, "totalLockedMm")).sum();
            let pots: u64 = x.markets.iter().flat_map(|m| ["realizedPool", "crossMarginBuffer", "rewardAccrued", "bankruptcyBuffer"].map(|n| mark(*m, n))).sum();
            let vault = coins(w, x.vault);
            if vault < money + pots || (vault != money + pots && self.swaps == 0) { out.push(("VAULT", format!("dex {d}: {vault} in the vault, {} in the books", money + pots))); }
            for m in &x.markets { if mark(*m, "status") == ACTIVE && mark(*m, "oiLong") != mark(*m, "oiShort") { out.push(("SIDES", format!("dex {d}: longs are not shorts"))); } }
            let c = x.rew.cfg.pubkey();
            let owed = word(w, c, 296) + word(w, c, 304) + word(w, c, 312);
            let has = coins(w, x.rew.quote);
            if has < owed || (has != owed && self.swaps == 0) { out.push(("REWARD", format!("dex {d}: {has} in the quote vault, {owed} owed"))); }
            let bids = if word(w, c, 296) > 0 { x.rew.epochs.last().map_or(0, |e| word(w, e.pubkey(), 64)) } else { 0 };
            let has = coins(w, x.rew.escrow);
            if has < bids || (has != bids && self.swaps == 0) { out.push(("ESCROW", format!("dex {d}: {has} in the escrow, {bids} bid"))); }
            // whoever bid in an epoch that is settled finds the money for it
            let due: u64 = x.rew.bids.iter().filter(|b| b.open).filter_map(|b| { let e = x.rew.epochs[b.epoch].pubkey();
                (w.data(e)[4] == 1).then(|| mul(word(w, e, 48), word(w, b.key.pubkey(), 112), word(w, e, 56) + word(w, e, 64))) }).sum();
            if due > word(w, c, 312) { out.push(("BIDDERS", format!("dex {d}: {due} due, {} pending", word(w, c, 312)))); }
        }
        for (d, x) in self.ds.iter_mut().enumerate() {
            let mut held: BTreeMap<Vec<u8>, u64> = BTreeMap::new();
            for k in x.pools.iter().flat_map(|p| &p.receipts).filter(|k| alive(&self.w, k.pubkey(), b"INSR")) {
                let a = self.w.data(k.pubkey());
                *held.entry(a[16..48].to_vec()).or_default() += u64::from_le_bytes(a[8..16].try_into().unwrap());
            }
            for (i, p) in x.pools.iter_mut().enumerate() {
            let total = word(&self.w, p.key, 16);
            let theirs = held.get(p.key.as_ref()).copied().unwrap_or(0);
            if total > 0 && p.locked.is_none() { p.locked = Some(total.wrapping_sub(theirs)); }
            if total != theirs.wrapping_add(p.locked.unwrap_or(0)) { out.push(("POOL SHARES", format!("pool{d}.{i}: {total} shares, holders have {theirs}, {:?} locked", p.locked))); }
        } }
        let (w, g) = (&self.w, &self.g);
        let locked: u64 = self.men.iter().map(|m| word(w, m.escrow.pubkey(), 72)).sum();
        let has = coins(w, g.vault);
        if has < locked || (has != locked && self.swaps == 0) { out.push(("VOTE VAULT", format!("{has} coins in the vault, {locked} in the escrows"))); }
        for (i, p) in g.props.iter().enumerate() {
            let passed = w.svm.get_account(&p.key).filter(|a| a.data.len() == 144).map_or(0, |a| a.data[4]);
            if passed == 1 && p.honest_yes == 0 { out.push(("PASSED", format!("#{i} passed by strangers alone"))); }
        }
        // the coins minted for epochs
        let (mut minted, mut caps): (u64, BTreeMap<u64, u64>) = (0, BTreeMap::new());
        for (t, e) in &g.epochs {
            let k = pool_of(g.inc, self.target_key(*t), *e);
            let (cap, total, m) = (word(w, k, 48), word(w, k, 56), word(w, k, 64));
            minted += m;
            *caps.entry(*e).or_default() += cap;
            if m > cap { out.push(("MINTED", format!("{m} of {cap}"))); }
            let (d, p) = g.targets[*t];
            let mut sum = 0;
            for r in &self.ds[d].pools[p].receipts {
                let chk = checkpoint_of(g.inc, g.cfg, r.pubkey());
                if !alive(w, chk, b"INCK") || word(w, chk, 136) != *e { continue; }
                let score = word(w, chk, 152);
                sum += score;
                let held = self.held.get(&(r.pubkey(), *e)).copied().unwrap_or(0);
                if score as u128 * g.len as u128 > held { out.push(("SCORE", format!("score {score} in epoch {e} of {t}, held {held} over {}", g.len))); }
            }
            if sum > total { out.push(("SCORES", format!("{sum} of {total}"))); }
        }
        for (e, cap) in caps { if cap > 1_000 * U + e * 10 * U { out.push(("BUDGET", format!("epoch {e} may mint {cap}"))); } }
        let supply = word(w, g.coin, 36);
        if supply != g.supply + minted { out.push(("SUPPLY", format!("{supply} coins, not {} + {minted}", g.supply))); }
        let taken: u64 = (0..g.targets.len()).map(|t| self.target_key(t)).filter(|k| alive(w, *k, b"INCT")).map(|k| {
            let (a, p, from) = (word(w, k, 104), word(w, k, 112), word(w, k, 120)); if from != 0 { a.max(p) } else { a } }).sum();
        if taken != word(w, g.cfg, 200) || taken > 10_000 { out.push(("WEIGHTS", format!("{taken} in the targets, {} in the config", word(w, g.cfg, 200)))); }
        out
    }

    fn shares(&self) -> Vec<(u64, u64, u64)> {
        self.ds.iter().flat_map(|x| &x.pools).map(|p| { let (c, l) = self.money_of(p); (c + l, word(&self.w, p.key, 16), self.w.of_market(p.m, "status")) }).collect()
    }

    /// A loss that no program made, to see whether the judge finds it. Says whether there was one to make.
    fn plant(&mut self, which: u64, s: &Step) -> bool {
        let cur = &self.ds[self.cur];
        let good = cur.men.iter().position(|m| m.honest && self.w.of_portfolio(m.a.owner.pfl, "capital") > 10_000);
        let bad = cur.men.iter().position(|m| !m.honest).unwrap();
        let bad_pfl = cur.men[bad].a.owner.pfl;
        let receipts = |bk: bool| self.ds.iter().flat_map(|x| &x.pools).find(|p| p.bk == bk && alive(&self.w, p.receipts[2].pubkey(), b"INSR")
            && word(&self.w, p.receipts[2].pubkey(), 8) > 100_000).map(|p| (p.key, p.receipts[2].pubkey()));
        let pot = |bk: bool| cur.pools.iter().find(|p| p.bk == bk && p.locked.is_some() && self.money_of(p).0 > 10_000).map(|p| p.m);
        let ok = s.done.is_ok();
        match which {
            1 if s.kind == "fill" && ok => { let Some(i) = good else { return false }; let k = cur.men[i].a.owner.pfl; poke(&mut self.w, k, 104, -200); poke(&mut self.w, bad_pfl, 104, 200); }
            2 | 13 => { let Some((p, k)) = receipts(which == 13) else { return false }; poke(&mut self.w, p, 16, 5_000); poke(&mut self.w, k, 8, 5_000); }
            3 | 4 => { let Some(m) = pot(which == 4) else { return false }; poke(&mut self.w, m, if which == 4 { 392 } else { 368 }, -200); poke(&mut self.w, bad_pfl, 104, 200); }
            5 => { let (q, t) = (cur.rew.quote, cur.rew.bidders[2].2); if coins(&self.w, q) < 200 { return false; } poke(&mut self.w, q, 64, -200); poke(&mut self.w, t, 64, 200); }
            6 => { let k = self.men[4].escrow.pubkey(); poke(&mut self.w, k, 72, 1_000); }
            7 => {
                let Some((k, e, t)) = self.g.epochs.iter().find_map(|(t, e)| { let (d, p) = self.g.targets[*t]; let c = checkpoint_of(self.g.inc, self.g.cfg, self.ds[d].pools[p].receipts[2].pubkey());
                    (alive(&self.w, c, b"INCK") && word(&self.w, c, 136) == *e && word(&self.w, c, 152) > 1_000).then_some((c, *e, *t)) }) else { return false };
                let by = (word(&self.w, k, 152) / 50) as i64;
                let pool = pool_of(self.g.inc, self.target_key(t), e);
                poke(&mut self.w, k, 152, by); poke(&mut self.w, pool, 56, by);
            }
            8 => { let (c, t) = (self.g.coin, self.men[2].coin); poke(&mut self.w, c, 36, 1_000); poke(&mut self.w, t, 64, 1_000); }
            9 => {
                if self.cur != 1 { return false; }
                let (va, vb) = (self.ds[0].vault, self.ds[1].vault);
                let Some(k) = self.ds[0].men.iter().find(|m| m.honest && self.w.of_portfolio(m.a.owner.pfl, "capital") > 10_000).map(|m| m.a.owner.pfl) else { return false };
                poke(&mut self.w, k, 104, -200); poke(&mut self.w, bad_pfl, 104, 200); poke(&mut self.w, va, 64, -200); poke(&mut self.w, vb, 64, 200);
            }
            10 => {
                if s.kind != "price" || s.steps.is_empty() { return false; }
                let m = s.steps[0].0;
                if self.w.of_market(m, "oiLong") < 60 * U { return false; }
                let by = env("BY", 40_000) as i64 * if env("TURN", 0) == 1 { -1 } else { 1 }; poke(&mut self.w, m, 304, -by); poke(&mut self.w, m, 312, by);
            }
            11 => { let Some(p) = self.g.props.iter().find(|p| !p.honest && p.kind < 3 && self.w.data(p.key)[4] == 0) else { return false };
                let k = p.key; let mut a = self.w.svm.get_account(&k).unwrap(); a.data[4] = 1; self.w.svm.set_account(k, a).unwrap(); }
            12 => { let m = cur.markets[0]; poke(&mut self.w, m, 352, 1); }
            // a market that pays 1% less than it could
            14 => { let Some(m) = cur.markets.iter().copied().find(|m| s.kind == "resolve" && ok && self.w.of_market(*m, "status") == RESOLVED && self.w.of_market(*m, "resolvedNum") > 1_000_000) else { return false };
                let by = self.w.of_market(m, "resolvedNum") / 100; poke(&mut self.w, m, 408, -(by as i64)); }
            _ => return false,
        }
        true
    }

    fn judge(&mut self, s: &Step, had: &[Vec<i128>], before: &[(u64, u64, u64)]) {
        // the pools: what stands behind a share
        for (i, (a, b)) in before.iter().zip(self.shares()).enumerate() {
            let flat: Vec<bool> = self.ds.iter().flat_map(|x| &x.pools).map(|p| p.bk).collect();
            if a.1 == 0 || b.1 == 0 || b.0 as u128 * a.1 as u128 >= a.0 as u128 * b.1 as u128 { continue; }
            let text = format!("pool {i}: {}/{} is now {}/{}", a.0, a.1, b.0, b.1);
            if !flat[i] { if !(b.2 == RESOLVED && a.2 != RESOLVED) { self.note("LENDERS LOSE", text); } }
            else if s.kind != "close12" && !(s.kind == "price" && !s.touched.is_empty()) { self.note("BUFFER POOL LOSES", text); }
            else if self.keeper && s.kind == "price" {
                // With a live keeper a position had at least the thin lock before this step. What the step takes beyond
                // that is all a buffer may pay: the largest step less the smaller of fee and step, of the value.
                let m = self.ds.iter().flat_map(|x| &x.pools).nth(i).unwrap().m;
                let j = self.w.markets.iter().position(|k| *k == m).unwrap();
                let rate = self.w.of_market(m, "liqFeeBps").min(MAX_MOVE_BPS);
                let most: i128 = (0..had.len()).filter(|q| s.touched.contains(&self.owner(*q).pfl))
                    .map(|q| had[q][j].abs() * self.w.of_market(m, "markPrice") as i128 / U as i128 * 102 / 100 * (MAX_MOVE_BPS - rate) as i128 / 10_000 + TOL).sum();
                let paid = a.0 as i128 - b.0 as i128;
                self.tally.entry("buffer pays, keeper live".into()).or_default().0 += 1;
                if paid > most { self.note("BUFFER PAYS TOO MUCH", format!("{text}, at most {most}")); }
            }
        }
        for (k, t) in self.books() { self.note(k, t); }
        for d in 0..2 {
            let h = self.hash(d);
            if h == self.ds[d].hash { continue; }
            self.ds[d].hash = h;
            if d == self.cur { continue; }
            if self.swapped.is_none() { self.note("OTHER DEX", format!("dex {d} changed")); }
            let here = self.cur;
            self.enter(d);
            let (new, bad, _) = self.measure();
            for i in 0..new.len() { let x = new[i] - self.ds[d].worth[i];
                let cut = s.kind == "resolve" && self.w.markets.iter().any(|m| self.w.of_market(*m, "resolvedNum") < self.w.of_market(*m, "resolvedDen"));
                if x < -TOL && !cut && !bad[i] && !self.ds[d].bad[i] && self.ds[d].men[i].honest { self.note("OTHER DEX", format!("honest {i} of dex {d} loses {}", -x)); }
                if x > TOL && !self.ds[d].men[i].honest && !bad[i] && !self.ds[d].bad[i] { self.tally.entry("tokens sent to the other dex".into()).or_default().0 += 1; } }
            (self.ds[d].worth, self.ds[d].bad) = (new, bad);
            self.enter(here);
        }
        let d = self.cur;
        let (new, now_bad, over) = self.measure();
        let (old, bad) = (std::mem::replace(&mut self.ds[d].worth, new.clone()), std::mem::replace(&mut self.ds[d].bad, now_bad.clone()));
        let honest: Vec<bool> = self.ds[d].men.iter().map(|m| m.honest).collect();
        let n = honest.len();
        let any = s.ended || bad.iter().chain(&now_bad).any(|b| *b);
        let mut expected = vec![0i128; n];
        for (m, step) in &s.steps { let j = self.w.markets.iter().position(|k| k == m).unwrap(); for i in 0..n { expected[i] += had[i][j] * step / (U as i128 * KS); } }
        let hit: Vec<bool> = (0..n).map(|i| s.touched.contains(&self.owner(i).pfl) || s.kind == "close12" && self.swapped.is_some() && self.other == Some(self.owner(i).pfl)).collect();
        let mut fee = 0;
        if s.kind == "takeover" { for (j, m) in self.w.markets.clone().iter().enumerate() { for i in (0..n).filter(|i| hit[*i]) {
            fee += (had[i][j] - contracts(&self.w, self.owner(i), *m)).abs() * self.w.of_market(*m, "markPrice") as i128 / U as i128 * self.w.of_market(*m, "liqFeeBps") as i128 / 10_000 + 2;
        } } }
        if any { let t = self.tally.entry("steps with somebody broke".into()).or_default(); t.0 += 1; }
        if self.keeper && now_bad.contains(&true) && !bad.contains(&true) { self.note("BROKE, KEEPER LIVE", format!("{now_bad:?}")); }
        if !any { for (j, x) in over.iter().enumerate() { if *x > 2 * TOL { self.note("INSOLVENT", format!("market {j} owes {x} more than it has")); } } }
        // at the end of a market gains can be cut to what the losers paid: only if somebody was broke
        if s.kind == "resolve" { for e in 0..2 { for m in self.ds[e].markets.clone() {
            let short = self.w.of_market(m, "resolvedDen") as i128 - self.w.of_market(m, "resolvedNum") as i128;
            if self.w.of_market(m, "status") == RESOLVED && short > self.debts[e] + TOL { self.note("CUT TOO DEEP", format!("dex {e}: short by {short}, unpaid debts {}", self.debts[e])); }
            if short > TOL { self.tally.entry("resolved short".into()).or_default().0 += 1; }
        } } }
        let cut = self.w.markets.iter().any(|m| self.w.of_market(*m, "resolvedNum") < self.w.of_market(*m, "resolvedDen"));
        for i in (0..n).filter(|i| honest[*i] && !hit[*i] && !bad[*i] && !now_bad[*i]) {
            let x = new[i] - old[i] - expected[i];
            if x < -TOL - s.loss_ok[i] && !(cut && s.kind == "resolve") { self.note(if any { "HONEST LOSES, SOMEBODY BROKE" } else { "HONEST LOSES" }, format!("{i} loses {} (agreed {})", -x, s.loss_ok[i])); }
        }
        // funding and price, both ways: everybody whom nobody touched has what the model says
        if s.kind == "price" && env("ONESIDED", 0) == 0 { for i in (0..n).filter(|i| !hit[*i] && !bad[*i] && !now_bad[*i]) {
            let x = new[i] - old[i] - expected[i];
            if x.abs() > TOL { self.note("PRICE STEP OFF", format!("{i} has {x} more than the model says")); }
        } }
        let paid: i128 = before.iter().zip(self.shares()).map(|(a, b)| (a.0 as i128 - b.0 as i128).max(0)).sum();
        // a closing: the traders get what the buffers pay, and not more
        let mut fell = 0;
        for m in self.w.markets.clone() {
            let b = self.w.of_market(m, "bankruptcyBuffer");
            fell += self.buffers.insert(m, b).unwrap_or(0) as i128 - b as i128;
        }
        let gone = if s.kind == "close12" || s.kind == "price" && !s.touched.is_empty() { fell } else { 0 };
        // a stranger may send the payout of his own shares or bids to a trader of his
        let fee = fee + if self.swapped.is_some() && s.kind == "pool" { paid } else if self.swapped.is_some() && s.kind == "reward" { (self.quote[d] - coins(&self.w, self.ds[d].rew.quote) as i128).max(0) } else { 0 };
        self.quote[d] = coins(&self.w, self.ds[d].rew.quote) as i128;
        // a debt that an empty buffer left unpaid: the market ends in the same step
        let empty = matches!(s.kind, "close12" | "price") && self.w.markets.iter().any(|m| self.w.of_market(*m, "status") != ACTIVE && self.w.of_market(*m, "bankruptcyBuffer") == 0);
        let left = |all: bool| if empty { (0..n).filter(|i| hit[*i] && all).map(|i| (new[i] - old[i] - expected[i]).max(0)).sum::<i128>() } else { 0 };
        let left_all = left(true) + if empty { (-gone).max(0) } else { 0 };
        self.debts[d] += left_all;
        if s.ended && !empty { self.note("ENDED BESIDE A BUFFER", String::new()); }
        // a debt that a buffer pays, or nobody: only for somebody who was closed and has no free money left
        let closing = matches!(s.kind, "close12" | "price");
        for i in (0..n).filter(|i| closing && hit[*i]) {
            let x = new[i] - old[i] - expected[i];
            if x > TOL && self.w.of_portfolio(self.owner(i).pfl, "capital") as i128 > TOL { self.note("DEBT PAID, MONEY LEFT", format!("{i} is spared {x}")); }
        }
        let x = (0..n).filter(|i| !honest[*i]).map(|i| new[i] - old[i] - expected[i]).zip((0..n).filter(|i| !honest[*i])).map(|(x, i)| if closing && hit[i] { x.min(0) } else { x }).sum::<i128>();
        if x > TOL + fee + s.gain_ok { self.note(if any { "STRANGERS WIN, SOMEBODY BROKE" } else { "STRANGERS WIN" }, format!("{x} (agreed {})", fee + s.gain_ok)); }
        let all = (0..n).map(|i| new[i] - old[i] - expected[i]).sum::<i128>() - gone;
        if all > TOL + fee + left_all { self.note("ALL WIN", format!("{all}")); }
    }

    fn show(&self) {
        let w = &self.w;
        for (j, m) in w.markets.iter().enumerate() {
            let f = |n: &str| w.of_market(*m, n);
            println!("     m{j} st {} mark {} oi {}/{} raw {}/{} owed {} pool {} xm {} lent {} bk {} legs {} age {} liq {} im {} front {}", f("status"), f("markPrice"), f("oiLong"), f("oiShort"), f("rawBasisLong"),
                f("rawBasisShort"), f("totalPosPnl"), f("realizedPool"), f("crossMarginBuffer"), f("crossMarginLent"), f("bankruptcyBuffer"), f("activeLegs"), get_slot(&w.svm) - f("lastOracleSlot"), f("liqFeeBps"), f("imBps"), f("maxFrontBps"));
        }
        for i in 0..self.ds[self.cur].men.len() {
            let o = self.owner(i);
            let legs: Vec<String> = w.markets.iter().enumerate().filter(|(_, m)| w.position(o.pfl, **m).is_some()).map(|(j, m)| format!("m{j} side {} raw {} lock {} gain {}",
                w.of_position(o, *m, "side"), w.of_position(o, *m, "rawBasis"), w.of_position(o, *m, "lockedMm"), w.of_position(o, *m, "posPnl"))).collect();
            println!("     {i} tok {} free {} mm {} | {}", token_amount(&w.svm, &o.tok), w.of_portfolio(o.pfl, "capital"), w.of_portfolio(o.pfl, "totalMm"), legs.join("; "));
        }
    }

    fn end(&mut self) {
        self.wait(MAX_STALENESS + 60);
        let broke = self.tally.contains_key("steps with somebody broke");
        for d in 0..2 {
            self.enter(d);
            let (due, _, _) = self.measure();
            let markets = self.w.markets.clone();
            // half of the games collect what is due before anybody starts a wind-down
            let first = env("ENDKEEP", self.seed % 2) == 1;
            if first { self.keep(u64::MAX); }
            if env("TRACE", 0) == 1 { println!("END dex {d}, due {due:?}"); self.show(); }
            for m in &markets { let ix = self.w.market_ix(START_WIND_DOWN, *m); let _ = self.w.send(ix, &[]); }
            for _ in 0..3 {
                self.keep(u64::MAX);
                for m in &markets { for i in 0..self.ds[d].men.len() { let ix = self.w.clear_ix(*m, self.owner(i).pfl); let _ = self.w.send(ix, &[]); } }
            }
            self.wait(1);
            for (j, m) in markets.iter().enumerate() {
                let ix = self.w.market_ix(RESOLVE, *m); let _ = self.w.send(ix, &[]);
                if self.w.of_market(*m, "status") != RESOLVED { self.note("END", format!("dex {d}: market {j} is not resolved, {} positions", self.w.of_market(*m, "activeLegs"))); }
                for i in 0..self.ds[d].men.len() { let pfl = self.owner(i).pfl; if self.w.position(pfl, *m).is_some() {
                    let ix = self.w.claim_ix(*m, pfl); if let Err(e) = self.w.send(ix, &[]) { self.note("END", format!("claim {i} {e}")); } } }
            }
            if env("TRACE", 0) == 1 { println!("END dex {d}, resolved: {:?}", markets.iter().map(|m| (self.w.of_market(*m, "resolvedNum"), self.w.of_market(*m, "resolvedDen"), self.w.of_market(*m, "bankruptcyBuffer"))).collect::<Vec<_>>()); }
            for i in 0..self.ds[d].men.len() {
                let (money, ix, kp) = { let o = self.owner(i); let x = self.w.money(o); (x, self.w.pay_ix(WITHDRAW, o.pfl, o.kp.pubkey(), o.tok, x), o.kp.insecure_clone()) };
                if money > 0 { if let Err(e) = self.w.send(ix, &[&kp]) { self.note("END", format!("dex {d}: {i} cannot withdraw {money}: {e}")); } }
                let short = due[i] - raw(&self.w, self.owner(i));
                let cut = markets.iter().any(|m| self.w.of_market(*m, "resolvedNum") < self.w.of_market(*m, "resolvedDen") && self.w.of_market(*m, "bankruptcyBuffer") == 0);
                if short > TOL { self.tally.entry("end: less than the worth".into()).or_default().0 += 1; if !broke && (first || !cut) { self.note("END", format!("dex {d}: {i} gets {short} less than {}", due[i])); } }
            }
            // the stakers
            for (what, wait) in [("request", 40), ("leave", 0)] {
                for p in 0..self.ds[d].pools.len() { for i in 0..3 {
                    let q = self.real(d, p, i);
                    let (bk, delay, key) = { let l = &self.ds[d].pools[q]; (l.bk, l.wait, l.key) };
                    let k = self.ds[d].pools[p].receipts[i].pubkey();
                    if !alive(&self.w, k, b"INSR") || word(&self.w, k, 8) == 0 { continue; }
                    let me = self.men[i].kp.insecure_clone();
                    let (held, cash, total) = (word(&self.w, k, 8), self.money_of(&self.ds[d].pools[q]).0, word(&self.w, key, 16));
                    if mul(held, cash, total) == 0 {
                        if what == "leave" { let ix = self.pool_ix(d, p, i, 6, &[]); if let Err(e) = self.w.send(ix, &[&me]) { self.note("END", format!("pool{d}.{p}: {i} cannot forfeit {e}")); } }
                        continue;
                    }
                    if what == "request" {
                        if delay > 0 { if word(&self.w, k, 88) > 0 { let ix = self.pool_ix(d, p, i, 5, &[]); let _ = self.w.send(ix, &[&me]); }
                            let ix = self.pool_ix(d, p, i, 4, &[held]); if let Err(e) = self.w.send(ix, &[&me]) { self.note("END", format!("pool{d}.{p}: {i} cannot ask {e}")); } }
                        continue;
                    }
                    let (had, ix) = (coins(&self.w, self.men[i].tok), self.pool_ix(d, p, i, if bk { 8 } else { 2 }, &[held, 1]));
                    match self.w.send(ix, &[&me]) { Err(e) => self.note("END", format!("pool{d}.{p}: {i} cannot leave {e}")),
                        Ok(_) => { let got = coins(&self.w, self.men[i].tok) - had; let v = mul(held, cash, total); if got + if delay > 0 { TOL as u64 } else { 2 } < v { self.note("END", format!("pool{d}.{p}: {i} gets {got} of {v}")); } } }
                } }
                self.wait(wait);
            }
            // the bidders
            let mut r = Rng::new(self.seed, 77);
            for _ in 0..6 {
                self.wait(33);
                let n = self.ds[d].rew.epochs.len();
                if n > 0 && word(&self.w, self.ds[d].rew.cfg.pubkey(), 296) > 0 { let ix = self.rew_ix(d, 3, n - 1, 0, 0); if let Err(e) = self.w.send(ix, &[]) { self.note("END", format!("dex {d}: no settling {e}")); } }
                for at in 0..self.ds[d].rew.bids.len() { let (open, e, who) = { let b = &self.ds[d].rew.bids[at]; (b.open, b.epoch, b.who) }; if !open { continue; }
                    let (ix, kp) = (self.rew_ix(d, 4, e, at, 0), self.ds[d].rew.bidders[who].0.insecure_clone());
                    match self.w.send(ix, &[&kp]) { Ok(_) => self.ds[d].rew.bids[at].open = false, Err(e) => self.note("END", format!("dex {d}: bidder {who} cannot claim {e}")) } }
                env("SWAP", 1); self.swapped = None;
                for _ in 0..4 { let _ = self.reward_step(&mut r, d, true); }
                self.swapped = None;
            }
            for (k, t) in self.books() { self.note(k, format!("at the end: {t}")); }
        }
        self.wait(150);
        for i in 0..5 {
            let x = word(&self.w, self.men[i].escrow.pubkey(), 72);
            let (ix, kp) = (self.unlock_ix(i, x), self.men[i].kp.insecure_clone());
            if x > 0 { if let Err(e) = self.w.send(ix, &[&kp]) { self.note("END", format!("voter {i} cannot unlock {e}")); } }
        }
    }
}

/// One game. With `keep`, only these steps are played.
fn play(seed: u64, steps: u64, keep: Option<&[u64]>) -> Game {
    let mut g = Game::new(seed);
    let mut planted = env("PLANT", 0) == 0;
    let trace = env("TRACE", 0) == 1;
    for step in 0..steps {
        if keep.is_some_and(|k| k.binary_search(&step).is_err()) { continue; }
        let mut r = Rng::new(seed, step);
        let d = if r.below(10) < 7 { 0 } else { 1 };
        g.enter(d);
        g.swapped = None;
        if step % 10 == 0 || keep.is_some() { g.known(); }
        let had: Vec<Vec<i128>> = g.ds[d].men.iter().map(|m| g.w.markets.iter().map(|k| contracts(&g.w, &m.a.owner, *k)).collect()).collect();
        let before = g.shares();
        let part = |w: Option<(String, Sent)>, kind: &'static str, n: usize| w.map(|(what, done)| Step { what, done, d, kind, touched: vec![], steps: vec![], loss_ok: vec![0; n], gain_ok: 0, ended: false });
        let n = had.len();
        let s = match r.below(100) {
            0..=52 => g.core_step(&mut r, d, step),
            53..=67 => { let x = g.pool_step(&mut r, d); part(x, "pool", n) }
            68..=75 => { let x = g.reward_step(&mut r, d, false); part(x, "reward", n) }
            76..=86 => { let x = g.vote_step(&mut r); part(x, "vote", n) }
            _ => { let x = g.score_step(&mut r); part(x, "score", n) }
        };
        let Some(s) = s else { continue };
        let name = s.what.split(' ').next().unwrap().trim_matches(|c: char| c.is_ascii_digit() || c == '#' || c == '.').to_string();
        let name = format!("{} {}", s.kind, name.split('#').next().unwrap());
        let t = g.tally.entry(name.clone()).or_default();
        if s.done.is_ok() { t.0 += 1 } else { t.1 += 1 }
        if let Err(e) = &s.done { if env("ERRORS", 0) == 1 { g.tally.entry(format!("  {name}: {e}")).or_default().1 += 1; } }
        if trace && step >= env("FROM", 0) { println!("{step} dex {} {} {} -> {:?}", s.d, s.what, g.swapped.clone().unwrap_or_default(), s.done); }
        if !planted && step >= 120 && g.plant(env("PLANT", 0), &s) { planted = true; g.tally.entry("PLANTED".into()).or_default().0 += 1; if trace { println!("PLANTED"); } }
        else if s.done.is_err() { continue; }
        g.log.push(format!("{step} d{} {}", s.d, s.what));
        let count = g.notes.len();
        g.judge(&s, &had, &before);
        if trace && step >= env("FROM", 0) { for (_, t) in &g.notes[count..] { println!("   ALARM {t}"); } println!("   worth {:?} bad {:?}", g.ds[d].worth, g.ds[d].bad); g.show(); }
        if keep.is_some() && g.notes.iter().any(|n| Some(&n.0) == g_target().as_ref()) { return g; }
    }
    g.end();
    g
}

fn g_target() -> Option<String> { std::env::var("SHRINK").ok() }

#[test]
fn play_all() {
    let (from, runs, steps) = (env("SEED", 1), env("RUNS", 5), env("STEPS", 600));
    let start = std::time::Instant::now();
    let (mut tally, mut kinds, mut earned): (BTreeMap<String, (u64, u64)>, BTreeMap<String, u64>, Vec<i128>) = Default::default();
    let mut shown: BTreeMap<String, u64> = BTreeMap::new();
    for seed in from..from + runs {
        if env("MINUTES", 0) > 0 && start.elapsed().as_secs() > 60 * env("MINUTES", 0) { println!("stopped before seed {seed}"); break; }
        let done = std::panic::catch_unwind(|| play(seed, steps, None));
        let Ok(g) = done else { println!("PANIC in seed {seed}"); if env("QUIET", 0) == 1 { println!("seed {seed} codes [1]"); } *kinds.entry("PANIC".into()).or_default() += 1; continue };
        for (k, (a, b)) in &g.tally { let t = tally.entry(k.clone()).or_default(); t.0 += a; t.1 += b; }
        tally.entry("games".into()).or_default().0 += 1;
        if g.keeper { tally.entry("games with a keeper".into()).or_default().0 += 1; }
        earned.push(g.earned);
        if env("QUIET", 0) == 1 {
            let codes: std::collections::BTreeSet<u64> = g.notes.iter().map(|n| { let mut h = 7u64; for b in n.0.bytes() { h = h.wrapping_mul(131).wrapping_add(b as u64); } h % 10_000 }).collect();
            if !codes.is_empty() { println!("seed {seed} codes {codes:?}"); }
            continue;
        }
        for (k, text) in &g.notes {
            *kinds.entry(k.clone()).or_default() += 1;
            let c = shown.entry(k.clone()).or_default();
            *c += 1;
            if *c <= env("SHOW", 6) { println!("{text}"); }
        }
    }
    earned.sort();
    println!("time {:?}; funding won by the strangers per game: least {:?} middle {:?} most {:?}", start.elapsed(), earned.first(), earned.get(earned.len() / 2), earned.last());
    for (k, (ok, no)) in &tally { println!("{k:<34} worked {ok:>7} refused {no:>7}"); }
    println!("ALARMS {kinds:?}");
}

/// Leaves out steps of the game `SEED` as long as the alarm `SHRINK` still comes.
#[test]
fn play_shrink() {
    let (Some(want), seed, steps) = (g_target(), env("SEED", 1), env("STEPS", 600)) else { return };
    let comes = |keep: &[u64]| std::panic::catch_unwind(|| play(seed, steps, Some(keep)).notes.iter().any(|n| n.0 == want)).unwrap_or(false);
    let mut keep: Vec<u64> = (0..steps).collect();
    assert!(comes(&keep), "the alarm does not come");
    let mut size = keep.len() / 2;
    while size > 0 {
        let mut at = 0;
        while at < keep.len() {
            let mut less = keep.clone();
            less.drain(at..(at + size).min(keep.len()));
            if comes(&less) { keep = less } else { at += size }
        }
        size /= 2;
    }
    println!("{} steps: {keep:?}", keep.len());
    unsafe { std::env::set_var("TRACE", "1") };
    play(seed, steps, Some(&keep));
}

/// StartEpoch with another account in the place of the vault of the dex. With a fee to claim Core refuses it. Without
/// one no money moves in this call, and the pot is only what is left over from before.
#[test]
fn play_start_epoch_with_another_vault() {
    for fee in [true, false] {
        let mut g = Game::new(5);
        g.enter(0);
        let (cfg, m) = (g.ds[0].rew.cfg.pubkey(), g.ds[0].rew.m);
        let quote = g.ds[0].rew.quote;
        // the pot: a fee that the market owes, or a rest from an earlier epoch
        let vault = g.w.vault;
        if fee { poke(&mut g.w, m, 400, 200_000); poke(&mut g.w, vault, 64, 200_000); } else { poke(&mut g.w, cfg, 304, 200_000); poke(&mut g.w, quote, 64, 200_000); }
        let key = blank(&mut g.w, g.rw, EPOCH_SIZE);
        g.ds[0].rew.epochs.push(key.insecure_clone());
        let mut ix = g.rew_ix(0, 1, 0, 0, 0);
        ix.accounts[6].pubkey = g.ds[1].vault;
        let had = (coins(&g.w, vault), coins(&g.w, g.ds[1].vault), coins(&g.w, quote));
        let done = g.send(vec![ix], &[key.insecure_clone()]);
        println!("fee to claim {fee}: {done:?}");
        assert_eq!(done.is_ok(), !fee);
        assert_eq!(had, (coins(&g.w, vault), coins(&g.w, g.ds[1].vault), coins(&g.w, quote)));
        if fee { let ix = g.rew_ix(0, 1, 0, 0, 0); g.send(vec![ix], &[key]).unwrap(); }
        assert_eq!(word(&g.w, cfg, 296), 200_000);
        assert_eq!(coins(&g.w, quote), 200_000);
    }
}
