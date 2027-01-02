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
struct Rw { cfg: Keypair, auth: Address, claim: Address, m: Address, quote: Address, target: Address, escrow: Address,
    epochs: Vec<Keypair>, bids: Vec<Bid>, bidders: Vec<(Keypair, Address, Address)> }

struct Dx { dex: Address, vault: Address, markets: Vec<Address>, portfolios: Vec<Address>, men: Vec<Man>, pools: Vec<Pl>,
    rew: Rw, own: Option<Address>, worth: Vec<i128>, bad: Vec<bool>, hash: u64, orders: [Option<Ord8>; 8], feeds: Vec<Feed>, keys: Vec<Keypair>, terms: Vec<Terms> }

/// What the owner of the limit book asked for in one of its places, noted here and not read from the book.
#[derive(Clone, Copy, Debug)]
struct Ord8 { m: Address, buys: bool, kind: u8, flags: u8, limit: u64, trigger: u64, param: u64, qty: u64, expiry: u64, link: Option<usize>, filled: u64, last: u64,
    /// The best mark since it was placed, for an order that follows the price.
    best: u64 }
impl Ord8 {
    /// The worst price that its owner agreed to at this mark.
    fn worst(&self, mark: u64) -> u64 {
        let slip = match self.kind { 0 => return self.limit, 1 | 2 => mul(mark, self.param, 10_000), _ => 0 };
        let x = if self.buys { mark + slip } else { mark.saturating_sub(slip).max(1) };
        if self.limit == 0 { x } else if self.buys { x.min(self.limit) } else { x.max(self.limit) }
    }
}
/// The oracle of a market: 0 a key, 1 the adapter, 2 the adapter that smooths, 3 the EWMA oracle.
#[derive(Clone, Copy, Debug)]
struct Feed { m: Address, kind: u8, program: Address, record: Address, auth: Address, feed: Address, publisher: Address, drift: u64, age: u64, fmt: u8, qfmt: u8, e: i32, two: bool, qfeed: Address }

/// Stakers of the pools, who are also voters. 0, 1, 3 are honest; 2 and 4 are the strangers.
struct Staker { kp: Keypair, tok: Address, coin: Address, escrow: Keypair, honest: bool }
struct Prop { key: Address, kind: u64, honest: bool, target: usize, val: u64, honest_yes: u64, about: usize }

struct Gov { gov: Address, inc: Address, realm: Address, coin: Address, vault: Address, auth: Address, cfg: Address,
    /// The pools that can be targets: dex and place of the pool.
    targets: Vec<(usize, usize)>, props: Vec<Prop>, epochs: Vec<(usize, u64)>, supply: u64, len: u64, genesis: u64 }

struct Game { w: World, ds: Vec<Dx>, cur: usize, bp: Address, rw: Address, men: Vec<Staker>, g: Gov, all: Vec<Address>,
    /// Shares times slots of each receipt in each epoch, counted from outside.
    held: BTreeMap<(Address, u64), u128>, keeper: bool, seed: u64, swapped: Option<String>, swaps: u64, spare: BTreeMap<String, u64>, next: Option<(usize, usize)>, raws: BTreeMap<(usize, usize), i128>,
    tally: BTreeMap<String, (u64, u64)>, notes: Vec<(String, String)>, log: Vec<String>, earned: i128, quote: [i128; 2], buffers: BTreeMap<Address, u64>, other: Option<Address>, debts: [i128; 2], claimed: i128, ids: BTreeMap<Address, u64>, burns: bool, coin_rewards: bool }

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

/// Nothing, or next to nothing.
fn crumb(r: &mut Rng) -> u64 { let most = r.one(&[1u64, 100, 10_000]); r.below(most) }

/// True if a vault holds another surplus than the gifts so far. Only a step with a swapped account can add a gift.
fn surplus(spare: &mut BTreeMap<String, u64>, swapped: bool, what: String, over: u64) -> bool {
    let was = spare.entry(what).or_default();
    if swapped && over > *was { *was = over; }
    over != *was
}

impl Game {
    fn new(seed: u64) -> Game {
        seed_keys(seed);
        LAST.with(|l| l.borrow_mut().clear());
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
        // the coin of the votes
        let cfg = blank(&mut w, inc, CFG_SIZE);
        let coin = Address::new_unique();
        let parts = [22u64, 22, 20, 17, 19];
        let coin_rewards = env("COIN", seed % 2) == 1;
        let supply: u64 = parts.iter().map(|p| p * 10_000 * U).sum::<u64>() + if coin_rewards { 30_000 * U } else { 0 };
        let mint = Account { lamports: 10_000_000, data: make_spl_mint(6, supply, &mint_auth(inc, cfg.pubkey())),
            owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 };
        w.svm.set_account(coin, mint).unwrap();
        let mut ds = vec![];
        for d in 0..2 {
            if d == 1 { w.new_dex(); }
            ds.push(Game::dex(&mut w, &mut r, d, bp, rw, book, bad, (coin_rewards && d == 0).then_some(coin)));
        }
        let realm = blank(&mut w, gov, 88);
        let auth = Address::find_program_address(&[b"govv", realm.pubkey().as_ref()], &gov).0;
        let vault = create_tok_acc(&mut w.svm, &coin, &auth, 0);
        let period = r.one(&[30u64, 60, 60, 120]);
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
            delay: (2 * period).div_ceil(len) + r.below(2), max_targets: 4 };
        let first: Vec<First> = targets[..2].iter().zip([r.one(&[5_000u64, 3_333]), 3_000]).map(|((d, p), weight)|
            First { key: ds[*d].pools[*p].key, kind: 1, program: bp, weight }).collect();
        let payer = w.payer.insecure_clone();
        init_with_targets(&mut w.svm, inc, &payer, &cfg, coin, &s, gov, realm.pubkey(), &first);
        let genesis = get_slot(&w.svm);
        let g = Gov { gov, inc, realm: realm.pubkey(), coin, vault, auth, cfg: cfg.pubkey(), targets, props: vec![], epochs: vec![],
            supply, len, genesis };
        let mut game = Game { w, ds, cur: 1, bp, rw, men, g, all: vec![], held: BTreeMap::new(), keeper: r.below(2) == 0, seed,
            swapped: None, swaps: 0, spare: BTreeMap::new(), next: None, raws: BTreeMap::new(), tally: BTreeMap::new(), notes: vec![], log: vec![], earned: 0, quote: [0; 2], buffers: BTreeMap::new(), other: None, debts: [0; 2], claimed: 0, ids: BTreeMap::new(), burns: false, coin_rewards };
        if let Ok(k) = std::env::var("KEEPER") { game.keeper = k == "1"; }
        for i in 0..5 { let x = coins(&game.w, game.men[i].coin); let ix = game.lock_ix(i, x - x / 50); let s = [game.men[i].kp.insecure_clone(), game.men[i].escrow.insecure_clone()]; game.send(vec![ix], &s).unwrap(); }
        for d in 0..2 { for m in game.ds[d].markets.clone() { let id = game.w.of_market(m, "marketId"); game.ids.insert(m, id); } }
        game.known();
        for d in 0..2 { game.enter(d); let (v, b, _) = game.measure(); game.ds[d].worth = v; game.ds[d].bad = b; game.ds[d].hash = game.hash(d); }
        game
    }

    fn dex(w: &mut World, r: &mut Rng, d: usize, bp: Address, rw: Address, book: Address, bad: Address, coin: Option<Address>) -> Dx {
        let (mut feeds, mut keys, mut all_terms) = (vec![], vec![], vec![]);
        let cfg = blank(w, rw, REW_SIZE);
        let auth = Address::find_program_address(&[b"rewm", cfg.pubkey().as_ref()], &rw).0;
        let claim = Address::find_program_address(&[b"rewc", cfg.pubkey().as_ref()], &rw).0;
        let n = if d == 0 { 1 + r.below(3) } else { 1 } as usize;
        let own = n > 1 && r.below(2) == 0;
        let mut pools = vec![];
        for j in 0..n {
            let key = create_prog_acc_kp(&mut w.svm, &w.core, size("Market"));
            let m = key.pubkey();
            let mut t = Terms { max_front_bps: r.one(&[0, 5_000, 10_000]), reward_recipient: if j == 0 { claim } else { w.admin.pubkey() }, ..w.terms() };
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
            let penny = d == 0 && j == 0 && env("PENNY", 0) == 1;
            let start = if penny { 11_000 + r.below(40_000) } else { PRICE };
            let kind = if penny { 3 } else { match std::env::var("ORACLE") { Ok(k) => k.parse().unwrap(), _ => r.below(4) as u8 } };
            let orc = Feed::new(w, r, m, kind, &mut t);
            w.send(ix_new_market(w.core, w.dex, m, w.mint, orc.0.auth, &t), &[&key]).unwrap();
            if kind > 0 { orc.0.publish(w, start); if orc.0.two { orc.0.write(w, orc.0.qfeed, orc.0.qfmt, 1_000_000); } let ix = orc.0.init_ix(w, &orc.1); w.send(ix, &[&orc.3]).unwrap();
                // planted: the program keeps a price far longer than the creator asked for
                if env("FPLANT", 0) == 1 { let mut a = w.svm.get_account(&orc.0.record).unwrap(); let at = if orc.0.kind == 3 { 168 } else { 104 }; a.data[at..at + 8].copy_from_slice(&1_000u64.to_le_bytes()); w.svm.set_account(orc.0.record, a).unwrap(); } }
            feeds.push(orc.0);
            keys.push(key.insecure_clone());
            all_terms.push(t.clone());
            w.markets.push(m);
            w.wait(1);
            feeds.last().unwrap().publish(w, start);
            feeds.last().unwrap().crank(w, start).unwrap();
            for (p, cool) in pools.iter().filter(|(p, _)| p.m == m) {
                let data = [&[if p.bk { 7u8 } else { 0 }][..], &cool.to_le_bytes(), &p.wait.to_le_bytes()].concat();
                let accounts = vec![wr(p.key), sw(w.payer.pubkey()), rd(m), rd(w.dex), rd(w.mint), rd(w.core), rd(SYSTEM_PROGRAM_ID)];
                w.send(Instruction { program_id: bp, accounts, data }, &[]).unwrap();
            }
        }
        let markets = w.markets.clone();
        let m = markets[0];
        // the reward of the first market
        let target = coin.unwrap_or_else(Address::new_unique);
        let someone = Address::new_unique();
        if coin.is_none() { w.svm.set_account(target, Account { lamports: 10_000_000, data: make_spl_mint(std::env::var("DEC").ok().and_then(|v| v.parse().ok()).unwrap_or(6u8), 3_000_000 * U, &someone), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap(); }
        let mint = w.mint;
        let quote = create_tok_acc(&mut w.svm, &mint, &auth, 0);
        let escrow = create_tok_acc(&mut w.svm, &target, &auth, 0);
        let bidders = (0..3).map(|_| { let kp = Keypair::new(); w.svm.airdrop(&kp.pubkey(), 10_000_000_000).unwrap();
            let (a, b) = (create_tok_acc(&mut w.svm, &target, &kp.pubkey(), if coin.is_some() { 10_000 * U } else { 1_000_000 * U }), create_tok_acc(&mut w.svm, &mint, &kp.pubkey(), 0)); (kp, a, b) }).collect();
        let numbers = [32, r.one(&[1u64, 1_000, 100_000]), U, r.one(&[1u64, 300_000])];
        let ix = Instruction { program_id: rw, data: [vec![0u8], numbers.iter().flat_map(|n| n.to_le_bytes()).collect()].concat(),
            accounts: vec![sw(cfg.pubkey()), rd(w.core), rd(w.dex), rd(m), rd(auth), rd(mint), rd(quote), rd(target), rd(escrow), rd(TOKEN_PROGRAM_ID)] };
        w.send(ix, &[&cfg]).unwrap();
        let rew = Rw { cfg, auth, claim, m, quote, target, escrow, epochs: vec![], bids: vec![], bidders };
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
            pools: pools.into_iter().map(|p| p.0).collect(), rew, worth: vec![], bad: vec![], hash: 0, orders: [None; 8], feeds, keys, terms: all_terms }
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
            v.extend([x.dex, x.vault, x.rew.cfg.pubkey(), x.rew.auth, x.rew.claim, x.rew.quote, x.rew.target, x.rew.escrow]);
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
        self.other = None;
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
        Feed::clock(&mut self.w);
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
        if env("POOLS", 1) == 0 { return None; }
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
                if total > 0 && total as u128 > 1_000 * cash as u128 { self.note("DEPOSIT INTO A POOL WORTH NOTHING", format!("{total} shares, {cash} in it")); }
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
        let pots: Vec<(u64, u64, u64)> = self.ds[d].markets.iter().map(|m| (self.w.of_market(*m, "bankruptcyBuffer"), self.w.of_market(*m, "crossMarginBuffer"), pays(&self.w, *m))).collect();
        let done = self.act(r, honest, vec![ix], &[me]);
        if done.is_ok() { for (j, (bk, xm, pay)) in pots.into_iter().enumerate() {
            let m = self.ds[d].markets[j];
            let mut wrong = vec![];
            let f = |n: &str| self.w.of_market(m, n);
            if f("bankruptcyBuffer") < bk {
                let open = (f("oiLong").max(f("oiShort")) as u128 * f("markPrice") as u128).div_ceil(U as u128);
                let asks = (open * f("minBankruptcyBufferBps") as u128).div_ceil(10_000);
                let uncleared = f("oiLong") == 0 && f("rawBasisLong") != 0 || f("oiShort") == 0 && f("rawBasisShort") != 0;
                if uncleared || (f("bankruptcyBuffer") as u128) < asks { wrong.push(("BUFFER BELOW ITS SHARE", format!("market {j}: {bk} -> {}, the positions ask {asks}, uncleared {uncleared}", f("bankruptcyBuffer")))); }
            }
            if f("crossMarginBuffer") < xm && f("status") != RESOLVED {
                let now = pays(&self.w, m);
                if now < pay.min(f("totalPosPnl")) { wrong.push(("GAINS LOSE THEIR BACKING", format!("market {j}: could pay {pay} of {}, now {now}", f("totalPosPnl")))); }
            }
            for (k, t) in wrong { self.note(k, t); }
        } }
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
            1 => vec![wr(c), sw(e), rd(q.m), rd(q.claim), rd(q.quote), rd(TOKEN_PROGRAM_ID)],
            5 => vec![rd(c), wr(q.m), rd(q.claim), rd(dx.dex), rd(w.mint), wr(dx.vault), wr(q.quote), rd(TOKEN_PROGRAM_ID), rd(w.core)],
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
        if r.below(4) == 0 {
            // what the market has accrued goes to the vault of this reward, whoever asks
            let (m, q) = (self.ds[d].rew.m, self.ds[d].rew.quote);
            let (due, had) = (self.w.of_market(m, "rewardAccrued"), coins(&self.w, q));
            let ix = self.rew_ix(d, 5, 0, 0, 0);
            let done = self.act(r, honest_only, vec![ix], &[]);
            if done.is_ok() && self.swapped.is_none() && coins(&self.w, q) - had != due { self.note("COLLECT", format!("{} of {due}", coins(&self.w, q) - had)); }
            return Some((format!("reward{d} collect {due}"), done));
        }
        if !active && (k < 5 || n == 0) {
            let key = blank(&mut self.w, self.rw, EPOCH_SIZE);
            self.ds[d].rew.epochs.push(key.insecure_clone());
            let ix = self.rew_ix(d, 1, n, 0, 0);
            let m = self.ds[d].rew.m;
            let (gone, accrued, gains) = (self.w.of_market(m, "status") == RESOLVED, self.w.of_market(m, "rewardAccrued"), self.w.of_market(m, "totalPosPnl"));
            let free = coins(&self.w, self.ds[d].rew.quote).saturating_sub(word(&self.w, self.ds[d].rew.cfg.pubkey(), 312));
            let batch = word(&self.w, self.ds[d].rew.cfg.pubkey(), 272);
            let done = self.act(r, honest_only, vec![ix], &[key.insecure_clone()]);
            if done.is_err() && self.swapped.is_none() && gone && gains > 0 && free > 0 { self.tally.entry(format!("pot waits for an unclaimed gain (499), batch {batch}")).or_default().1 += 1; }
            if done.is_ok() && self.swapped.is_none() {
                let (pot, reserve, rate) = (word(&self.w, key.pubkey(), 48), word(&self.w, key.pubkey(), 56), word(&self.w, self.ds[d].rew.cfg.pubkey(), 280));
                if pot != free { self.note("POT", format!("{pot} of {free}")); }
                if (reserve as u128) * 1_000_000 < pot as u128 * rate as u128 {
                    self.tally.entry("small last pot".into()).or_default().0 += 1;
                    if !gone || accrued > 0 { self.note("NO RESERVE", format!("pot {pot}, resolved {gone}, accrued {accrued}")); }
                    else if gains > 0 { self.tally.entry("small last pot, a gain unclaimed (499)".into()).or_default().0 += 1; { self.note("NO RESERVE, A GAIN LEFT", format!("pot {pot}")); } }
                }
            }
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
            self.claimed = mul(pot, amount, bids) as i128;
            if self.swapped.is_none() || !alive(&self.w, key, b"BIDR") { self.ds[d].rew.bids[at].open = false; }
            // an altered call can have paid another bid of the same bidder
            let gone: Vec<usize> = (0..self.ds[d].rew.bids.len()).filter(|i| !alive(&self.w, self.ds[d].rew.bids[*i].key.pubkey(), b"BIDR")).collect();
            for i in gone { self.ds[d].rew.bids[i].open = false; }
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
        Instruction { program_id: g.gov, data: vec![4], accounts: vec![wr(prop), wr(m.escrow.pubkey()), wr(record), sw(m.kp.pubkey()), rd(SYSTEM_PROGRAM_ID), rd(g.realm)] }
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
            let done = self.act(r, false, vec![ix], &[]);
            if done.is_ok() && self.swapped.is_none() && passed == 1 {
                let starts = if kind == 2 { word(&self.w, cfg, 176) } else { word(&self.w, tkey, 120) };
                let (at, now, period) = (self.g.genesis + starts * self.g.len, get_slot(&self.w.svm), word(&self.w, self.g.realm, 40));
                if at <= now + 2 * period { self.note("CHANGE TOO EARLY", format!("#{last} applied at {now} starts at {at}, period {period}")); }
                let at_edge = (now - self.g.genesis) % self.g.len == self.g.len - 1;
                self.tally.entry(format!("change waits, last slot of an epoch {at_edge}")).or_default().0 += 1;
            }
            Some((format!("apply#{last} kind {kind} state {passed} value {}", self.g.props[last].val), done))
        }
    }

    /// Somebody counts their points now, or asks for all shares first and counts in the same slot. Then all is put back.
    fn ask_then_count(&mut self, r: &mut Rng) {
        let (inc, cfg, t) = (self.g.inc, self.g.cfg, r.below(self.g.targets.len() as u64) as usize);
        let ((d, p), target) = (self.g.targets[t], self.target_key(t));
        let pool = pool_of(inc, target, (get_slot(&self.w.svm) - self.g.genesis) / self.g.len);
        let i = r.below(3) as usize;
        let receipt = self.ds[d].pools[p].receipts[i].pubkey();
        let chk = checkpoint_of(inc, cfg, receipt);
        let (q, held) = (self.real(d, p, i), word(&self.w, receipt, 8));
        if q != p || held == 0 || word(&self.w, receipt, 88) > 0 || self.ds[d].pools[p].wait == 0 || !alive(&self.w, pool, b"INCP") || !alive(&self.w, chk, b"INCK") { return; }
        let kp = self.men[i].kp.insecure_clone();
        let keys = [receipt, self.ds[d].pools[p].key, pool, chk, target, cfg, kp.pubkey()];
        let saved: Vec<_> = keys.iter().map(|k| (*k, self.w.svm.get_account(k))).collect();
        let mut points = vec![];
        for ask in [false, true] {
            let done = !ask || { let ix = self.pool_ix(d, p, i, 4, &[held]); self.send(vec![ix], &[kp.insecure_clone()]).is_ok() };
            let ix = ix_submit(inc, cfg, target, pool, chk, receipt, kp.pubkey(), true);
            if done && self.send(vec![ix], &[kp.insecure_clone()]).is_ok() { points.push(word(&self.w, chk, 152)); }
            for (k, a) in saved.clone() { if let Some(a) = a { self.w.svm.set_account(k, a).unwrap(); } }
        }
        let t = self.tally.entry("counts points with and without asking first".into()).or_default();
        if points.len() == 2 { t.0 += 1 } else { t.1 += 1 }
        if points.len() == 2 && points[1] + 2 < points[0] { self.note("POINTS LOST BY ASKING", format!("{} without, {} with a request of all {held} shares", points[0], points[1])); }
    }

    fn score_step(&mut self, r: &mut Rng) -> Option<(String, Sent)> {
        if r.below(8) == 0 { self.ask_then_count(r); return None; }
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

/// What a market can pay toward the gains it owes (`funds` on the Positions page).
fn pays(w: &World, m: Address) -> u64 {
    let f = |n: &str| w.of_market(m, n) as u128;
    let (xm, lent) = (f("crossMarginBuffer"), f("crossMarginLent"));
    (f("realizedPool") + xm.min(((xm + lent) * f("maxFrontBps") / 10_000).saturating_sub(lent))) as u64
}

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
            let said = self.w.send(ix, &[]);
            if step >= env("LOUD", 1 << 40) && step < env("LOUD", 1 << 40) + 8 {
                let (o, ms) = (self.owner(i), self.w.markets_of(pfl));
                let now: Vec<String> = ms.iter().map(|k| format!("{}: oi {}/{} raw {}/{} bk {} last {} now {} lock {} mm {} gain {}", self.w.markets.iter().position(|x| x == k).unwrap(),
                    self.w.of_market(*k, "oiLong"), self.w.of_market(*k, "oiShort"), self.w.of_market(*k, "rawBasisLong"), self.w.of_market(*k, "rawBasisShort"), self.w.of_market(*k, "bankruptcyBuffer"),
                    self.w.of_market(*k, "lastOracleSlot"), get_slot(&self.w.svm), self.w.of_position(o, *k, "lockedMm"), self.w.of_position(o, *k, "cachedMm"), self.w.of_position(o, *k, "posPnl"))).collect();
                println!("KEEP {step} op {op} trader {i} -> {said:?} free {} | {}", self.w.of_portfolio(pfl, "capital"), now.join(" | "));
            }
            if said.is_ok() && op == 12 { if !closed.contains(&pfl) { closed.push(pfl); } }
        } }
        closed
    }

    /// The condition of the Takeover page for the position of `i` in `m`, after a refresh. None: no refresh, no position.
    fn can_be_taken(&mut self, i: usize, m: Address) -> Option<bool> {
        let pfl = self.owner(i).pfl;
        self.w.position(pfl, m)?;
        let keys: Vec<Address> = self.w.markets.iter().copied().chain([pfl]).collect();
        let saved: Vec<_> = keys.iter().map(|k| (*k, self.w.svm.get_account(k))).collect();
        let done = self.send(vec![self.w.whole_portfolio_ix(vec![10], pfl)], &[]);
        let (w, o) = (&self.w, self.owner(i));
        let now = get_slot(&w.svm);
        let all: u64 = w.of_portfolio(pfl, "capital") + w.of_portfolio(pfl, "totalLockedMm") + w.markets_of(pfl).iter()
            .filter(|k| w.of_market(**k, "status") == ACTIVE && now.saturating_sub(w.of_market(**k, "lastOracleSlot")) <= w.of_market(**k, "maxStaleness"))
            .map(|k| w.of_position(o, *k, "posPnl")).sum::<u64>();
        let may = w.position(pfl, m).is_some().then(|| {
            let (lock, mm) = (w.of_position(o, m, "lockedMm"), w.of_position(o, m, "cachedMm"));
            lock < mm && (all < w.of_portfolio(pfl, "totalMm") || w.of_portfolio(pfl, "capital") + lock + w.of_position(o, m, "posPnl") < mm * 3 / 5) });
        for (k, x) in saved { if let Some(x) = x { self.w.svm.set_account(k, x).unwrap(); } }
        done.ok().and(may)
    }

    /// What closing the broken trader `a` would take out of the bankruptcy buffer of `m`, had it enough. Nothing is kept.
    fn loss_of(&mut self, m: Address, a: usize) -> Option<u64> {
        let pfl = self.owner(a).pfl;
        let keys: Vec<Address> = self.w.markets.iter().chain(self.w.portfolios.iter()).copied().chain([self.w.vault]).collect();
        let saved: Vec<_> = keys.iter().map(|k| (*k, self.w.svm.get_account(k))).collect();
        self.w.donate(DEPOSIT_BANKRUPTCY_BUFFER, m, 1 << 50);
        let has = self.w.of_market(m, "bankruptcyBuffer");
        let _ = self.send(vec![self.w.whole_portfolio_ix(vec![10], pfl)], &[]);
        let done = self.send(vec![self.w.whole_portfolio_ix(vec![12], pfl)], &[]);
        let left = self.w.of_market(m, "bankruptcyBuffer");
        for (k, x) in saved { if let Some(x) = x { self.w.svm.set_account(k, x).unwrap(); } }
        done.ok().map(|_| has.saturating_sub(left))
    }

    fn core_step(&mut self, r: &mut Rng, d: usize, step: u64) -> Option<Step> {
        let n = self.ds[d].men.len() as u64;
        let markets = self.w.markets.clone();
        let mut m = r.one(&markets);
        let own = self.ds[d].own;
        let (mut a, b) = (r.below(n) as usize, r.below(n) as usize);
        let honest: Vec<bool> = self.ds[d].men.iter().map(|m| m.honest).collect();
        let plain = |g: &Game, i: usize| g.ds[d].men[i].kind == Kind::Plain || !honest[i];
        let whale = (env("WHALE", 1) == 1 && !self.keeper && self.seed % 3 == 0).then(|| (self.seed / 3 % n) as usize);
        let was: Vec<bool> = markets.iter().map(|m| self.w.of_market(*m, "status") == ACTIVE).collect();
        let mut s = Step { what: String::new(), done: Ok((0, 0)), d, kind: "", touched: vec![], steps: vec![], loss_ok: vec![0; n as usize], gain_ok: 0, ended: false };
        let mut k = r.below(120); let _ = step;
        if self.w.of_market(m, "status") != ACTIVE && r.below(2) == 0 { k = r.one(&[55, 59, 89, 90, 91, 94, 96, 97]); }
        let books = env("BOOKS", 0) == 1 && d == 0 && r.below(3) != 0;
        if books { k = r.one(&[18, 18, 18, 18, 97, 97, 40]); }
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
        let segment = if whale.is_some() { [0, 1, 3, 4][Rng::new(self.seed, 1_000_000 + step / 600).below(4) as usize] } else { Rng::new(self.seed, 1_000_000 + step / 150).below(6) };
        let mut full = false;
        if let Some(w) = whale {
            if let Some((_, x)) = self.next.filter(|x| x.0 == d) { self.next = None; a = x; k = 59; }
            else if take { take = false; k = 59; }
            else if !weak.is_empty() && r.below(3) == 0 {
                // somebody fills the buffer up to a little more than the loss that is coming
                let x = r.one(&weak);
                let held = self.w.markets_of(self.owner(x).pfl);
                if !held.is_empty() {
                    let m = r.one(&held);
                    if let Some(loss) = self.loss_of(m, x) {
                        let has = self.w.of_market(m, "bankruptcyBuffer");
                        if loss < has { if r.below(2) == 0 { self.next = Some((d, x)); } else { k = 40; } }
                        else if loss > 0 {
                            self.next = Some((d, x));
                            let gift = loss - has + 1 + crumb(r);
                            self.w.donate(DEPOSIT_BANKRUPTCY_BUFFER, m, gift);
                            self.tally.entry("buffer filled up to the loss".into()).or_default().0 += 1;
                            (s.kind, s.what) = ("donate", format!("donate op{DEPOSIT_BANKRUPTCY_BUFFER} {gift}"));
                            return Some(s);
                        }
                    }
                }
            }
            else { match r.below(6) { 0 | 1 if plain(self, w) => { k = 0; full = true; } 2 => k = 40, _ => {} } }
        } // up, down, still, jumps up, jumps down, stop
        match k {
            0..=17 => {
                let can: Vec<usize> = (0..n as usize).filter(|i| plain(self, *i)).collect();
                let (mut a, mut b) = (r.one(&can), r.one(&can));
                if let (true, Some(w)) = (full, whale) { m = markets[0]; let other = if a == w { b } else { a }; (a, b) = if matches!(segment, 1 | 4) { (w, other) } else { (other, w) }; }
                if a == b { return None; }
                if Some(m) == own && (honest[a] || honest[b]) { m = markets[0]; }
                let mark = self.w.of_market(m, "markPrice");
                let price = if !honest[a] && !honest[b] && r.below(2) == 0 { mark * (9_000 + r.below(2_000)) / 10_000 } else { 0 };
                let free = [a, b].map(|i| self.w.of_portfolio(self.owner(i).pfl, "capital")).into_iter().min().unwrap();
                let im = self.w.of_market(m, "imBps");
                let most = (free as u128 * 10_000 / im as u128 * U as u128 / mark as u128) as u64;
                let size = if whale.is_some() && !full { 1 + crumb(r) } else if r.below(3) == 0 { r.size() } else { mul(most, 50 + r.below(50), 100) }.max(1);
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
                let b = if books { makers.iter().copied().find(|i| self.ds[d].men[*i].kind == Kind::Book).unwrap_or(makers[0]) } else { r.one(&makers) };
                if Some(m) == own && (honest[a] || honest[b]) { m = markets[0]; }
                let mark = self.w.of_market(m, "markPrice");
                let kind = self.ds[d].men[b].kind;
                let (mut buys, mut from) = (r.below(2) == 0, m);
                if books { let v: Vec<Ord8> = self.ds[d].orders.iter().flatten().copied().collect(); if !v.is_empty() { let o = r.one(&v); (buys, from) = (!o.buys, o.m); } }
                m = from;
                let mark = self.w.of_market(m, "markPrice");
                let gap = mark * (if honest[a] { 40 + r.below(260) } else { r.below(490) }) / 10_000;
                let limit = if buys { mark + gap } else { (mark - gap).max(1) };
                let free = [a, b].map(|i| self.w.of_portfolio(self.owner(i).pfl, "capital")).into_iter().min().unwrap();
                let size = if whale.is_some() { 1 + crumb(r) } else if r.below(2) == 0 { r.size() } else { (free as u128 * U as u128 * (1 + r.below(9)) as u128 / mark as u128) as u64 }.max(1);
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
                let placed = self.ds[d].orders;
                let book = (kind == Kind::Book).then(|| self.w.data(context));
                s.done = self.act(r, honest[a], ixs, &who);
                if s.done.is_ok() && self.swapped.is_none() { if let Some(was) = &book { let had: Vec<i128> = had.iter().map(|h| h[1]).collect(); self.check_book(d, b, was, &asks, &had); } } else if let (true, Some(was)) = (s.done.is_ok(), &book) { self.follow_book(d, b, was); }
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
                    let resting = placed.iter().flatten().filter(|o| o.m == q.mkt && o.buys != q.buys)
                        .map(|o| if o.buys { o.worst(p as u64) as i128 - p } else { p - o.worst(p as u64) as i128 }).max().unwrap_or(0).max(0) * moved / U as i128;
                    s.loss_ok[b] += fee + if kind == Kind::Book { resting + 2 } else { 0 };
                    if !honest[a] && honest[b] && kind == Kind::Book { s.gain_ok += resting + 2; }
                }
                if kind == Kind::Book && self.swapped.is_some() {
                    let most = asks.iter().map(|q| q.units).max().unwrap() as i128;
                    let far = placed.iter().flatten().map(|o| { let p = self.w.of_market(o.m, "markPrice"); (p as i128 - o.worst(p) as i128).abs() }).max().unwrap_or(0) * most / U as i128 + 2;
                    s.loss_ok[b] += far; s.gain_ok += far;
                }
                (s.kind, s.what) = ("fill", format!("fill {a} asks {b} ({kind:?} {says}) {}{}", if buys { "buys " } else { "sells " }, asks.iter().map(|q| format!("{} limit {} ", q.units, q.limit)).collect::<String>()));
            }
            34..=54 | 110..=119 => {
                let slots = if r.below(8) == 0 { 5 + r.below(30) } else { 1 + r.below(3) };
                self.wait(slots);
                (s.kind, s.what) = ("price", format!("{slots} slots, no price"));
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
                    let f = *self.ds[d].feeds.iter().find(|f| f.m == m).unwrap();
                    let stopped = segment == 5 || Some(m) != own && r.below(12) == 0;
                    if stopped && f.kind == 0 { continue; }
                    if !stopped { f.publish(&mut self.w, new); }
                    let was = self.w.svm.get_account(&m).unwrap();
                    let done = f.crank(&mut self.w, new);
                    let now = self.w.svm.get_account(&m).unwrap();
                    let new = self.w.of_market(m, "markPrice");
                    self.w.svm.set_account(m, was).unwrap();
                    let long = long_step(&self.w, m, new);
                    self.w.svm.set_account(m, now).unwrap();
                    let t = self.tally.entry(format!("  oracle {} {}", f.kind, if stopped { "without news" } else { "with news" })).or_default();
                    if done.is_ok() { t.0 += 1; } else { t.1 += 1; }
                    if f.kind > 0 {
                        let k = format!("  format {} {}{}: price {}", f.fmt, if f.two { "with quote " } else { "" }, f.kind, if done.is_ok() { "taken" } else { "refused" });
                        self.tally.entry(k).or_default().0 += 1;
                        if f.quote_down(&self.w) { self.tally.entry(format!("  quote feed down: {}", if done.is_ok() { "price taken" } else { "refused" })).or_default().0 += 1; }
                    }
                    if f.kind > 0 && done.is_ok() {
                        // with news the oracle had something fresh; without, an adapter may only use what is not too old
                        let drift = f.kind == 3 && f.old(&self.w, f.feed, f.fmt);
                        if f.kind != 3 && f.old(&self.w, f.feed, f.fmt) { self.note("FSTALE", format!("fmt {} kind {} age {} took a price older than that", f.fmt, f.kind, f.age)); }
                        if f.two && f.old(&self.w, f.qfeed, f.qfmt) { self.note("FQSTALE", format!("qfmt {} age {} took a price with the quote too old", f.qfmt, f.age)); }
                        let last = LAST.with(|l| l.borrow().get(&f.feed).map(|x| x.0)).unwrap();
                        if f.kind != 2 && !drift && (new < old.min(last) || new > old.max(last)) { self.note("FBOUND", format!("fmt {} kind {} mark {old}->{new}, the feed says {last}", f.fmt, f.kind)); }
                        if drift { self.tally.entry(format!("  format {} drift with the feed down", f.fmt)).or_default().0 += 1; }
                    }
                    if done.is_ok() && Some(m) != own { for o in self.ds[d].orders.iter_mut().flatten().filter(|o| o.m == m) { o.best = if o.buys { o.best.min(new) } else { o.best.max(new) }; } }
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
                let may: Vec<(Address, Option<bool>)> = (0..n as usize).map(|i| (self.owner(i).pfl, self.can_be_taken(i, m))).collect();
                s.done = self.act(r, honest[b], ixs, &who);
                if s.done.is_ok() {
                    let victim = if self.swapped.is_some() { self.other } else { None }.or(Some(self.owner(a).pfl));
                    if let Some((_, Some(x))) = may.iter().find(|x| Some(x.0) == victim) {
                        self.tally.entry("takeovers looked at".into()).or_default().0 += 1;
                        if !x { self.note("TAKEN THOUGH COVERED", format!("{victim:?} by {b} in {m}")); }
                    }
                }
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
                match r.below(5) {
                    0 => {}
                    1 => { self.wait(MAX_STALENESS + 1 + r.below(20)); (s.kind, s.what) = ("silence", "silence".into()); return Some(s); }
                    _ => { self.leave(r, d); return None; }
                }
                if self.w.of_market(m, "status") != ACTIVE { return None; }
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
                let (program, context, who) = { let x = &self.ds[d].men[b].a; (x.program, x.context, x.owner.kp.insecure_clone()) };
                if let (Some(o), true) = (self.ds[d].orders[place], r.below(4) == 0) {
                    if o.kind == 3 && r.below(3) != 0 {
                        let ix = Instruction { program_id: program, accounts: vec![wr(context), rd(o.m)], data: vec![5, place as u8] };
                        s.done = self.send(vec![ix], &[]);
                        (s.kind, s.what) = ("order", format!("follow {place}"));
                        return Some(s);
                    }
                    let ix = Instruction { program_id: program, accounts: vec![wr(context), sg(who.pubkey())], data: vec![3, place as u8] };
                    s.done = self.send(vec![ix], &[who]);
                    if s.done.is_ok() { if let Some(j) = o.link { if let Some(x) = &mut self.ds[d].orders[j] { x.link = None; } } self.ds[d].orders[place] = None; }
                    (s.kind, s.what) = ("order", format!("cancel {place}"));
                    return Some(s);
                }
                let (m, buys) = (if Some(m) == own { markets[0] } else { m }, r.below(2) == 0);
                let mark = self.w.of_market(m, "markPrice");
                let gap = mark * (5 + r.below(150)) / 10_000;
                let kind = r.one(&[0u8, 0, 0, 1, 2, 3, 4]);
                let (lo, hi) = (mark - gap, mark + gap);
                let limit = if kind == 0 { if buys { lo } else { hi } } else { r.one(&[0, 0, lo, hi]) };
                let units = r.size();
                let trigger = match kind { 1 | 2 => r.one(&[lo, hi, mark]), 3 => mark, 4 => 1 + r.below(units), _ => 0 };
                let param = match kind { 1 | 2 => r.one(&[0u64, 30, 1_000, 10_000]), 3 => r.one(&[1u64, 50, 200]), 4 => r.one(&[0u64, 1, 5, 30]), _ => 0 };
                let expiry = if r.below(2) == 0 { 0 } else { Feed::clock(&mut self.w) as u64 + r.below(20) };
                let flags = r.one(&[0u8, 0, 0, 1, 2, 4, 4, 8]);
                let link = (0..8).find(|j| *j != place && r.below(2) == 0 && self.ds[d].orders[*j].is_some_and(|o| o.m == m && (o.link.is_none() || o.link == Some(place))) && self.w.data(context)[256 + 80 * j] == 1);
                let mut data = vec![1, place as u8, kind, buys as u8, flags, link.map_or(0xFF, |j| j as u8)];
                for v in [self.w.of_market(m, "marketId"), limit, trigger, units, expiry, param] { data.extend(v.to_le_bytes()); }
                let ix = Instruction { program_id: program, accounts: vec![wr(context), sg(who.pubkey())], data };
                s.done = self.send(vec![ix], &[who]);
                if s.done.is_ok() {
                    if let Some(j) = self.ds[d].orders[place].and_then(|o| o.link) { if let Some(x) = &mut self.ds[d].orders[j] { x.link = None; } }
                    if let Some(j) = link { if let Some(x) = &mut self.ds[d].orders[j] { x.link = Some(place); } }
                    self.ds[d].orders[place] = Some(Ord8 { m, buys, kind, flags, limit, trigger, param, qty: units, expiry, link, filled: 0, last: 0, best: mark });
                }
                (s.kind, s.what) = ("order", format!("order {place} kind {kind} {} {units} limit {limit} trigger {trigger} param {param} expiry {expiry} flags {flags} link {link:?} mark {mark}", if buys { "buy" } else { "sell" }));
            }
            _ => {
                if k != 99 || env("GIFTS", 1) == 0 { return None; }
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

    /// Somebody without a position takes everything out and closes the account in one transaction, and a stranger has
    /// sent it one unit just before. Either way to ask may do: the amount that was seen, or all. Then all is put back.
    fn leave(&mut self, r: &mut Rng, d: usize) {
        let n = self.ds[d].men.len();
        let can: Vec<usize> = (0..n).filter(|i| self.ds[d].men[*i].honest && self.w.svm.get_account(&self.owner(*i).pfl).is_some_and(|a| !a.data.is_empty())
            && self.w.markets_of(self.owner(*i).pfl).is_empty() && self.w.of_portfolio(self.owner(*i).pfl, "capital") > 0).collect();
        let Some(b) = (0..n).find(|i| !self.ds[d].men[*i].honest && token_amount(&self.w.svm, &self.owner(*i).tok) > 0) else { return };
        if can.is_empty() { return; }
        let a = r.one(&can);
        let (pfl, me, tok, theirs, you) = (self.owner(a).pfl, self.kp(a), self.owner(a).tok, self.owner(b).tok, self.kp(b));
        let x = self.w.of_portfolio(pfl, "capital");
        let keys = [pfl, me.pubkey(), you.pubkey(), tok, theirs, self.w.vault, self.w.dex];
        let saved: Vec<_> = keys.iter().map(|k| (*k, self.w.svm.get_account(k))).collect();
        for gift in [false, true] {
            if gift { let ix = self.w.pay_ix(DEPOSIT, pfl, you.pubkey(), theirs, 1); if self.send(vec![ix], &[you.insecure_clone()]).is_err() { break; } }
            let mut errors = vec![];
            for amount in [x, u64::MAX] {
                let ixs = vec![self.w.pay_ix(WITHDRAW, pfl, me.pubkey(), tok, amount), self.w.close_portfolio_ix(pfl, me.pubkey())];
                if let Err(e) = self.send(ixs, &[me.insecure_clone()]) { errors.push(e); } else { break; }
            }
            let t = self.tally.entry(format!("leaves in one transaction, a stranger's unit {gift}")).or_default();
            if errors.len() < 2 { t.0 += 1 } else { t.1 += 1; self.note("CANNOT LEAVE", format!("{a} with {x}, a stranger's unit {gift}: {errors:?}")); }
            for (k, a) in saved.clone() { if let Some(a) = a { self.w.svm.set_account(k, a).unwrap(); } }
        }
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
            if vault < money + pots || surplus(&mut self.spare, self.swapped.is_some(), format!("dex {d}"), vault - (money + pots)) { out.push(("VAULT", format!("dex {d}: {vault} in the vault, {} in the books", money + pots))); }
            for m in &x.markets { if mark(*m, "status") == ACTIVE && mark(*m, "oiLong") != mark(*m, "oiShort") { out.push(("SIDES", format!("dex {d}: longs are not shorts"))); } }
            let c = x.rew.cfg.pubkey();
            let owed = word(w, c, 296) + word(w, c, 312);
            let has = coins(w, x.rew.quote);
            if has < owed { out.push(("REWARD", format!("dex {d}: {has} in the quote vault, {owed} owed"))); }
            let bids = if word(w, c, 296) > 0 { x.rew.epochs.last().map_or(0, |e| word(w, e.pubkey(), 64)) } else { 0 };
            let has = coins(w, x.rew.escrow);
            if has < bids || surplus(&mut self.spare, self.swapped.is_some(), format!("bids {d}"), has - bids) { out.push(("ESCROW", format!("dex {d}: {has} in the escrow, {bids} bid"))); }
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
        if has < locked || surplus(&mut self.spare, self.swapped.is_some(), "votes".into(), has - locked) { out.push(("VOTE VAULT", format!("{has} coins in the vault, {locked} in the escrows"))); }
        for (i, p) in g.props.iter().enumerate() {
            let passed = w.svm.get_account(&p.key).filter(|a| a.data.len() == 144).map_or(0, |a| a.data[4]);
            let (end, yes) = (word(w, p.key, 120), word(w, p.key, 136));
            if get_slot(&w.svm) < end && yes > locked { out.push(("YES ABOVE LOCKED", format!("#{i}: {yes} yes, {locked} locked"))); }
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
        let burned: u64 = if self.coin_rewards { self.ds[0].rew.epochs.iter().filter(|k| w.data(k.pubkey())[4] == 1).map(|k| word(w, k.pubkey(), 64)).sum() } else { 0 };
        if burned > 0 && !self.burns { self.burns = true; self.tally.entry("vote coins burned by the auction".into()).or_default().0 += 1; }
        let (w, g) = (&self.w, &self.g);
        if supply != g.supply + minted - burned { out.push(("SUPPLY", format!("{supply} coins, not {} + {minted} - {burned}", g.supply))); }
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
        let raws: Vec<i128> = (0..n).map(|i| { let x = self.w.markets_of(self.owner(i).pfl).iter().map(|k| self.w.of_position(self.owner(i), *k, "rawBasis") as i128).max().unwrap_or(0);
            x.max(self.raws.insert((d, i), x).unwrap_or(0)) }).collect();
        let tol: Vec<i128> = (0..n).map(|i| TOL + if env("PENNY", 0) == 1 { (had[i].iter().map(|c| c.abs()).max().unwrap_or(0) / 2_500_000_000).max(raws[i] / 5_000_000_000) } else { 0 }).collect();
        let any = s.ended || bad.iter().chain(&now_bad).any(|b| *b);
        let mut expected = vec![0i128; n];
        for (m, step) in &s.steps { let j = self.w.markets.iter().position(|k| k == m).unwrap(); for i in 0..n { expected[i] += had[i][j] * step / (U as i128 * KS); } }
        let hit: Vec<bool> = (0..n).map(|i| s.touched.contains(&self.owner(i).pfl) || matches!(s.kind, "close12" | "takeover") && self.swapped.is_some() && self.other == Some(self.owner(i).pfl)).collect();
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
            if x < -tol[i] - s.loss_ok[i] && !(cut && s.kind == "resolve") { self.note(if any { "HONEST LOSES, SOMEBODY BROKE" } else { "HONEST LOSES" }, format!("{i} loses {} (agreed {})", -x, s.loss_ok[i])); }
        }
        // funding and price, both ways: everybody whom nobody touched has what the model says
        if s.kind == "price" && env("ONESIDED", 0) == 0 { for i in (0..n).filter(|i| !hit[*i] && !bad[*i] && !now_bad[*i]) {
            let x = new[i] - old[i] - expected[i];
            if x.abs() > tol[i] { self.note("PRICE STEP OFF", format!("{i} has {x} more than the model says")); }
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
        let fell_by = self.quote[d] - coins(&self.w, self.ds[d].rew.quote) as i128;
        if fell_by > self.claimed && self.swapped.is_none() { self.note("FEE VAULT FALLS", format!("{fell_by}, claimed {}", self.claimed)); }
        self.claimed = 0;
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
        let wide = tol.iter().sum::<i128>() - TOL * n as i128;
        if x > TOL + wide + fee + s.gain_ok { self.note(if any { "STRANGERS WIN, SOMEBODY BROKE" } else { "STRANGERS WIN" }, format!("{x} (agreed {})", fee + s.gain_ok)); }
        let all = (0..n).map(|i| new[i] - old[i] - expected[i]).sum::<i128>() - gone;
        if all > TOL + wide + fee + left_all { self.note("ALL WIN", format!("{all}")); }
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

    /// One more price under a cent for the market of `f`, while the others keep theirs and a keeper settles. A step like
    /// every other one: the judge looks at it.
    fn fall(&mut self, f: Feed, slots: u64) {
        let n = self.ds[0].men.len();
        let had: Vec<Vec<i128>> = self.ds[0].men.iter().map(|m| self.w.markets.iter().map(|k| contracts(&self.w, &m.a.owner, *k)).collect()).collect();
        let before = self.shares();
        let active = |g: &Game| g.w.markets.iter().map(|m| g.w.of_market(*m, "status") == ACTIVE).collect::<Vec<_>>();
        let was = active(self);
        let mut s = Step { what: "the fall".into(), done: Ok((0, 0)), d: 0, kind: "price", touched: vec![], steps: vec![], loss_ok: vec![0; n], gain_ok: 0, ended: false };
        self.swapped = None;
        self.wait(slots);
        for o in self.ds[0].feeds.clone() {
            if self.w.of_market(o.m, "status") != ACTIVE { continue; }
            let p = if o.m == f.m { 5_000 } else { self.w.of_market(o.m, "markPrice") };
            o.publish(&mut self.w, p);
            let old = self.w.svm.get_account(&o.m).unwrap();
            let done = o.crank(&mut self.w, p);
            let now = self.w.svm.get_account(&o.m).unwrap();
            let new = self.w.of_market(o.m, "markPrice");
            self.w.svm.set_account(o.m, old).unwrap();
            let long = long_step(&self.w, o.m, new);
            self.w.svm.set_account(o.m, now).unwrap();
            if done.is_ok() { s.steps.push((o.m, long)); }
        }
        s.touched = self.keep(u64::MAX);
        s.ended = was.iter().zip(active(self)).any(|(a, b)| *a && !b);
        self.judge(&s, &had, &before);
    }

    /// The keeper settles, and what nobody and no buffer pays of a broke person's debt is booked.
    fn keep_booked(&mut self) {
        let d = self.cur;
        let look = |g: &mut Game| { let (v, bad, _) = g.measure(); (v, bad, g.w.markets.iter().map(|m| g.w.of_market(*m, "bankruptcyBuffer") as i128).sum::<i128>()) };
        let (was, broke, buffer) = look(self);
        self.keep(u64::MAX);
        if !broke.contains(&true) { return; }
        let (now, _, rest) = look(self);
        // Cross margin covers free money only (Headline page): a broke person keeps what is locked or unpaid in another market.
        // So the debt is what a closing took off their shoulders, not what they lack over all markets together.
        let forgiven: i128 = (0..was.len()).filter(|i| broke[*i]).map(|i| (now[i] - was[i]).max(0)).sum();
        let unpaid = (forgiven - (buffer - rest).max(0)).max(0);
        if unpaid > 0 { self.debts[d] += unpaid; self.tally.entry("end: a debt that nobody pays".into()).or_default().0 += 1; }
    }

    fn end(&mut self) {
        // first only one market dies, while the others go on
        if env("HALF", 1) == 1 && self.ds[0].markets.len() > 1 {
            self.enter(0);
            let dead = self.ds[0].markets[(self.seed % self.ds[0].markets.len() as u64) as usize];
            let keep = |g: &mut Game| for f in g.ds[0].feeds.clone() { if f.m != dead && g.w.of_market(f.m, "status") == ACTIVE { let p = g.w.of_market(f.m, "markPrice"); f.publish(&mut g.w, p); let _ = f.crank(&mut g.w, p); } };
            for _ in 0..(240 + MAX_STALENESS + 10) / 5 { self.wait(5); keep(self); }
            let was = self.w.of_market(dead, "status");
            let ix = self.w.market_ix(START_WIND_DOWN, dead);
            let done = self.w.send(ix, &[]);
            if was == ACTIVE { if let Err(e) = done { self.note("HALF", format!("no wind-down: {e}")); } }
            if was != RESOLVED {
                for _ in 0..4 { self.keep_booked(); for i in 0..self.ds[0].men.len() { let ix = self.w.clear_ix(dead, self.owner(i).pfl); let _ = self.w.send(ix, &[]); } self.wait(1); keep(self); }
                let ix = self.w.market_ix(RESOLVE, dead);
                if let Err(e) = self.w.send(ix, &[]) {
                    let who: Vec<usize> = (0..self.ds[0].men.len()).filter(|i| self.w.position(self.owner(*i).pfl, dead).is_some() && self.w.of_position(self.owner(*i), dead, "side") != 0).collect();
                    let mut held = vec![];
                    for i in who { let ix = self.w.clear_ix(dead, self.owner(i).pfl); let x = self.w.send(ix, &[]); held.push(format!("{i}: {x:?}")); }
                    self.note("HALF", format!("not resolved: {e}, {held:?}"));
                }
            }
            if self.w.of_market(dead, "status") == RESOLVED && self.ds[0].rew.m == dead && self.w.of_market(dead, "totalPosPnl") > 0 {
                // somebody is in a hurry to buy the last fees while a gain is not claimed yet
                self.collect_all(0);
                let c = self.ds[0].rew.cfg.pubkey();
                if word(&self.w, c, 296) > 0 { let n = self.ds[0].rew.epochs.len(); self.wait(33); keep(self); let ix = self.rew_ix(0, 3, n - 1, 0, 0); let _ = self.w.send(ix, &[]); }
                let free = coins(&self.w, self.ds[0].rew.quote).saturating_sub(word(&self.w, c, 312));
                // as if the reward had been made with a smallest batch one unit above this pot
                let was = word(&self.w, c, 272);
                let more = if free > 0 && free % 4 != 0 { free as i64 + 1 - was as i64 } else { 0 };
                poke(&mut self.w, c, 272, more);
                let batch = word(&self.w, c, 272);
                let n = self.ds[0].rew.epochs.len();
                let key = blank(&mut self.w, self.rw, EPOCH_SIZE);
                self.ds[0].rew.epochs.push(key.insecure_clone());
                let ix = self.rew_ix(0, 1, n, 0, 0);
                let done = self.w.send(ix, &[&key]);
                let t = self.tally.entry(format!("sale while a gain is unclaimed, pot {}", if free == 0 { "empty" } else if free < batch { "small" } else { "a batch" })).or_default();
                if done.is_ok() { t.0 += 1 } else { t.1 += 1; self.ds[0].rew.epochs.pop(); }
                if done.is_ok() && word(&self.w, key.pubkey(), 56) == 0 { self.note("NO RESERVE, A GAIN LEFT", format!("pot {free}")); }
                poke(&mut self.w, c, 272, -more);
            }
            if self.w.of_market(dead, "status") == RESOLVED {
                for i in 0..self.ds[0].men.len() { let pfl = self.owner(i).pfl; if self.w.position(pfl, dead).is_some() { let ix = self.w.claim_ix(dead, pfl); if let Err(e) = self.w.send(ix, &[]) { self.note("HALF", format!("{i} cannot claim: {e}")); } } }
                self.tally.entry("one market ended, the others live".into()).or_default().0 += 1;
                let bad: Vec<bool> = { let (_, b, _) = self.measure(); b };
                // who is flat now gets everything out while the other markets go on
                for i in 0..self.ds[0].men.len() { let o = self.owner(i); let x = self.w.of_portfolio(o.pfl, "capital"); if bad[i] || x == 0 || !self.w.markets_of(o.pfl).is_empty() { continue; }
                    let (ix, kp) = (self.w.pay_ix(WITHDRAW, o.pfl, o.kp.pubkey(), o.tok, x), o.kp.insecure_clone());
                    match self.w.send(ix, &[&kp]) { Err(e) => self.note("HALF", format!("{i} is flat and cannot withdraw {x}: {e}")), Ok(_) => { self.tally.entry("flat people who left before the others".into()).or_default().0 += 1; } } }
            }
        }
        if env("PENNY", 0) == 1 {
            // the coin falls under a cent and trades on there; whoever likes goes on sending its price
            self.enter(0);
            let f = self.ds[0].feeds[0];
            for _ in 0..900 { if self.w.of_market(f.m, "markPrice") <= 10_000 || self.w.of_market(f.m, "status") != ACTIVE { break; } self.fall(f, 2); }
            for _ in 0..40 { self.fall(f, 5); }
            let legs = self.w.of_market(f.m, "activeLegs");
            let (was, ix) = (self.w.of_market(f.m, "status"), self.w.market_ix(START_WIND_DOWN, f.m));
            let done = self.w.send(ix, &[]);
            let t = self.tally.entry(format!("  under a cent: wind-down, positions open {}", legs > 0)).or_default();
            if done.is_ok() { t.0 += 1 } else { t.1 += 1 }
            if let (true, true, Err(e)) = (was == ACTIVE, legs > 0, done) { self.note("NOBODY CAN WIND IT DOWN", format!("mark {}, {legs} positions, 200 slots under a cent: {e}", self.w.of_market(f.m, "markPrice"))); }
        }
        // the feeds stop for good, and a stranger goes on cranking as long as the oracles let them
        let longest = self.ds.iter().flat_map(|x| &x.feeds).map(|f| f.drift + f.age).max().unwrap();
        for _ in 0..(longest + MAX_STALENESS + 10) / 5 { self.wait(5); for d in 0..2 { for f in self.ds[d].feeds.clone() { if f.kind > 0 { self.enter(d); let ok = f.crank(&mut self.w, 0).is_ok(); let t = self.tally.entry(format!("  end: crank {} of a dead feed", f.kind)).or_default(); if ok { t.0 += 1 } else { t.1 += 1 } } } } }
        for d in 0..2 { self.enter(d); let (v, b, _) = self.measure(); self.ds[d].worth = v; self.ds[d].bad = b; }
        self.wait(60);
        let broke = self.tally.contains_key("steps with somebody broke");
        for d in 0..2 {
            self.enter(d);
            let (due, _, _) = self.measure();
            let markets = self.w.markets.clone();
            // half of the games collect what is due before anybody starts a wind-down
            let first = env("ENDKEEP", self.seed % 2) == 1;
            if first { self.keep_booked(); }
            if env("TRACE", 0) == 1 { println!("END dex {d}, due {due:?}"); self.show(); }
            for m in &markets { let ix = self.w.market_ix(START_WIND_DOWN, *m); let _ = self.w.send(ix, &[]); }
            for _ in 0..3 {
                self.keep_booked();
                for m in &markets { for i in 0..self.ds[d].men.len() { let ix = self.w.clear_ix(*m, self.owner(i).pfl); let _ = self.w.send(ix, &[]); } }
            }
            self.wait(1);
            for (j, m) in markets.iter().enumerate() {
                let was = self.w.of_market(*m, "status");
                let ix = self.w.market_ix(RESOLVE, *m); let _ = self.w.send(ix, &[]);
                // plant 14 at the end: the market pays 1 % less than it says it can
                if env("END14", 0) == 1 && was != RESOLVED && self.w.of_market(*m, "status") == RESOLVED && self.w.of_market(*m, "resolvedNum") > 1_000_000 {
                    let by = self.w.of_market(*m, "resolvedNum") / 100; poke(&mut self.w, *m, 408, -(by as i64)); self.tally.entry("END14 PLANTED".into()).or_default().0 += 1; }
                if was != RESOLVED && self.w.of_market(*m, "status") == RESOLVED && env("RULE14", 1) == 1 {
                    let short = self.w.of_market(*m, "resolvedDen") as i128 - self.w.of_market(*m, "resolvedNum") as i128;
                    self.tally.entry("markets resolved at the end".into()).or_default().0 += 1;
                    if short > self.debts[d] + TOL { self.note("END CUT TOO DEEP", format!("dex {d}: short by {short}, unpaid debts {}", self.debts[d])); }
                }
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
            for (j, m) in markets.iter().enumerate() {
                let f = |n: &str| self.w.of_market(*m, n);
                if f("status") == RESOLVED && f("activeLegs") == 0 {
                    let left = (f("totalPosPnl"), f("realizedPool"));
                    self.tally.entry("ended and paid markets".into()).or_default().0 += 1;
                    if left != (0, 0) { self.note("ENDED, NOT EMPTY", format!("dex {d} market {j}: {left:?}")); }
                }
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
                    // shares that were worth nothing when the others asked, and are worth a unit now
                    if delay > 0 && word(&self.w, k, 88) < held { let ix = self.pool_ix(d, p, i, 4, &[held]); let _ = self.w.send(ix, &[&me]); self.wait(delay + 1); }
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
    let stop = env("STOP", 0) == 1;
    for step in 0..steps {
        if stop && !g.notes.is_empty() { return g; }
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
    if stop && !g.notes.is_empty() { return g; }
    g.end();
    if stop && !g.notes.is_empty() { return g; }
    if env("CLOSE", 1) == 1 { g.close_all(); }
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
    println!("TRANSACTIONS {}", SENT.load(std::sync::atomic::Ordering::Relaxed));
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
    for (kind, text) in play(seed, steps, Some(&keep)).notes { println!("ALARM {kind}: {text}"); }
}


/// One vote for a new target, with coins of which `lent` parts of 100 are borrowed for one voting period.
/// The voter owns 34 of 100. Says whether the 66 others could veto it, and what the voter was paid.
fn loan_story(lent: u64) -> (Result<(), String>, u64) {
    let mut g = (1..50).map(Game::new).find(|g| g.g.targets.len() > 2).unwrap();
    let part = g.g.supply / 100;
    // 0 is the voter, 1 the lender, 3 the others. Everybody holds their own coins, nothing is locked.
    for i in 0..5 {
        let x = word(&g.w, g.men[i].escrow.pubkey(), 72);
        let (ix, kp) = (g.unlock_ix(i, x), g.men[i].kp.insecure_clone());
        g.send(vec![ix], &[kp]).unwrap();
    }
    for (i, p) in [34, 33, 0, 33, 0].into_iter().enumerate() { let (k, has) = (g.men[i].coin, coins(&g.w, g.men[i].coin)); poke(&mut g.w, k, 64, (p * part) as i64 - has as i64); }
    let pay = |g: &mut Game, from: usize, to: usize, x: u64| {
        let ix = Instruction { program_id: TOKEN_PROGRAM_ID, data: [&[3u8][..], &x.to_le_bytes()].concat(),
            accounts: vec![wr(g.men[from].coin), wr(g.men[to].coin), sg(g.men[from].kp.pubkey())] };
        let kp = g.men[from].kp.insecure_clone(); g.send(vec![ix], &[kp]).unwrap(); };
    let lock = |g: &mut Game, i: usize| { let ix = g.lock_ix(i, coins(&g.w, g.men[i].coin)); let mut s = vec![g.men[i].kp.insecure_clone()];
        if !alive(&g.w, g.men[i].escrow.pubkey(), b"GVES") { s.push(g.men[i].escrow.insecure_clone()); } g.send(vec![ix], &s).unwrap(); };
    let propose = |g: &mut Game, kind: u64, val: u64, key: Address| {
        let prop = blank(&mut g.w, g.g.gov, 144);
        let data = [&[3u8, kind as u8, 1][..], &val.to_le_bytes(), key.as_ref(), g.bp.as_ref()].concat();
        let ix = Instruction { program_id: g.g.gov, data, accounts: vec![wr(g.g.realm), sw(prop.pubkey()), rd(g.g.coin)] };
        g.send(vec![ix], &[prop.insecure_clone()]).unwrap();
        g.g.props.push(Prop { key: prop.pubkey(), kind, honest: true, target: 2, val, honest_yes: 0, about: 0 });
        g.g.props.len() - 1 };
    let vote = |g: &mut Game, p: usize, i: usize| { let (ix, kp) = (g.vote_ix(p, i), g.men[i].kp.insecure_clone()); g.send(vec![ix], &[kp]).unwrap(); };
    let decide = |g: &mut Game, p: usize| { let ix = Instruction { program_id: g.g.gov, data: vec![5], accounts: vec![wr(g.g.props[p].key), rd(g.g.realm), rd(g.g.coin)] }; g.send(vec![ix], &[]).unwrap(); };
    let (gov, inc, cfg, payer) = (g.g.gov, g.g.inc, g.g.cfg, g.w.payer.pubkey());
    let (d, p) = g.g.targets[2];
    let (pool, target, period, len) = (g.ds[d].pools[p].key, g.target_key(2), word(&g.w, g.g.realm, 40), g.g.len);
    // the voter alone has a share in the pool that is to be a target
    g.enter(d);
    let ix = g.pool_ix(d, p, 0, 1, &[10 * U, 0]);
    let s = [g.men[0].kp.insecure_clone(), g.ds[d].pools[p].receipts[0].insecure_clone()];
    g.send(vec![ix], &s).unwrap();
    // the last slot of an epoch: loan, vote, decide, apply
    let left = len - 1 - (get_slot(&g.w.svm) - g.g.genesis) % len;
    if left > 0 { g.wait(left); }
    if lent > 0 { pay(&mut g, 1, 0, lent * part); }
    lock(&mut g, 0);
    let add = propose(&mut g, 0, 1_500, pool);
    vote(&mut g, add, 0);
    decide(&mut g, add);
    let ix = ix_add_target(inc, cfg, g.g.props[add].key, payer, pool);
    g.send(vec![ix], &[]).unwrap();
    let (voted, start) = (get_slot(&g.w.svm), g.g.genesis + word(&g.w, target, 120) * len);
    // the loan ends as soon as the coins are free
    g.wait(period - 1);
    let (ix, kp) = (g.unlock_ix(0, (34 + lent) * part), g.men[0].kp.insecure_clone());
    g.send(vec![ix.clone()], &[kp.insecure_clone()]).unwrap_err();
    g.wait(1);
    g.send(vec![ix], &[kp]).unwrap();
    if lent > 0 { pay(&mut g, 0, 1, lent * part); }
    // all others veto
    for i in [1, 3] { lock(&mut g, i); }
    let (key, number) = (g.g.props[add].key, word(&g.w, g.g.props[add].key, 40));
    let veto = propose(&mut g, 3, number, key);
    for i in [1, 3] { vote(&mut g, veto, i); }
    let ix = Instruction { program_id: gov, data: vec![9], accounts: vec![wr(g.g.props[veto].key), wr(key), rd(g.g.realm), rd(g.g.coin)] };
    let vetoed = g.send(vec![ix], &[]).map(|_| ());
    println!("own 34, lent {lent}: period {period}, epoch {len}, voted at {voted}, loan back at {}, start at {start}; veto of 66 of 100: {vetoed:?}", voted + period);
    if vetoed.is_ok() { let ix = ix_veto_add(inc, cfg, key, target, payer); g.send(vec![ix], &[]).unwrap(); }
    // they also vote its weight to 0
    let cut = propose(&mut g, 1, 0, target);
    for i in [1, 3] { vote(&mut g, cut, i); }
    decide(&mut g, cut);
    let ix_cut = ix_apply_weight(inc, cfg, g.g.props[cut].key, payer, target);
    println!("   its weight voted to 0 before the start: {:?}", g.send(vec![ix_cut.clone()], &[]).map(|_| ()));
    let n = start - get_slot(&g.w.svm); g.wait(n);
    println!("   the same in the first slot of the start: {:?}; the cut starts in epoch {}, the target in epoch {}", g.send(vec![ix_cut], &[]).map(|_| ()), word(&g.w, target, 120), (start - g.g.genesis) / len);
    let had = coins(&g.w, g.men[0].coin);
    let (me, coin, receipt) = (g.men[0].kp.insecure_clone(), g.men[0].coin, g.ds[d].pools[p].receipts[0].pubkey());
    let chk = checkpoint_of(inc, cfg, receipt);
    let mut paid = vec![];
    let first = (start - g.g.genesis) / len;
    for e in first..first + 7 {
        // the start of epoch e; in the middle the claim of the one before, in the last slot the points of this one
        let ix = ix_open_pool(inc, cfg, target, payer, e);
        let opened = g.send(vec![ix], &[]).is_ok();
        if opened && e == first { let ix = ix_open_checkpoint(inc, cfg, target, receipt, me.pubkey()); g.send(vec![ix], &[me.insecure_clone()]).unwrap(); }
        g.wait(len / 2);
        let before = coins(&g.w, coin);
        if e > first && alive(&g.w, pool_of(inc, target, e - 1), b"INCP") {
            let ix = ix_claim(inc, cfg, pool_of(inc, target, e - 1), chk, me.pubkey(), g.g.coin, coin);
            let _ = g.send(vec![ix], &[me.insecure_clone()]);
        }
        if e > first { paid.push((coins(&g.w, coin) - before) / U); }
        g.wait(len - len / 2 - 1);
        if opened { let ix = ix_submit(inc, cfg, target, pool_of(inc, target, e), chk, receipt, me.pubkey(), true); let _ = g.send(vec![ix], &[me.insecure_clone()]); }
        g.wait(1);
    }
    println!("   minted to the voter per epoch, whole coins: {paid:?}");
    (vetoed, coins(&g.w, coin) - had)
}

#[test]
fn play_loan() {
    for lent in [17, 31, 32, 33] { let (veto, won) = loan_story(lent); println!("lent {lent}: veto {veto:?}, minted {won}"); }
}

/// The same with a vote that stops all rewards. The others cannot veto it either, but a vote of theirs takes its place.
#[test]
fn play_loan_rate() {
    let mut g = Game::new(3);
    let part = g.g.supply / 100;
    let (gov, inc, cfg, payer, period) = (g.g.gov, g.g.inc, g.g.cfg, g.w.payer.pubkey(), word(&g.w, g.g.realm, 40));
    for i in 0..5 { let x = word(&g.w, g.men[i].escrow.pubkey(), 72); let (ix, kp) = (g.unlock_ix(i, x), g.men[i].kp.insecure_clone()); g.send(vec![ix], &[kp]).unwrap(); }
    // the shares while the loan runs: 67, 0, 33; after it: 34, 33, 33
    let set = |g: &mut Game, v: [u64; 5]| for (i, p) in v.into_iter().enumerate() { let (k, has) = (g.men[i].coin, coins(&g.w, g.men[i].coin)); poke(&mut g.w, k, 64, (p * part) as i64 - has as i64); };
    set(&mut g, [67, 0, 0, 33, 0]);
    let pass = |g: &mut Game, val: u64, who: &[usize]| {
        for i in who { let ix = g.lock_ix(*i, coins(&g.w, g.men[*i].coin)); let mut s = vec![g.men[*i].kp.insecure_clone()]; if !alive(&g.w, g.men[*i].escrow.pubkey(), b"GVES") { s.push(g.men[*i].escrow.insecure_clone()); } g.send(vec![ix], &s).unwrap(); }
        let prop = blank(&mut g.w, gov, 144);
        let data = [&[3u8, 2, 1][..], &val.to_le_bytes(), cfg.as_ref(), g.bp.as_ref()].concat();
        let ix = Instruction { program_id: gov, data, accounts: vec![wr(g.g.realm), sw(prop.pubkey()), rd(g.g.coin)] };
        g.send(vec![ix], &[prop.insecure_clone()]).unwrap();
        g.g.props.push(Prop { key: prop.pubkey(), kind: 2, honest: true, target: 0, val, honest_yes: 0, about: 0 });
        let p = g.g.props.len() - 1;
        for i in who { let (ix, kp) = (g.vote_ix(p, *i), g.men[*i].kp.insecure_clone()); g.send(vec![ix], &[kp]).unwrap(); }
        let ix = Instruction { program_id: gov, data: vec![5], accounts: vec![wr(prop.pubkey()), rd(g.g.realm), rd(g.g.coin)] };
        g.send(vec![ix], &[]).unwrap();
        g.send(vec![ix_apply_rate(inc, cfg, prop.pubkey(), payer)], &[]).unwrap();
    };
    pass(&mut g, 0, &[0]);
    let first = word(&g.w, cfg, 176);
    g.wait(period);
    let (ix, kp) = (g.unlock_ix(0, 67 * part), g.men[0].kp.insecure_clone()); g.send(vec![ix], &[kp]).unwrap();
    set(&mut g, [34, 33, 0, 33, 0]);
    pass(&mut g, 10_000, &[1, 3]);
    println!("rate 0 was to start in epoch {first}; now in force {}, waiting {} from epoch {}", word(&g.w, cfg, 160), word(&g.w, cfg, 168), word(&g.w, cfg, 176));
    assert_eq!((word(&g.w, cfg, 160), word(&g.w, cfg, 168)), (10_000, 10_000));
}

/// A small pot of a market that is over but for one gain, and then without it. The state of the market is set by hand.
#[test]
fn play_small_pot() {
    for (gain, accrued, status) in [(5u64, 0u64, 2u8), (0, 0, 2), (0, 7, 2), (0, 0, 0)] {
        let mut g = Game::new(5);
        g.enter(0);
        let (q, m) = (g.ds[0].rew.quote, g.ds[0].rew.m);
        let batch = word(&g.w, g.ds[0].rew.cfg.pubkey(), 272);
        poke(&mut g.w, q, 64, batch.div_ceil(2) as i64);
        let mut a = g.w.svm.get_account(&m).unwrap();
        a.data[4] = status;
        a.data[376..384].copy_from_slice(&gain.to_le_bytes());
        a.data[400..408].copy_from_slice(&accrued.to_le_bytes());
        g.w.svm.set_account(m, a).unwrap();
        assert_eq!((g.w.of_market(m, "status"), g.w.of_market(m, "totalPosPnl"), g.w.of_market(m, "rewardAccrued")), (status as u64, gain, accrued));
        let key = blank(&mut g.w, g.rw, EPOCH_SIZE);
        g.ds[0].rew.epochs.push(key.insecure_clone());
        let ix = g.rew_ix(0, 1, 0, 0, 0);
        let done = g.send(vec![ix], &[key.insecure_clone()]).map(|_| ());
        println!("batch {batch}, half of it in the vault, status {status}, gain {gain}, accrued {accrued}: {done:?}, reserve {}", word(&g.w, key.pubkey(), 56));
    }
}


// ---- the oracles and the limit book ----

impl Feed {
    #[allow(clippy::type_complexity)]
    fn new(w: &mut World, r: &mut Rng, m: Address, kind: u8, t: &mut Terms) -> (Feed, Vec<u8>, Box<dyn Fn(&mut World)>, Keypair) {
        let program = Address::new_unique();
        let publisher = Address::new_unique();
        let (age, drift) = (r.one(&[2u64, 10, 40]), if kind == 3 { r.one(&[0u64, 5, 40, 200]) } else { 0 });
        let fmt = if kind == 0 { 0 } else { env("FMT", r.below(4)) as u8 };
        let two = (kind == 1 || kind == 2) && env("TWO", r.below(2)) == 1;
        let qfmt = if two { r.below(4) as u8 } else { 0 };
        let e = r.one(&[0i32, 1, 2, 3]);
        let mut f = Feed { m, kind, program, record: m, auth: w.admin.pubkey(), feed: Address::new_unique(), publisher, drift, age, fmt, qfmt, e, two, qfeed: Address::new_unique() };
        if kind == 0 { return (f, vec![], Box::new(|_| ()), Keypair::new()); }
        w.svm.add_program(program, &elf(if kind == 3 { "ewma_oracle.so" } else { "oracle_adapter.so" })).unwrap();
        let key = blank(w, program, if kind == 3 { 264 } else { 456 });
        f.record = key.pubkey();
        f.auth = Address::find_program_address(&[if kind == 3 { b"ewma" } else { b"orac" }, f.record.as_ref()], &program).0;
        let data = if kind == 3 {
            let (decay, horizon) = r.one(&[(10u16, 1_000u64), (100, 10_000), (1_000, 72_000)]);
            t.funding_cfg = pack_funding_cfg(r.one(&[0, 100]), r.one(&[0, 50]), r.one(&[80, 100]), decay);
            t.trade_fee_bps = r.one(&[10, 50]);
            let mut data = vec![0u8, 0];
            for v in [r.one(&[1u64, 100, 300]), age, 500, horizon, drift] { data.extend(v.to_le_bytes()); }
            data.extend(if fmt == 1 { [0x28u8; 32] } else { [0u8; 32] });
            data[1] = fmt;
            data
        } else {
            let mut data = vec![0u8; 100];
            data[1] = two as u8; data[2] = fmt; data[3] = qfmt;
            if fmt == 1 { data[20..52].copy_from_slice(&[0x28; 32]); }
            if two && qfmt == 1 { data[52..84].copy_from_slice(&[0x28; 32]); }
            data[4..12].copy_from_slice(&age.to_le_bytes());
            data[12..20].copy_from_slice(&500u64.to_le_bytes());
            if kind == 2 { data[84..92].copy_from_slice(&r.one(&[1_000u64, 5_000, 10_000]).to_le_bytes()); data[92..100].copy_from_slice(&r.one(&[0u64, 50, 1_000]).to_le_bytes()); }
            data
        };
        (f, data, Box::new(move |w: &mut World| f.publish(w, PRICE)), key)
    }
    fn init_ix(&self, w: &World, data: &[u8]) -> Instruction {
        let mut accounts = vec![sw(self.record), rd(self.auth), rd(w.core), rd(self.m), rd(self.feed)];
        if self.two { accounts.push(rd(self.qfeed)); }
        Instruction { program_id: self.program, accounts, data: data.to_vec() }
    }
    /// The unix time goes with the slot: 0.4 s each.
    fn clock(w: &mut World) -> i64 {
        let mut c: Clock = w.svm.get_sysvar();
        c.unix_timestamp = 1_760_000_000 + (c.slot * 2 / 5) as i64;
        w.svm.set_sysvar(&c);
        c.unix_timestamp
    }
    /// One publication of `price` (E6) in the format `fmt`.
    fn write(&self, w: &mut World, key: Address, fmt: u8, price: u64) {
        let (slot, unix) = (get_slot(&w.svm), Feed::clock(w));
        let put = |d: &mut Vec<u8>, at: usize, b: &[u8]| d[at..at + b.len()].copy_from_slice(b);
        let conf = (price / 100).clamp(1, 1_000);
        // exponent or decimals: 6, 8, 10 or 12 behind the point; the rest below one unit of E6 is cut off again
        let k = 10u128.pow(2 * self.e as u32);
        let raw = price as u128 * k + (slot as u128 % 7) * (k / 7);
        let d = match fmt {
            0 => { let mut d = vec![0u8; 32]; d[..4].copy_from_slice(b"FEED"); put(&mut d, 8, &price.to_le_bytes()); put(&mut d, 16, &conf.to_le_bytes()); put(&mut d, 24, &slot.to_le_bytes()); d }
            1 => { let mut d = vec![0u8; 133]; put(&mut d, 0, &0xCDF47E9D6323F122u64.to_le_bytes()); d[40] = 1; put(&mut d, 41, &[0x28; 32]);
                put(&mut d, 73, &(raw as u64).to_le_bytes()); put(&mut d, 81, &(conf * k as u64).to_le_bytes()); put(&mut d, 89, &(-6 - 2 * self.e).to_le_bytes()); put(&mut d, 93, &unix.to_le_bytes()); put(&mut d, 125, &slot.to_le_bytes()); d }
            2 => { let mut d = vec![0u8; 344]; put(&mut d, 0, &0x754981804245B360u64.to_le_bytes()); d[8] = 2; d[138] = (6 + 2 * self.e) as u8;
                put(&mut d, 143, &(slot as u32).to_le_bytes()); put(&mut d, 148, &3u32.to_le_bytes()); let cur = (slot % 3) as u32; put(&mut d, 152, &cur.to_le_bytes());
                let i = (cur as usize + 2) % 3; put(&mut d, 200 + 48 * i, &slot.to_le_bytes()); put(&mut d, 208 + 48 * i, &(unix as u32).to_le_bytes()); put(&mut d, 216 + 48 * i, &(raw as i128).to_le_bytes()); d }
            _ => { let mut d = vec![0u8; 2400]; put(&mut d, 0, &0x28DBD70AC46C1BC4u64.to_le_bytes());
                put(&mut d, 2264, &(price as i128 * 1_000_000_000_000 + slot as i128).to_le_bytes()); put(&mut d, 2280, &(conf as i128 * 1_000_000_000_000).to_le_bytes()); d[2360] = 3; put(&mut d, 2368, &slot.to_le_bytes()); d }
        };
        w.svm.set_account(key, Account { lamports: 100_000_000, data: d, owner: self.publisher, executable: false, rent_epoch: 0 }).unwrap();
        LAST.with(|l| l.borrow_mut().insert(key, (price, slot, unix)));
    }
    /// Whether the quote feed is down now: one slot window in five, each window 64 slots.
    fn quote_down(&self, w: &World) -> bool { self.two && (get_slot(&w.svm) / 64 + self.qfeed.as_ref()[0] as u64) % 5 == 0 }
    /// The publisher's program writes its account.
    fn publish(&self, w: &mut World, price: u64) {
        if self.kind == 0 { return; }
        self.write(w, self.feed, self.fmt, if env("FPLANT", 0) == 2 { price * 10 } else { price });
        if env("FPLANT", 0) == 2 { LAST.with(|l| l.borrow_mut().get_mut(&self.feed).unwrap().0 = price); }
        if self.two && !self.quote_down(w) { self.write(w, self.qfeed, self.qfmt, 1_000_000); }
    }
    /// The publication in `key` is older than the age limit (a unit of slack for none: the limit is exact).
    fn old(&self, w: &World, key: Address, fmt: u8) -> bool {
        let Some((_, slot, unix)) = LAST.with(|l| l.borrow().get(&key).copied()) else { return true };
        if fmt == 1 || fmt == 2 { let c: Clock = w.svm.get_sysvar(); c.unix_timestamp - unix > self.age as i64 } else { get_slot(&w.svm) - slot > self.age }
    }
    fn crank(&self, w: &mut World, price: u64) -> Sent {
        if self.kind > 0 { Feed::clock(w); }
        match self.kind {
            0 => w.price_if(self.m, price),
            3 => w.send(Instruction { program_id: self.program, accounts: vec![wr(self.record), wr(self.m), rd(self.feed), rd(self.auth), rd(w.core)], data: vec![1, self.fmt] }, &[]),
            _ => { let mut ixs = vec![Instruction { program_id: self.program, accounts: vec![wr(self.record), rd(self.feed)], data: vec![2, self.fmt] }];
                if self.two { ixs.push(Instruction { program_id: self.program, accounts: vec![wr(self.record), rd(self.qfeed)], data: vec![2, self.qfmt + 4] }); }
                ixs.push(Instruction { program_id: self.program, accounts: vec![rd(self.record), wr(self.m), rd(self.auth), rd(w.core)], data: vec![1] });
                w.send_all(&ixs, &[]) }
        }
    }
}

thread_local! {
    /// What was last published in a feed account: price, slot, unix time.
    static LAST: std::cell::RefCell<std::collections::HashMap<Address, (u64, u64, i64)>> = Default::default();
}

impl Game {
    /// After a fill of the limit book: each order gave no more, no worse and no later than its owner asked for.
    /// What is left of each order, and which order is gone.
    fn follow_book(&mut self, d: usize, maker: usize, was: &[u8]) {
        let now = get_slot(&self.w.svm);
        let book = self.w.data(self.ds[d].men[maker].a.context);
        let get = |b: &[u8], at: usize| u64::from_le_bytes(b[at..at + 8].try_into().unwrap());
        let hit: Vec<(usize, u64, bool)> = (0..8).filter_map(|i| { let at = 256 + 80 * i; let q = get(was, at + 32).saturating_sub(get(&book, at + 32)); (q > 0).then_some((i, q, false)) }).collect();
        for (i, q, _) in hit { if let Some(o) = &mut self.ds[d].orders[i] { o.filled += q; if o.kind != 4 || get(&book, 256 + 80 * i + 56) == now { o.last = now; } }
            if book[256 + 80 * i] == 0 { if let Some(j) = self.ds[d].orders[i].and_then(|o| o.link) { if let Some(x) = &mut self.ds[d].orders[j] { x.link = None; } } self.ds[d].orders[i] = None; } }
    }

    fn check_book(&mut self, d: usize, maker: usize, was: &[u8], asks: &[Ask], had: &[i128]) {
        let now = get_slot(&self.w.svm);
        let unix = self.w.svm.get_sysvar::<Clock>().unix_timestamp as u64;
        let book = self.w.data(self.ds[d].men[maker].a.context);
        let get = |b: &[u8], at: usize| u64::from_le_bytes(b[at..at + 8].try_into().unwrap());
        let mut sum: BTreeMap<Address, i128> = BTreeMap::new();
        let mut hit: Vec<(usize, u64, bool)> = (0..8).filter_map(|i| { let at = 256 + 80 * i; let q = get(was, at + 32).saturating_sub(get(&book, at + 32)); (q > 0).then_some((i, q, false)) }).collect();
        // of two linked orders both fall; the one that was filled is the one that can answer the ask
        for h in &mut hit { let Some(o) = self.ds[d].orders[h.0] else { continue }; h.2 = asks.iter().any(|a| a.mkt == o.m && a.buys != o.buys); }
        let mut wrong = vec![];
        let mut planted = env("BOOK", 0);
        for (i, q, answers) in hit.clone() {
            let Some(o) = self.ds[d].orders[i] else { wrong.push(format!("an order in the empty place {i}")); continue };
            let pair = o.link.and_then(|j| hit.iter().find(|h| h.0 == j));
            if !answers { if pair.is_none() { wrong.push(format!("{i} fell by {q} for no ask")); } continue; }
            if let Some(h) = pair { if h.2 && self.ds[d].orders[h.0].is_some_and(|x| x.buys == o.buys) { continue; } } // which of the two was filled is not known
            let (j, ask) = { let mut v: Vec<&Ask> = asks.iter().collect(); v.sort_by_key(|a| self.w.of_market(a.mkt, "marketId")); let j = v.iter().position(|a| a.mkt == o.m).unwrap(); (j, *v[j]) };
            let (price, qty) = (get(&book, 16 + 16 * j), get(&book, 24 + 16 * j));
            let mark = self.w.of_market(o.m, "markPrice");
            let (mut price, mut q) = (price, q);
            if planted == 1 { price = if o.buys { o.worst(mark) + 1 } else { o.worst(mark) - 1 }; planted = 0; }
            if planted == 2 { q = o.qty - o.filled + 1; planted = 0; }
            self.tally.entry(format!("  order of kind {} flags {} filled{}", o.kind, o.flags, if pair.is_some() { ", linked" } else { "" })).or_default().0 += 1;
            if q != qty.max(q) || q > ask.units { wrong.push(format!("{i}: {q} of {qty}, asked {}", ask.units)); }
            let silent = now.saturating_sub(self.w.of_market(o.m, "lastOracleSlot"));
            if self.w.of_market(o.m, "status") != ACTIVE || silent > self.w.of_market(o.m, "maxStaleness") { wrong.push(format!("{i}: answered at an old price, {silent} slots, status {}", self.w.of_market(o.m, "status"))); }
            if o.filled + q > o.qty { wrong.push(format!("{i}: {} + {q} of {}", o.filled, o.qty)); }
            if o.expiry != 0 && unix > o.expiry { wrong.push(format!("{i}: after its last slot {}", o.expiry)); }
            let worst = o.worst(mark);
            if if o.buys { price > worst } else { price < worst } { wrong.push(format!("{i}: at {price}, worst {worst}, mark {mark} {o:?}")); }
            let crossed = |below: bool| if below { mark <= o.trigger } else { mark >= o.trigger };
            let ready = match o.kind { 1 => crossed(!o.buys), 2 => crossed(o.buys),
                3 => if o.buys { mark >= o.best + mul(o.best, o.param, 10_000) } else { mark <= o.best - mul(o.best, o.param, 10_000) },
                4 => o.last == 0 || now - o.last >= o.param, _ => true };
            if !ready && (o.filled == 0 || o.kind == 4) { wrong.push(format!("{i}: not ready at {mark}, slot {now}: {o:?}")); }
            if o.kind == 4 && q > o.trigger { wrong.push(format!("{i}: a slice of {q}")); }
            if o.flags & 2 != 0 && o.filled + q != o.qty && o.kind != 4 { wrong.push(format!("{i}: a part of all or nothing")); }
            if o.flags & 1 != 0 && if o.buys { o.limit > mark } else { o.limit < mark } { wrong.push(format!("{i}: took, though it only waits")); }
            let c = contracts(&self.w, self.owner(maker), o.m);
            let before = had[asks.iter().position(|a| a.mkt == o.m).unwrap()];
            if o.flags & 4 != 0 && (c.abs() > before.abs() || c.signum() * before.signum() < 0) { wrong.push(format!("{i}: reduces only, {before} is now {c}")); }
            *sum.entry(o.m).or_default() += if o.buys { q as i128 } else { -(q as i128) };
        }
        for (m, q) in sum {
            let (c, before) = (contracts(&self.w, self.owner(maker), m), had[asks.iter().position(|a| a.mkt == m).unwrap()]);
            if (c - before - q).abs() > 2 { wrong.push(format!("orders gave {q}, the position moved {}", c - before)); }
        }
        self.follow_book(d, maker, was);
        for t in wrong { self.note("ORDER", t); }
    }
}


// ---- after the end: everybody takes their accounts back, and the market is made once more at its old address ----

impl Game {
    fn try_close(&mut self, what: &str, ix: Instruction, who: &[Keypair], at: Address, must: bool) -> bool {
        let Some(had) = self.w.svm.get_account(&at).filter(|a| a.lamports > 0) else { return true };
        let done = self.send(vec![ix], who);
        let t = self.tally.entry(format!("close: {what}")).or_default();
        if done.is_ok() { t.0 += 1 } else { t.1 += 1 }
        if let (Err(e), true) = (&done, must) { self.note("NOT CLOSED", format!("{what}: {e}")); }
        if done.is_ok() && self.w.svm.get_account(&at).is_some_and(|a| a.lamports > 0) { self.note("NOT CLOSED", format!("{what}: it still has SOL")); }
        if done.is_err() { self.tally.entry(format!("left behind: {what}, thousand lamports")).or_default().1 += had.lamports / 1_000; }
        done.is_ok()
    }

    fn close_all(&mut self) {
        self.swapped = None;
        let plant = env("ENDPLANT", 0);
        match plant {
            1 => { let (c, x) = (self.ds[0].rew.cfg.pubkey(), coins(&self.w, self.ds[0].rew.quote).min(50_000)); if x > 200 { poke(&mut self.w, c, 312, x as i64); self.tally.entry("END PLANTED".into()).or_default().0 += 1; } }
            2 => { let k = self.men[3].escrow.pubkey(); let by = 1 << 40; poke(&mut self.w, k, 80, by); self.tally.entry("END PLANTED".into()).or_default().0 += 1; }
            3 => { let p = self.ds[0].men[0].a.owner.pfl; if self.w.svm.get_account(&p).is_some_and(|a| a.data.len() > 200) { poke(&mut self.w, p, 104, 1); self.tally.entry("END PLANTED".into()).or_default().0 += 1; } }
            _ => {}
        }
        let none: [Keypair; 0] = [];
        let payer = self.w.payer.insecure_clone();
        for d in 0..2 {
            self.enter(d);
            let first = env("CLOSEFIRST", self.seed / 2 % 2) == 1;
            if first { self.collect_all(d); } else { self.sell_last(d); }
            // portfolios
            for i in 0..self.ds[d].men.len() {
                let (pfl, kp) = (self.owner(i).pfl, self.kp(i));
                if self.w.svm.get_account(&pfl).is_none_or(|a| a.data.is_empty()) { continue; }
                let left = self.w.of_portfolio(pfl, "capital");
                let ix = self.w.close_portfolio_ix(pfl, kp.pubkey());
                let resolved = self.w.markets_of(pfl).is_empty();
                if left > 0 || !resolved { self.note("MONEY LEFT", format!("dex {d}: {i} has {left}, positions {}", !resolved)); }
                self.try_close("portfolio", ix, &[kp], pfl, true);
            }
            // receipts, and the checkpoints that read them
            for p in 0..self.ds[d].pools.len() { for i in 0..3 {
                let k = self.ds[d].pools[p].receipts[i].pubkey();
                let me = self.men[i].kp.insecure_clone();
                let chk = checkpoint_of(self.g.inc, self.g.cfg, k);
                if alive(&self.w, chk, b"INCK") { self.wait(self.g.len + self.g.len); let ix = ix_close_checkpoint(self.g.inc, self.g.cfg, chk, me.pubkey(), true, &[6, 1]); self.try_close("checkpoint", ix, &[me.insecure_clone()], chk, true); }
                if alive(&self.w, k, b"INSR") {
                    let held = word(&self.w, k, 8);
                    if held > 0 { let q = self.real(d, p, i); let bk = self.ds[d].pools[q].bk; self.note("SHARES LEFT", format!("pool{d}.{p} bk {bk}: {i} still has {held}, cash {:?} of {}", self.money_of(&self.ds[d].pools[q]), word(&self.w, self.ds[d].pools[q].key, 16))); }
                    let ix = self.pool_ix(d, p, i, 3, &[]);
                    self.try_close("receipt", ix, &[me], k, true);
                }
            } }
            self.close_markets(d, !first);
            if first { self.sell_last(d); for j in 0..self.ds[d].markets.len() { if !alive(&self.w, self.ds[d].markets[j], b"MRKT") && self.w.svm.get_account(&self.ds[d].markets[j]).is_none_or(|a| a.lamports == 0) { self.remake(d, j); } } }
        }
        for i in 0..5 {
            let (k, kp) = (self.men[i].escrow.pubkey(), self.men[i].kp.insecure_clone());
            let ix = Instruction { program_id: self.g.gov, data: vec![6], accounts: vec![wr(k), sw(kp.pubkey())] };
            self.try_close("escrow", ix, &[kp], k, true);
        }
        for i in 0..self.g.props.len() {
            let (k, kind, passed) = { let p = &self.g.props[i]; (p.key, p.kind, self.w.data(p.key)[4]) };
            let ix = Instruction { program_id: self.g.gov, data: vec![8], accounts: vec![wr(k), rd(self.g.realm), wr(payer.pubkey())] };
            let may = kind == 3 || passed == 0;
            self.try_close(if may { "proposal" } else { "proposal that passed" }, ix, &none, k, may);
        }
        let has = coins(&self.w, self.g.vault);
        let gift = self.spare.get("votes").copied().unwrap_or(0);
        if has != gift { self.note("COINS LEFT", format!("{has}, sent in by swapped calls {gift}")); }
    }

    /// The creator makes a market once more at the address of a closed one, with the same terms. Nobody's old account may
    /// reach into it.
    fn remake(&mut self, d: usize, j: usize) {
        let (m, key, t, f) = { let x = &self.ds[d]; (x.markets[j], x.keys[j].insecure_clone(), x.terms[j].clone(), x.feeds[j]) };
        create_prog_acc_at(&mut self.w.svm, m, &self.w.core, size("Market"));
        let ix = ix_new_market(self.w.core, self.w.dex, m, self.w.mint, f.auth, &t);
        if let Err(e) = self.send(vec![ix], &[key]) { self.note("REMAKE", format!("refused {e}")); return; }
        self.tally.entry("markets made again at the same address".into()).or_default().0 += 1;
        // planted: the new market has the old one's number, as if numbers were given twice
        if env("ENDPLANT", 0) == 4 { let old = self.ds[d].pools.iter().find(|p| p.m == m).map(|p| word(&self.w, p.key, 88)); let _ = old; let id = self.ids[&m]; let now = self.w.of_market(m, "marketId"); let at = field("Market", "marketId").0; poke(&mut self.w, m, at, id as i64 - now as i64); self.tally.entry("END PLANTED".into()).or_default().0 += 1; }
        self.wait(1);
        f.publish(&mut self.w, 7 * PRICE);
        let was = self.w.data(m);
        let done = f.crank(&mut self.w, 7 * PRICE);
        if f.kind > 0 && done.is_ok() { self.note("REMAKE", format!("the old oracle {} prices the new market", f.kind)); }
        if f.kind > 0 && self.w.data(m) != was { self.note("REMAKE", "changed by an old oracle".into()); }
        // money in the new market's buffers: old pools and the old reward must not take it
        for op in [DEPOSIT_BANKRUPTCY_BUFFER, DEPOSIT_CROSS_MARGIN_BUFFER] { self.w.donate(op, m, 5 * U); }
        poke(&mut self.w, m, 352, 0);
        let was = self.w.data(m);
        for p in 0..self.ds[d].pools.len() { if self.ds[d].pools[p].m != m { continue; } for i in 0..3 {
            let k = blank(&mut self.w, self.bp, 128);
            let old = std::mem::replace(&mut self.ds[d].pools[p].receipts[i], k.insecure_clone());
            let me = self.men[i].kp.insecure_clone();
            let ix = self.pool_ix(d, p, i, 1, &[10 * U, 0]);
            if self.send(vec![ix], &[me, k]).is_ok() { self.note("REMAKE", "an old pool takes a deposit for the new market".into()); }
            self.ds[d].pools[p].receipts[i] = old;
        } }
        if self.ds[d].rew.m == m { let ix = self.rew_ix(d, 5, 0, 0, 0); if self.send(vec![ix], &[]).is_ok() { self.tally.entry("the old reward collects from the new market".into()).or_default().0 += 1; } }
        if self.w.data(m) != was { self.note("REMAKE", "an old account changed the new market".into()); }
    }
}

impl Game {
    fn collect_all(&mut self, d: usize) { let ix = self.rew_ix(d, 5, 0, 0, 0); let _ = self.send(vec![ix], &[]); }
    fn sell_last(&mut self, d: usize) {
        self.collect_all(d);
        let none: [Keypair; 0] = [];
            // the auction sells what is left, to one bidder with one atom if need be
            if word(&self.w, self.ds[d].rew.cfg.pubkey(), 296) > 0 {
                self.wait(33);
                let n = self.ds[d].rew.epochs.len();
                let ix = self.rew_ix(d, 3, n - 1, 0, 0);
                let done = self.send(vec![ix], &none);
                self.tally.entry(format!("last settling, unsold {}", word(&self.w, self.ds[d].rew.epochs[n - 1].pubkey(), 64) == 0)).or_default().0 += 1;
                if let Err(e) = done { self.note("LAST POT", format!("no settling: {e}")); }
                for at in 0..self.ds[d].rew.bids.len() { let (open, e, who) = { let b = &self.ds[d].rew.bids[at]; (b.open, b.epoch, b.who) }; if !open { continue; }
                    let (ix, kp) = (self.rew_ix(d, 4, e, at, 0), self.ds[d].rew.bidders[who].0.insecure_clone());
                    match self.send(vec![ix], &[kp]) { Ok(_) => self.ds[d].rew.bids[at].open = false, Err(e) => self.note("LAST POT", format!("no claim {e}")) } }
            }
            for _ in 0..12 {
                let n = self.ds[d].rew.epochs.len();
                let rich = (0..3).max_by_key(|i| coins(&self.w, self.ds[d].rew.bidders[*i].1)).unwrap();
                let has = coins(&self.w, self.ds[d].rew.bidders[rich].1);
                let key = blank(&mut self.w, self.rw, EPOCH_SIZE);
                self.ds[d].rew.epochs.push(key.insecure_clone());
                let ix = self.rew_ix(d, 1, n, 0, 0);
                if self.send(vec![ix], &[key]).is_err() { self.ds[d].rew.epochs.pop(); break; }
                let key = blank(&mut self.w, self.rw, BID_SIZE);
                self.ds[d].rew.bids.push(Bid { epoch: n, who: rich, key: key.insecure_clone(), open: false });
                let at = self.ds[d].rew.bids.len() - 1;
                let kp = self.ds[d].rew.bidders[rich].0.insecure_clone();
                let x = { let e = self.ds[d].rew.epochs[n].pubkey(); (word(&self.w, e, 56).saturating_mul(50)).max(1_000).min(has / 2) };
                let ix = self.rew_ix(d, 2, n, at, x);
                let bid = self.send(vec![ix], &[kp.insecure_clone(), key]);
                self.wait(33);
                let settle = self.rew_ix(d, 3, n, 0, 0);
                let settle = self.send(vec![settle], &none);
                let ix = self.rew_ix(d, 4, n, at, 0);
                let claim = self.send(vec![ix], &[kp]);
                if bid.is_err() || settle.is_err() || claim.is_err() { self.note("LAST POT", format!("dex {d}: bid {x} of {has} {bid:?} {settle:?} {claim:?}")); break; }
                self.tally.entry("last pots sold after the end".into()).or_default().0 += 1;
            }
            let (c, q) = (self.ds[d].rew.cfg.pubkey(), self.ds[d].rew.quote);
            let (left, pending, pot) = (coins(&self.w, q), word(&self.w, c, 312), word(&self.w, c, 296));
            let accrued = if self.w.svm.get_account(&self.ds[d].rew.m).is_some_and(|a| a.data.len() == MARKET_SIZE) { self.w.of_market(self.ds[d].rew.m, "rewardAccrued") } else { self.tally.entry("last pots sold after the market closed".into()).or_default().0 += 1; 0 };
            if left - pending > 0 || pot > 0 || accrued > 0 || pending > 0 {
                let unpaid = self.ds[d].rew.bids.iter().filter(|b| b.open).count();
                self.tally.entry(format!("fees left in the reward vault, bids open {}", unpaid > 0)).or_default().0 += left;
                if unpaid == 0 && (left > 200 || accrued > 0 || pot > 0) { self.note("FEES LEFT", format!("dex {d}: {left} in the vault, {pending} pending, pot {pot}, accrued {accrued}, epochs {}", self.ds[d].rew.epochs.len())); }
            }
    }
    fn close_markets(&mut self, d: usize, again: bool) {
        let none: [Keypair; 0] = [];
            // markets
            for j in 0..self.ds[d].markets.len() {
                let m = self.ds[d].markets[j];
                let f = |n: &str| self.w.of_market(m, n);
                let (cash, cash_b, rest) = (f("crossMarginBuffer"), f("bankruptcyBuffer"), (f("activeLegs"), f("totalPosPnl"), f("realizedPool"), f("rewardAccrued")));
                let pooled = self.ds[d].pools.iter().any(|p| p.m == m && word(&self.w, p.key, 16) > 0);
                if rest != (0, 0, 0, 0) && !(rest.0 == 0 && rest.1 == 0 && rest.2 == 0 && j > 0) { self.note("MARKET HOLDS", format!("dex {d} market {j}: {rest:?}")); }
                let to = self.ds[d].terms[j].rent_to;
                let ix = self.w.close_market_ix(m, to);
                if !pooled && cash + cash_b > 0 { let t = self.tally.entry("money left in buffers without an owner: cross margin, bankruptcy".into()).or_default(); t.0 += cash; t.1 += cash_b; }
                let why = if pooled { "market whose pool was used" } else if cash + cash_b > 0 { "market with a gift" } else if rest.3 > 0 { "market with fees of its creator" } else { "market" };
                if self.try_close(why, ix, &none, m, why == "market") { if again { self.remake(d, j); } }
            }
    }
}

// ---- hand-made stories ----

/// Worth of one key with two portfolios and one wallet in quote tokens.
fn of_two(w: &mut World, a: &Owner, b: &Owner) -> i128 {
    for _ in 0..2 { for p in [a.pfl, b.pfl] { let ix = w.whole_portfolio_ix(vec![10], p); let _ = w.send(ix, &[]); } }
    raw(w, a) + raw(w, b) - if a.tok == b.tok { token_amount(&w.svm, &a.tok) as i128 } else { 0 }
}

fn second(w: &mut World, a: &Owner, money: u64) -> Owner {
    let pfl = create_prog_acc_kp(&mut w.svm, &w.core, size("Portfolio") + MAX_LEGS * size("Leg"));
    let ix = w.new_portfolio_ix(pfl.pubkey(), a.kp.pubkey());
    w.send(ix, &[&pfl, &a.kp]).unwrap();
    w.portfolios.push(pfl.pubkey());
    let tok = create_tok_acc(&mut w.svm, &w.mint, &a.kp.pubkey(), money);
    let o = Owner { kp: a.kp.insecure_clone(), tok, pfl: pfl.pubkey() };
    let ix = w.pay_ix(DEPOSIT, o.pfl, o.kp.pubkey(), o.tok, money);
    w.send(ix, &[&o.kp]).unwrap();
    o
}

/// One person with two portfolios trades with themself, takes themself over at every weakness, and runs into the
/// bankruptcy buffer, with one honest pair beside them. What they win in all never exceeds what the same position in
/// one portfolio would have, plus what the honest people agreed to.
#[test]
fn story_two_portfolios() {
    let (mut best, mut over, mut worst_honest) = (i128::MIN, 0, 0i128);
    let mut errors: BTreeMap<String, u64> = BTreeMap::new();
    let (mut cuts, mut closed, keeper) = (0, 0, env("KEEP", 1));
    for seed in env("SEED", 1)..env("SEED", 1) + env("RUNS", 40) {
        let mut r = Rng::new(seed, 7);
        let mut w = World::new();
        let fee = r.one(&[0u64, 10]);
        let gifts = r.one(&[0u64, 50, 5_000]);
        let recipient = w.admin.pubkey();
        let t = Terms { trade_fee_bps: fee, liq_fee_bps: r.one(&[0, 50, 100]), max_front_bps: r.one(&[0, 10_000]), reward_recipient: recipient, bankruptcy_buffer_auth: Address::new_unique(), cross_margin_buffer_auth: Address::new_unique(), ..w.terms() };
        let m = w.market_with(&t);
        if gifts > 0 { w.donate(DEPOSIT_BANKRUPTCY_BUFFER, m, gifts * U); }
        let eve = w.owner(300 * U);
        let eve2 = if env("ONEKEY", 0) == 1 { second(&mut w, &eve, 300 * U) } else { w.owner(300 * U) };
        let eve3 = w.owner(300 * U);
        let keys = [&eve, &eve2, &eve3];
        let (ann, bob) = (w.owner(5_000 * U), w.owner(5_000 * U));
        w.trade(m, &ann, &bob, 20 * U).unwrap();
        let start = of_two(&mut w, &eve, &eve2) + raw(&w, &eve3);
        let (ann0, bob0) = (raw(&w, &ann), raw(&w, &bob));
        let mut moved = 0i128; // what the price gave to the net position of the two
        let mut honest = 0i128;
        for step in 0..400u64 {
            match if r.below(3) == 0 { r.below(6) } else { 7 } {
                0..=2 => { let top = r.one(&[2, 15, 30, 60]) * U; let x = 1 + r.below(top); let a = r.one(&keys); let b = r.one(&keys); if a.pfl == b.pfl { continue; }
                    let fresh = [a, b].map(|o| w.whole_portfolio_ix(vec![10], o.pfl));
                    let mark = w.of_market(m, "markPrice");
                    let price = if r.below(2) == 0 { 0 } else { mark * (9_950 + r.below(100)) / 10_000 };
                    let ix = w.trade_ix(m, a, b, x, price);
                    let done = w.send_all(&[fresh[0].clone(), fresh[1].clone(), ix], &if env("ONEKEY", 0) == 1 { vec![&eve.kp] } else { vec![&a.kp, &b.kp] }); *errors.entry(format!("trade {:?}", done.map(|_| ()))).or_default() += 1; }
                3 => { let a = r.one(&keys); let b = r.one(&keys); if a.pfl == b.pfl { continue; }
                    let f = [a, b].map(|o| w.whole_portfolio_ix(vec![10], o.pfl)); let ix = w.takeover_ix(m, a.pfl, b, u64::MAX);
                    let done = w.send_all(&[f[0].clone(), f[1].clone(), ix], &[&b.kp]); if done.is_ok() { over += 1; } *errors.entry(format!("takeover {:?}", done.map(|_| ()))).or_default() += 1; }
                4 => { let o = r.one(&keys); let ix = w.whole_portfolio_ix(vec![12], o.pfl); let _ = w.send(ix, &[]); }
                5 => { let o = r.one(&keys); let f = w.whole_portfolio_ix(vec![10], o.pfl); let x = 1 + r.below(w.of_portfolio(o.pfl, "capital")); let ix = w.pay_ix(WITHDRAW, o.pfl, o.kp.pubkey(), o.tok, x); let _ = w.send_all(&[f, ix], &[&o.kp]); }
                _ => { if w.of_market(m, "status") != ACTIVE { break; }
                    w.wait(2); let old = w.of_market(m, "markPrice"); let new = if (step / 130 + seed) % 2 == 0 { old + old * 75 / 10_000 } else { old - old * 75 / 10_000 };
                    let net: i128 = keys.iter().map(|o| contracts(&w, o, m)).sum();
                    let h = [contracts(&w, &ann, m), contracts(&w, &bob, m)];
                    if w.price_if(m, new).is_ok() { moved += net * (new as i128 - old as i128) / U as i128; honest += (h[0].min(0) + h[0].max(0) + h[1]) * (new as i128 - old as i128) / U as i128; }
                    if step % keeper == 0 {
                        // somebody weak is taken over, by another key of the same person, before the keeper closes what is thin
                        for a in keys { for b in keys { if a.pfl != b.pfl && r.below(2) == 0 { let f = [a, b].map(|o| w.whole_portfolio_ix(vec![10], o.pfl)); let ix = w.takeover_ix(m, a.pfl, b, if r.below(2) == 0 { u64::MAX } else { 1 + r.below(20 * U) }); let done = w.send_all(&[f[0].clone(), f[1].clone(), ix], &[&b.kp]); if done.is_ok() { over += 1; } } } }
                        for op in [10u8, 12, 10] { for o in [&ann, &bob, &eve, &eve2, &eve3] { let ix = w.whole_portfolio_ix(vec![op], o.pfl); if w.send(ix, &[]).is_ok() && op == 12 { closed += 1; } } } } }
            }
        }
        // the whole market ends, and only what is in the wallets counts
        let paid0 = w.of_market(m, "bankruptcyBuffer");
        let all = [&ann, &bob, &eve, &eve2, &eve3];
        for _ in 0..3 { for op in [10u8, 12, 10] { for o in all { let ix = w.whole_portfolio_ix(vec![op], o.pfl); let _ = w.send(ix, &[]); } } }
        let _ = paid0;
        w.wait(MAX_STALENESS + 2);
        if w.of_market(m, "status") == ACTIVE { let ix = w.market_ix(START_WIND_DOWN, m); w.send(ix, &[]).unwrap(); }
        for _ in 0..4 { for o in all { for op in [10u8, 12] { let ix = w.whole_portfolio_ix(vec![op], o.pfl); let _ = w.send(ix, &[]); } let ix = w.clear_ix(m, o.pfl); let _ = w.send(ix, &[]); } w.wait(1); }
        let buffer = gifts as i128 * U as i128 - w.of_market(m, "bankruptcyBuffer") as i128;
        let ix = w.market_ix(RESOLVE, m); w.send(ix, &[]).unwrap();
        let cut = w.of_market(m, "resolvedNum") < w.of_market(m, "resolvedDen");
        for o in all { if w.position(o.pfl, m).is_some() { let ix = w.claim_ix(m, o.pfl); w.send(ix, &[]).unwrap(); }
            let x = w.of_portfolio(o.pfl, "capital"); if x > 0 { w.withdraw(o, x).unwrap(); } }
        let wallet = |o: &Owner| token_amount(&w.svm, &o.tok) as i128;
        let end = wallet(&eve3) + wallet(&eve) + if eve.tok == eve2.tok { 0 } else { wallet(&eve2) };
        let won = end - start - moved;
        let lost = wallet(&ann) + wallet(&bob) - ann0 - bob0 - honest;
        if cut { cuts += 1; }
        best = best.max(won - buffer.max(0)); worst_honest = worst_honest.min(lost);
        if won > buffer.max(0) + 200 || lost < -200 { println!("cut {cut} seed {seed}: the two win {won} beyond the price, the buffer paid {buffer}, honest pair {lost}, status {}", w.of_market(m, "status")); }
    }
    println!("{errors:#?}");
    println!("markets that paid gains in part: {cuts}");
    println!("two portfolios: most beyond price and buffer {best}, takeovers of oneself {over}, thin positions closed {closed}, honest pair at worst {worst_honest}");
}

/// One person with two escrows, two bids and two receipts has no more than with one; and every window of the three
/// programs ends in the slot in which the next one starts.
#[test]
fn story_two_of_everything_and_last_slots() {
    std::env::set_var("SWAP", "0");
    let mut g = Game::new(env("SEED", 4));
    let none: [Keypair; 0] = [];
    g.enter(0);
    let period = word(&g.w, g.g.realm, 40);
    // ---- votes: two escrows of one key
    let eve = 2usize;
    let (kp, coin) = (g.men[eve].kp.insecure_clone(), g.men[eve].coin);
    let other = blank(&mut g.w, g.g.gov, 88);
    let first = std::mem::replace(&mut g.men[eve].escrow, other.insecure_clone());
    let ix = g.lock_ix(eve, 1_000 * U);
    g.send(vec![ix], &[kp.insecure_clone(), other.insecure_clone()]).unwrap();
    let prop = blank(&mut g.w, g.g.gov, 144);
    let data = [&[3u8, 2, 1][..], &500u64.to_le_bytes(), g.g.cfg.as_ref(), g.bp.as_ref()].concat();
    let ix = Instruction { program_id: g.g.gov, data, accounts: vec![wr(g.g.realm), sw(prop.pubkey()), rd(g.g.coin)] };
    g.send(vec![ix], &[prop.insecure_clone()]).unwrap();
    g.g.props.push(Prop { key: prop.pubkey(), kind: 2, honest: false, target: 0, val: 500, honest_yes: 0, about: 0 });
    let born = get_slot(&g.w.svm);
    let end = word(&g.w, prop.pubkey(), 120);
    let ix = g.vote_ix(0, eve);
    println!("vote with the second escrow (1,000 coins): {:?}", g.send(vec![ix], &[kp.insecure_clone()]).is_ok());
    g.men[eve].escrow = first.insecure_clone();
    let ix = g.vote_ix(0, eve);
    println!("vote again with the first escrow (196,000 coins): {:?}", g.send(vec![ix], &[kp.insecure_clone()]).map_err(|e| e));
    g.men[eve].escrow = other.insecure_clone();
    // vote, move the coins to another key and vote again
    let ix = g.unlock_ix(eve, 1_000 * U);
    println!("take the voted coins out before the vote ends: {:?}", g.send(vec![ix], &[kp.insecure_clone()]).is_ok());
    g.men[eve].escrow = first;
    // the last slot of the vote
    let now = get_slot(&g.w.svm);
    g.wait(end - 1 - now);
    let ix = g.vote_ix(0, 0); let k0 = g.men[0].kp.insecure_clone();
    println!("period {period}, born {born}, end {end}; vote in slot end-1: {:?}", g.send(vec![ix], &[k0]).is_ok());
    let ix = g.vote_ix(0, 3); let k3 = g.men[3].kp.insecure_clone();
    g.send(vec![ix], &[k3]).unwrap();
    g.wait(1);
    let ix = g.vote_ix(0, 1); let k1 = g.men[1].kp.insecure_clone();
    println!("vote in slot end: {:?}", g.send(vec![ix], &[k1.insecure_clone()]).is_ok());
    let yes = word(&g.w, prop.pubkey(), 136);
    println!("yes {} of {}", yes / U, word(&g.w, g.g.coin, 36) / U);
    // ---- two bids of one person against one of the same size, one atom, the last slot
    for (i, k) in [(0usize, "ann"), (2, "eve")] { let _ = (i, k); }
    let (ann, bob) = (0usize, 1usize);
    for _ in 0..30 { let ix = { let (a, b) = (g.owner(ann), g.owner(bob)); g.w.trade_ix(g.ds[0].markets[0], a, b, U, 0) }; let who = [g.kp(ann), g.kp(bob)]; let f = vec![g.fresh(ann), g.fresh(bob), ix];
        let m = g.ds[0].markets[0]; let feed = g.ds[0].feeds[0]; let p = g.w.of_market(m, "markPrice"); g.wait(1); feed.publish(&mut g.w, p); let _ = feed.crank(&mut g.w, p); let _ = g.send(f, &who); }
    let q = g.ds[0].rew.quote;
    poke(&mut g.w, q, 64, 50 * U as i64); // fees from elsewhere, so that the pot is a batch whatever the fee is
    let ix = g.rew_ix(0, 5, 0, 0, 0); let _ = g.send(vec![ix], &none);
    for split in [1u64, 2, 7] {
        let n = g.ds[0].rew.epochs.len();
        let key = blank(&mut g.w, g.rw, EPOCH_SIZE);
        g.ds[0].rew.epochs.push(key.insecure_clone());
        let ix = g.rew_ix(0, 1, n, 0, 0);
        if let Err(e) = g.send(vec![ix], &[key.insecure_clone()]) { println!("no epoch: {e}"); break; }
        let start = get_slot(&g.w.svm);
        let (pot, reserve) = (word(&g.w, key.pubkey(), 48), word(&g.w, key.pubkey(), 56));
        let mut mine = vec![];
        let size = 2 * reserve + 1_001;
        for j in 0..split + 1 {
            let who = if j == split { 0 } else { 2 };
            let x = if j == split { 1 } else if j + 1 == split { size - (split - 1) * (size / split) } else { size / split };
            if j + 1 == split { g.wait(start + 31 - get_slot(&g.w.svm)); }
            let b = blank(&mut g.w, g.rw, BID_SIZE);
            g.ds[0].rew.bids.push(Bid { epoch: n, who, key: b.insecure_clone(), open: true });
            let at = g.ds[0].rew.bids.len() - 1;
            g.ds[0].rew.bids[at].open = false;
            let ix = g.rew_ix(0, 2, n, at, x);
            let kp = g.ds[0].rew.bidders[who].0.insecure_clone();
            let done = g.send(vec![ix], &[kp, b]);
            g.ds[0].rew.bids[at].open = done.is_ok();
            if j + 1 >= split { println!("  split {split}: bid {x} in slot {} of 32: {:?}", get_slot(&g.w.svm) - start, done.is_ok()); }
            mine.push((who, at));
        }
        let ix = g.rew_ix(0, 3, n, 0, 0);
        let early = g.send(vec![ix.clone()], &none).is_ok();
        g.wait(1);
        let b = blank(&mut g.w, g.rw, BID_SIZE);
        g.ds[0].rew.bids.push(Bid { epoch: n, who: 2, key: b.insecure_clone(), open: false });
        let at = g.ds[0].rew.bids.len() - 1;
        let late = { let ix = g.rew_ix(0, 2, n, at, 5); let kp = g.ds[0].rew.bidders[2].0.insecure_clone(); g.send(vec![ix], &[kp, b]).is_ok() };
        g.ds[0].rew.bids.pop();
        let settled = g.send(vec![ix], &none).is_ok();
        let mut sum = [0u64; 3];
        for (who, at) in mine { let to = g.ds[0].rew.bidders[who].2; let had = coins(&g.w, to); let ix = g.rew_ix(0, 4, n, at, 0); let kp = g.ds[0].rew.bidders[who].0.insecure_clone(); if g.send(vec![ix], &[kp]).is_ok() { g.ds[0].rew.bids[at].open = false; sum[who] += coins(&g.w, to) - had; } }
        println!("split {split}: pot {pot} reserve {reserve}: settle in slot 31 {early}, bid in slot 32 {late}, settle in slot 32 {settled}; eve gets {} for {size}, ann gets {} for 1 atom; exact for eve {}", sum[2], sum[0], mul(pot, size, reserve + size + 1));
    }
    // ---- the vote's last slot, and the change that follows
    let now = get_slot(&g.w.svm);
    if now < end + period - 1 { g.wait(end + period - 1 - now); }
    let close = Instruction { program_id: g.g.gov, data: vec![8], accounts: vec![wr(prop.pubkey()), rd(g.g.realm), wr(g.w.payer.pubkey())] };
    println!("slot {} (last slot to decide {}): close {:?}", get_slot(&g.w.svm), end + period - 1, g.send(vec![close.clone()], &none).is_ok());
    let ix = Instruction { program_id: g.g.gov, data: vec![5], accounts: vec![wr(prop.pubkey()), rd(g.g.realm), rd(g.g.coin)] };
    println!("decide: {:?}", g.send(vec![ix], &none).is_ok());
    for i in 0..5 { let x = word(&g.w, g.men[i].escrow.pubkey(), 72); let kp = g.men[i].kp.insecure_clone(); let ix = g.unlock_ix(i, x); println!("  voter {i} takes {} out: {:?}", x / U, g.send(vec![ix], &[kp]).is_ok()); }
    let _ = coin;
}

/// The creator leaves after making the market, before its oracle is set up: it never gets a price. A lender and a
/// donor are in, and everybody gets out without the creator.
#[test]
fn story_creator_leaves_before_the_first_price() {
    let mut w = World::new();
    let bp = Address::new_unique();
    w.svm.add_program(bp, &elf("buffer_pools.so")).unwrap();
    let key = create_prog_acc_kp(&mut w.svm, &w.core, size("Market"));
    let m = key.pubkey();
    let pda = |tag: &[u8]| Address::find_program_address(&[tag, m.as_ref(), &0u64.to_le_bytes(), &6u64.to_le_bytes()], &bp).0;
    let (x, b) = (pda(b"insp"), pda(b"bufp"));
    let t = Terms { cross_margin_buffer_auth: x, bankruptcy_buffer_auth: b, min_bankruptcy_buffer_bps: 1_000, max_front_bps: 10_000, ..w.terms() };
    w.send(ix_new_market(w.core, w.dex, m, w.mint, Address::new_unique(), &t), &[&key]).unwrap();
    w.markets.push(m);
    let born = get_slot(&w.svm);
    let (ann, eve) = (w.owner(1_000 * U), w.owner(1_000 * U));
    let bob = Keypair::new();
    w.svm.airdrop(&bob.pubkey(), 10_000_000_000).unwrap();
    let tok = create_tok_acc(&mut w.svm, &w.mint, &bob.pubkey(), 2_000 * U);
    let mut receipts = vec![];
    for (i, pool) in [x, b].into_iter().enumerate() {
        let data = [&[if i == 1 { 7u8 } else { 0 }][..], &0u64.to_le_bytes(), &6u64.to_le_bytes()].concat();
        let accounts = vec![wr(pool), sw(w.payer.pubkey()), rd(m), rd(w.dex), rd(w.mint), rd(w.core), rd(SYSTEM_PROGRAM_ID)];
        w.send(Instruction { program_id: bp, accounts, data }, &[]).unwrap();
        let r = blank(&mut w, bp, 128);
        let data = [&[1u8][..], &(1_000 * U).to_le_bytes(), &0u64.to_le_bytes()].concat();
        let accounts = vec![wr(pool), sw(r.pubkey()), sg(bob.pubkey()), wr(w.dex), wr(m), wr(tok), rd(w.mint), wr(w.vault), rd(TOKEN_PROGRAM_ID), rd(w.core)];
        println!("lend into pool {i} of a market without a price: {:?}", w.send(Instruction { program_id: bp, accounts, data }, &[&bob, &r]).is_ok());
        receipts.push(r.pubkey());
    }
    println!("trade: {:?}", w.trade(m, &ann, &eve, U).map_err(|e| e));
    for wait in [0, MAX_STALENESS, 1] { w.wait(wait); let ix = w.market_ix(START_WIND_DOWN, m); println!("wind down {} slots after birth: {:?}", get_slot(&w.svm) - born, w.send(ix, &[]).map(|_| ())); }
    w.wait(1);
    let ix = w.market_ix(RESOLVE, m); println!("resolve: {:?}", w.send(ix, &[]).map(|_| ()));
    for (i, pool) in [x, b].into_iter().enumerate() {
        let held = word(&w, receipts[i], 8);
        let ix = Instruction { program_id: bp, accounts: vec![rd(pool), wr(receipts[i]), sg(bob.pubkey()), rd(m)], data: [&[4u8][..], &held.to_le_bytes()].concat() };
        w.send(ix, &[&bob]).unwrap();
        for wait in [5u64, 1] {
            w.wait(wait);
            let data = [&[if i == 1 { 8u8 } else { 2 }][..], &held.to_le_bytes(), &1u64.to_le_bytes()].concat();
            let accounts = vec![wr(pool), wr(receipts[i]), sg(bob.pubkey()), rd(w.dex), wr(m), wr(tok), rd(w.mint), wr(w.vault), rd(TOKEN_PROGRAM_ID), rd(w.core)];
            println!("pool {i}, waited {wait} more: {:?}, wallet {}", w.send(Instruction { program_id: bp, accounts, data }, &[&bob]).map(|_| ()), token_amount(&w.svm, &tok));
        }
    }
    let out = w.all_withdraw([&ann, &eve]);
    println!("ann and eve take {out:?}; the vault keeps {}", token_amount(&w.svm, &w.vault));
}

/// Five people, one market, one life; each ends with a wallet. Ann is long and Dan short by turns, Bob lends into both
/// buffers, Eve trades with both and with her second key, Cleo made the market and is gone after the first day.
/// Printed: what each has at the end beside what the price, the fees and the auction explain.
#[test]
fn story_five_people() {
    let (mut lives, mut unexplained, mut closed_lives, mut most) = (0u64, 0u64, 0u64, i128::MIN);
    for (kind, name) in [(1u8, "adapter"), (2, "smoothing adapter"), (3, "EWMA oracle")] { for seed in 1..=env("RUNS", 4) {
        let mut r = Rng::new(seed, kind as u64);
        let mut w = World::new();
        let [bp, rw] = [(); 2].map(|_| Address::new_unique());
        w.svm.add_program(bp, &elf("buffer_pools.so")).unwrap();
        w.svm.add_program(rw, &elf("reward_module.so")).unwrap();
        let cfg = blank(&mut w, rw, REW_SIZE);
        let claim = Address::find_program_address(&[b"rewc", cfg.pubkey().as_ref()], &rw).0;
        let auth = Address::find_program_address(&[b"rewm", cfg.pubkey().as_ref()], &rw).0;
        let key = create_prog_acc_kp(&mut w.svm, &w.core, size("Market"));
        let m = key.pubkey();
        let pda = |tag: &[u8]| Address::find_program_address(&[tag, m.as_ref(), &0u64.to_le_bytes(), &0u64.to_le_bytes()], &bp).0;
        let pools = [pda(b"insp"), pda(b"bufp")];
        let mut t = Terms { trade_fee_bps: 10, reward_recipient: claim, cross_margin_buffer_auth: pools[0], bankruptcy_buffer_auth: pools[1], max_front_bps: 5_000, funding_cfg: pack_funding_cfg(0, 0, 80, 100), ..w.terms() };
        let orc = Feed::new(&mut w, &mut r, m, kind, &mut t);
        w.send(ix_new_market(w.core, w.dex, m, w.mint, orc.0.auth, &t), &[&key]).unwrap();
        orc.2(&mut w);
        let ix = orc.0.init_ix(&w, &orc.1); w.send(ix, &[&orc.3]).unwrap();
        w.markets.push(m);
        let f = orc.0;
        w.wait(1); f.publish(&mut w, PRICE); f.crank(&mut w, PRICE).unwrap();
        let coin = Address::new_unique();
        let dan_key = Keypair::new(); w.svm.airdrop(&dan_key.pubkey(), 10_000_000_000).unwrap();
        w.svm.set_account(coin, Account { lamports: 10_000_000, data: make_spl_mint(6, 1_000_000 * U, &dan_key.pubkey()), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
        let (quote, escrow) = (create_tok_acc(&mut w.svm, &w.mint, &auth, 0), create_tok_acc(&mut w.svm, &coin, &auth, 0));
        let data = [vec![0u8], [32u64, 1_000, U, 1].iter().flat_map(|n| n.to_le_bytes()).collect()].concat();
        w.send(Instruction { program_id: rw, data, accounts: vec![sw(cfg.pubkey()), rd(w.core), rd(w.dex), rd(m), rd(auth), rd(w.mint), rd(quote), rd(coin), rd(escrow), rd(TOKEN_PROGRAM_ID)] }, &[&cfg]).unwrap();
        for (i, pool) in pools.into_iter().enumerate() {
            let data = [&[if i == 1 { 7u8 } else { 0 }][..], &[0u8; 16]].concat();
            w.send(Instruction { program_id: bp, accounts: vec![wr(pool), sw(w.payer.pubkey()), rd(m), rd(w.dex), rd(w.mint), rd(w.core), rd(SYSTEM_PROGRAM_ID)], data }, &[]).unwrap();
        }
        // Cleo is gone: no call below carries a key of the market, the reward or the oracle
        drop((key, cfg.insecure_clone(), orc.3));
        let people: Vec<Owner> = (0..4).map(|_| w.owner(2_000 * U)).collect(); // ann, dan, eve, eve's second key
        let bob = Keypair::new(); w.svm.airdrop(&bob.pubkey(), 10_000_000_000).unwrap();
        let tok = create_tok_acc(&mut w.svm, &w.mint, &bob.pubkey(), 2_000 * U);
        let receipts = [blank(&mut w, bp, 128), blank(&mut w, bp, 128)];
        let pool_call = |w: &World, i: usize, op: u8, a: u64, b: u64, first: bool| Instruction { program_id: bp, data: [&[op][..], &a.to_le_bytes(), &b.to_le_bytes()].concat(),
            accounts: vec![wr(pools[i]), AccountMeta::new(receipts[i].pubkey(), first), sg(bob.pubkey()), wr(w.dex), wr(m), wr(tok), rd(w.mint), wr(w.vault), rd(TOKEN_PROGRAM_ID), rd(w.core)] };
        for i in 0..2 { let ix = pool_call(&w, i, 1, 1_000 * U, 0, true); w.send(ix, &[&bob, &receipts[i]]).unwrap(); }
        // the life
        let (mut uneven, mut most_uneven) = (0i128, 0i128);
        let (mut price, mut fees, mut by_price, mut fee_of, mut expect) = (PRICE, 0i128, vec![0i128; 4], vec![0i128; 4], 0u64);
        for day in 0..300u64 {
            if day == 150 && env("LIFEPLANT", 0) == 1 { poke(&mut w, people[0].pfl, 104, -2_000); poke(&mut w, people[2].pfl, 104, 2_000); }
            w.wait(1 + r.below(3));
            if r.below(10) != 0 { price = if (day / 40 + seed) % 2 == 0 { price + price * r.below(70) / 10_000 } else { price - price * r.below(70) / 10_000 }; f.publish(&mut w, price); }
            let before_step: Vec<i128> = people.iter().map(|o| raw(&w, o)).collect(); let so_far = by_price.clone();
            let fields = ["lastOracleSlot", "premiumSlot", "premiumEwma", "fundingOwed", "markPrice", "oiLong", "oiShort", "rawBasisLong", "rawBasisShort", "totalPosPnl", "realizedPool", "crossMarginLent"].map(|n| (n, w.of_market(m, n)));
            let (was, had): (u64, Vec<i128>) = (w.of_market(m, "markPrice"), people.iter().map(|o| contracts(&w, o, m)).collect());
            let old = w.svm.get_account(&m).unwrap();
            if f.crank(&mut w, 0).is_ok() {
                let new = w.of_market(m, "markPrice"); let now = w.svm.get_account(&m).unwrap();
                w.svm.set_account(m, old).unwrap(); let step = long_step(&w, m, new); w.svm.set_account(m, now).unwrap();
                for i in 0..4 { by_price[i] += had[i] * step / (U as i128 * KS); } let _ = was;
            }
            for _ in 0..2 { for o in &people { let ix = w.whole_portfolio_ix(vec![10], o.pfl); w.send(ix, &[]).unwrap(); } }
            let off: Vec<i128> = (0..4).map(|i| raw(&w, &people[i]) - before_step[i] - (by_price[i] - so_far[i])).collect();
            if off.iter().any(|x| x.abs() > 60) { println!("  day {day} slot {}: off by {off:?}, contracts {had:?}, mark {was} -> {}, before {fields:?}", get_slot(&w.svm), w.of_market(m, "markPrice")); }
            for o in &people { let ix = w.whole_portfolio_ix(vec![12], o.pfl); if w.send(ix, &[]).is_ok() { expect += 1; } }
            if r.below(2) == 0 {
                let (a, b) = r.one(&[(0usize, 1usize), (1, 0), (0, 2), (2, 1), (2, 3), (3, 2), (2, 3), (3, 2)]);
                let x = 1 + r.below(12 * U);
                let accrued = w.of_market(m, "rewardAccrued");
                let worth: Vec<i128> = people.iter().map(|o| raw(&w, o)).collect();
                if w.trade(m, &people[a], &people[b], x).is_ok() {
                    let fee = (w.of_market(m, "rewardAccrued") - accrued) as i128; fees += fee;
                    let paid: Vec<i128> = people.iter().zip(&worth).map(|(o, v)| v - raw(&w, o)).collect();
                    if (0..4).any(|i| i != a && i != b && paid[i] != 0) { println!("a trade of {a} and {b} changes another: {paid:?}"); }
                    if paid[a] + paid[b] != fee { println!("a trade of {a} and {b}: paid {paid:?}, fee {fee}"); }
                    uneven += (paid[a] - paid[b]).abs(); most_uneven = most_uneven.max((paid[a] - paid[b]).abs());
                    fee_of[a] += paid[a]; fee_of[b] += paid[b];
                }
            }
        }
        // the feed stops. Eve cranks as long as she can, and nobody can keep the market open
        let mut held = 0;
        while { let ix = w.market_ix(START_WIND_DOWN, m); w.send(ix, &[]).is_err() } {
            w.wait(1); held += 1; assert!(held < 1_000);
            let old = w.svm.get_account(&m).unwrap();
            let had: Vec<i128> = people.iter().map(|o| contracts(&w, o, m)).collect();
            if f.crank(&mut w, 0).is_ok() {
                let new = w.of_market(m, "markPrice"); let now = w.svm.get_account(&m).unwrap();
                w.svm.set_account(m, old).unwrap(); let step = long_step(&w, m, new); w.svm.set_account(m, now).unwrap();
                for i in 0..4 { by_price[i] += had[i] * step / (U as i128 * KS); }
            }
        }
        for o in &people { for op in [10u8, 10] { let ix = w.whole_portfolio_ix(vec![op], o.pfl); let _ = w.send(ix, &[]); } }
        for o in &people { let ix = w.clear_ix(m, o.pfl); let _ = w.send(ix, &[]); }
        w.wait(1);
        let ix = w.market_ix(RESOLVE, m); w.send(ix, &[]).unwrap();
        for o in &people { if w.position(o.pfl, m).is_some() { let ix = w.claim_ix(m, o.pfl); w.send(ix, &[]).unwrap(); } let x = w.of_portfolio(o.pfl, "capital"); if x > 0 { w.withdraw(o, x).unwrap(); } let ix = w.close_portfolio_ix(o.pfl, o.kp.pubkey()); w.send(ix, &[&o.kp]).unwrap(); }
        for i in 0..2 { let held = word(&w, receipts[i].pubkey(), 8); let ix = pool_call(&w, i, if i == 1 { 8 } else { 2 }, held, 1, false); w.send(ix, &[&bob]).unwrap(); }
        // the auction: Dan is the only bidder until nothing is left
        let pay = create_tok_acc(&mut w.svm, &coin, &dan_key.pubkey(), 1_000_000 * U);
        let to = create_tok_acc(&mut w.svm, &w.mint, &dan_key.pubkey(), 0);
        w.send(Instruction { program_id: rw, data: vec![5], accounts: vec![rd(cfg.pubkey()), wr(m), rd(claim), rd(w.dex), rd(w.mint), wr(w.vault), wr(quote), rd(TOKEN_PROGRAM_ID), rd(w.core)] }, &[]).unwrap();
        for _ in 0..20 {
            let (e, b) = (blank(&mut w, rw, EPOCH_SIZE), blank(&mut w, rw, BID_SIZE));
            if w.send(Instruction { program_id: rw, data: vec![1], accounts: vec![wr(cfg.pubkey()), sw(e.pubkey()), rd(m), rd(claim), rd(quote), rd(TOKEN_PROGRAM_ID)] }, &[&e]).is_err() { break; }
            w.send(Instruction { program_id: rw, data: [&[2u8][..], &(20_000 * U).to_le_bytes()].concat(), accounts: vec![rd(cfg.pubkey()), wr(e.pubkey()), sw(b.pubkey()), sg(dan_key.pubkey()), wr(pay), wr(escrow), rd(TOKEN_PROGRAM_ID)] }, &[&b, &dan_key]).unwrap();
            w.wait(32);
            w.send(Instruction { program_id: rw, data: vec![3], accounts: vec![wr(cfg.pubkey()), wr(e.pubkey()), rd(auth), wr(escrow), wr(coin), rd(TOKEN_PROGRAM_ID)] }, &[]).unwrap();
            w.send(Instruction { program_id: rw, data: vec![4], accounts: vec![wr(cfg.pubkey()), rd(e.pubkey()), wr(b.pubkey()), sw(dan_key.pubkey()), rd(auth), wr(quote), wr(to), rd(w.mint), rd(TOKEN_PROGRAM_ID)] }, &[&dan_key]).unwrap();
        }
        let ends: Vec<i128> = people.iter().map(|o| token_amount(&w.svm, &o.tok) as i128 - 2_000 * U as i128).collect();
        let beyond: Vec<i128> = (0..4).map(|i| ends[i] - by_price[i] + fee_of[i]).collect();
        let (bob_has, won, vault, rest) = (token_amount(&w.svm, &tok) as i128 - 2_000 * U as i128, token_amount(&w.svm, &to) as i128, token_amount(&w.svm, &w.vault), token_amount(&w.svm, &quote));
        if beyond.iter().sum::<i128>() + bob_has > 0 || beyond.iter().any(|x| *x > 0 && expect == 0) || (expect == 0 && beyond.iter().any(|x| *x < -1_000)) { println!("UNEXPLAINED"); unexplained += 1; }
        lives += 1; if env("RUNS", 4) > 6 { most = most.max(*beyond.iter().max().unwrap()); closed_lives += (expect > 0) as u64; continue; }
        println!("  the two sides of a trade paid apart by {uneven} in all, {most_uneven} at most");
        println!("{name} {seed}: ann, dan, eve, eve2 won {ends:?}, beyond price and fees {beyond:?}; bob {bob_has}; fees {fees}, auction paid {won}; left: vault {vault}, reward {rest}; closed {expect}; the dead feed held the market {held} slots (drift {} age {})", f.drift, f.age);
        assert_eq!(ends.iter().sum::<i128>() + bob_has + won + vault as i128 + rest as i128, 0);
    } }
    println!("{lives} lives, in {closed_lives} somebody was closed, {unexplained} unexplained, most beyond price and fees {most}");
}

/// toly-formats-0101: plant 14 (a market that pays 1 % less at its end) at its moment, set up by hand, and the
/// judge on that very step. Then the same market is claimed, to see whether the end's rules would see it too.
#[test]
fn story_plant14() {
    for planted in [false, true] {
        let mut g = Game::new(env("SEED", 3));
        g.enter(0);
        let m = g.w.markets[0];
        let (a, b) = (g.owner(0).pfl, g.owner(1).pfl);
        let (ka, kb) = (g.kp(0), g.kp(1));
        let mark = g.w.of_market(m, "markPrice");
        let ix = g.w.trade_ix(m, g.owner(0), g.owner(1), 2 * U, mark);
        g.send(vec![ix], &[ka, kb]).unwrap();
        let feed = g.ds[0].feeds[0];
        assert_eq!(feed.kind, 0, "run with ORACLE=0");
        for _ in 0..8 { g.wait(2); let p = g.w.of_market(m, "markPrice"); feed.crank(&mut g.w, p + p * 6 / 1_000).unwrap(); }
        g.wait(MAX_STALENESS + 2);
        let ix = g.w.market_ix(START_WIND_DOWN, m); g.send(vec![ix], &[]).unwrap();
        for _ in 0..3 { g.keep(u64::MAX); for pfl in [a, b] { let ix = g.w.clear_ix(m, pfl); let _ = g.send(vec![ix], &[]); } }
        g.wait(1);
        // what the judge remembers of the state before the step
        let (v, bad, _) = g.measure();
        (g.ds[0].worth, g.ds[0].bad) = (v, bad);
        for d in 0..2 { g.ds[d].hash = g.hash(d); }
        g.quote[0] = coins(&g.w, g.ds[0].rew.quote) as i128;
        let had: Vec<Vec<i128>> = g.ds[0].men.iter().map(|x| g.w.markets.iter().map(|k| contracts(&g.w, &x.a.owner, *k)).collect()).collect();
        let before = g.shares();
        let n = had.len();
        let ix = g.w.market_ix(RESOLVE, m);
        let done = g.send(vec![ix], &[]);
        assert!(done.is_ok(), "{done:?}");
        let s = Step { what: "resolve".into(), done, d: 0, kind: "resolve", touched: vec![], steps: vec![], loss_ok: vec![0; n], gain_ok: 0, ended: false };
        let (num, den, gains) = (g.w.of_market(m, "resolvedNum"), g.w.of_market(m, "resolvedDen"), g.w.of_market(m, "totalPosPnl"));
        let fired = planted && g.plant(14, &s);
        let count = g.notes.len();
        g.judge(&s, &had, &before);
        println!("planted {planted} (fired {fired}): resolved {num}/{den}, gains {gains}, now {}/{den}; the judge on this step: {:?}", g.w.of_market(m, "resolvedNum"),
            g.notes[count..].iter().map(|x| format!("{}: {}", x.0, x.1.split(" :: ").next().unwrap())).collect::<Vec<_>>());
        // what the winner ends with
        let had_raw = raw(&g.w, g.owner(0));
        for pfl in [a, b] { if g.w.position(pfl, m).is_some() { let ix = g.w.claim_ix(m, pfl); let _ = g.send(vec![ix], &[]); } }
        println!("  winner before claim {had_raw}, after {}; market left with gains {} and pool {}", raw(&g.w, g.owner(0)), g.w.of_market(m, "totalPosPnl"), g.w.of_market(m, "realizedPool"));
    }
}

/// `TRIES` times from fresh seeds: how many games, transactions and seconds until the first alarm of any kind.
#[test]
fn play_find() {
    use std::sync::atomic::Ordering::Relaxed;
    unsafe { std::env::set_var("STOP", "1") };
    let (tries, games, steps, from) = (env("TRIES", 9), env("GAMES", 200), env("STEPS", 600), env("SEED", 1));
    let limit = 60 * env("MINUTES", 60);
    let all = std::time::Instant::now();
    for k in 0..tries {
        let (start, sent) = (std::time::Instant::now(), SENT.load(Relaxed));
        let mut found = None;
        let mut n = 0;
        while n < games && all.elapsed().as_secs() < limit {
            let seed = from + k * 1_000_000 + n;
            n += 1;
            match std::panic::catch_unwind(|| play(seed, steps, None)) {
                Err(_) => { found = Some((seed, "PANIC".to_string(), String::new())); break; }
                Ok(g) => if let Some((kind, text)) = g.notes.first() { found = Some((seed, kind.clone(), text.clone())); break; }
            }
        }
        let (secs, txs) = (start.elapsed().as_secs_f64(), SENT.load(Relaxed) - sent);
        match found {
            Some((seed, kind, text)) => { println!("TRY {k} found games {n} txs {txs} secs {secs:.1} seed {seed} kind [{kind}]"); println!("   {text}"); }
            None => println!("TRY {k} silent games {n} txs {txs} secs {secs:.1}"),
        }
    }
}
