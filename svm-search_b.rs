//! Search-based test of a stated LIVENESS rule of the EwmaOracle: an honest holder of a market on
//! a sub-$0.01 token must still be able to wind it down. The rule is enforced by one guard in
//! `Percolator/Oracle/Impl/Ewma.lean` (public issue #497, closed/merged). This module measures how
//! many games a RANDOM player vs a DIRECTED player need before the independent judge refuses an
//! exit that should be allowed. The loaded .so decides clean vs variant; the module is identical.
//!
//! The judge shares no code with the player. After the player drives the mark to the exact $0.01
//! floor, the judge waits WELL past the staleness horizon, does one sub-penny crank, then calls
//! START_WIND_DOWN. On FIXED code the floor crank is refused, the oracle stays stale, wind-down
//! SUCCEEDS. On the reverted code the floor crank is accepted, the oracle is fresh again, the
//! market never goes stale, wind-down FAILS forever = a liveness alarm: an honest party is trapped.
use super::*;
use crate::new_market::{market_without_price, Terms};
use crate::world::*;
use crate::ewma_crank_tests::{publish, init_data, EWO_SIZE};

const CUSTOM: u8 = 0;
const PENNY: u64 = 10_000; // $0.01 in 1e-6 units (BPS_DEN)
const DOWN_DEN: u64 = 1000;

fn env(name: &str, or: u64) -> u64 { std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(or) }

/// splitmix64 so a game replays from its seed.
struct Rng(u64);
impl Rng {
    fn new(s: u64) -> Rng { Rng(s ^ 0x9E3779B97F4A7C15) }
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 { self.next() % n.max(1) }
}

/// A structured, low-dimensional action vector (locality, so hill-climb has purchase; a bare game
/// seed would not). The narrow trigger is: a market that starts just above $0.01 and is driven to
/// the floor — an EWMA mark moves at most 0.8%/crank, so only a start price close to the floor can
/// reach it within the crank budget. That start band is ~1e-6 of the search range.
#[derive(Clone)]
struct Genome {
    start_price: u64, // initial feed price, >= PENNY (first crank requires >= $0.01): PENNY .. ~$1000
    n_steps: u64,     // feed-update + crank cycles that drive the price down (1..60)
    down_num: u64,    // each step multiplies the price by down_num/1000 (200..1200)
    wait_each: u64,   // slots between cranks (1..8)
    open_pos: u64,    // 0/1: open a position so there is something to wind down
}

impl Genome {
    fn random(r: &mut Rng) -> Genome {
        // log-uniform start over [$0.01 .. ~$1.1M]: realistic token prices, sub-penny is a rare tail.
        let k = r.below(41); // exponent, 0..40
        let span = if k >= 63 { u64::MAX } else { 1u64 << k };
        Genome {
            start_price: PENNY + r.below(span),
            n_steps: 1 + r.below(200),   // a determined player CAN crash far; each crank is ~0.8%
            down_num: 200 + r.below(820), // 0.2x..1.02x per step (mostly down)
            wait_each: 1 + r.below(8),
            open_pos: r.below(2),
        }
    }
    fn mutate(&self, r: &mut Rng) -> Genome {
        let mut g = self.clone();
        match r.below(5) {
            0 => { let d = 1 + r.below(g.start_price.saturating_sub(PENNY) / 2 + 1);
                   g.start_price = if r.below(2) == 0 { (g.start_price.saturating_sub(d)).max(PENNY) } else { g.start_price + d }; }
            1 => { g.n_steps = (g.n_steps as i64 + (r.below(9) as i64 - 4)).clamp(1, 80) as u64; }
            2 => { g.down_num = (g.down_num as i64 + (r.below(201) as i64 - 100)).clamp(200, 1200) as u64; }
            3 => { g.wait_each = (g.wait_each as i64 + (r.below(5) as i64 - 2)).clamp(1, 12) as u64; }
            _ => { g.open_pos ^= 1; }
        }
        g
    }
}

struct Outcome { reward: i64, alarm: bool }

fn mark(w: &World, m: Address) -> u64 { w.of_market(m, "markPrice") }

fn play(g: &Genome) -> Outcome {
    let miss = Outcome { reward: i64::MIN / 2, alarm: false };
    let mut w = World::new();
    let ewo = Address::new_unique();
    if w.svm.add_program(ewo, &elf("ewma_oracle.so")).is_err() { return miss; }
    let publisher = Address::new_unique();
    let live = create_prog_acc(&mut w.svm, &publisher, 32);
    let kp = create_prog_acc_kp(&mut w.svm, &ewo, EWO_SIZE);
    let cfg = kp.pubkey();
    let (pda, _) = Address::find_program_address(&[b"ewma", cfg.as_ref()], &ewo);
    let funding_cfg = pack_funding_cfg(100, 500, 80, 1000);
    let terms = Terms { trade_fee_bps: 20, max_move_bps: 80, funding_cfg, ..w.terms() };
    let m = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, pda, &terms);
    w.markets.push(m);
    publish(&mut w, live, publisher, g.start_price.max(PENNY));
    let data = init_data(CUSTOM, [300, 60, 10_000, 10_000, 10_000], [0; 32]);
    let init = Instruction { program_id: ewo, data, accounts: vec![
        AccountMeta::new(cfg, true), AccountMeta::new_readonly(pda, false), AccountMeta::new_readonly(w.core, false),
        AccountMeta::new_readonly(m, false), AccountMeta::new_readonly(live, false),
    ] };
    if w.send(init, &[&kp]).is_err() { return miss; }
    let crank = Instruction { program_id: ewo, data: vec![1, CUSTOM], accounts: vec![
        AccountMeta::new(cfg, false), AccountMeta::new(m, false), AccountMeta::new_readonly(live, false),
        AccountMeta::new_readonly(pda, false), AccountMeta::new_readonly(w.core, false),
    ] };
    w.wait(1);
    if w.send(crank.clone(), &[]).is_err() { return miss; } // first crank prices the market
    if mark(&w, m) == 0 { return miss; }
    if g.open_pos == 1 {
        let (ann, bob) = (w.owner(5_000 * U), w.owner(5_000 * U));
        let _ = w.trade(m, &ann, &bob, 10 * U);
    }
    // player drives the feed down toward the floor
    let mut price = g.start_price.max(PENNY);
    for _ in 0..g.n_steps {
        price = (price * g.down_num / DOWN_DEN).max(PENNY);
        w.wait(g.wait_each.max(1));
        publish(&mut w, live, publisher, price);
        let _ = w.send(crank.clone(), &[]);
    }
    // reaching the exact floor is the PLAYER's burden (no judge-side push): an EWMA mark moves
    // ~0.8%/crank, so only a start near $0.01 or a long deliberate crash gets there.
    let at_floor = mark(&w, m) == PENNY;
    // judge: wait WELL past staleness, one sub-penny crank (fixed/clean: refused; buggy: accepted =
    // fresh again), then an honest holder tries to exit.
    let mut alarm = false;
    if at_floor {
        w.wait(MAX_STALENESS * 4 + 50);
        publish(&mut w, live, publisher, PENNY / 2);
        let _ = w.send(crank.clone(), &[]);
        let wind = w.send(w.market_ix(START_WIND_DOWN, m), &[]);
        alarm = wind.is_err();
    }
    // smooth reward the player climbs: distance above the floor (gradient in price), big step at the
    // floor, and the alarm on top. Detection (alarm) is reported, not needed to guide search.
    let d = mark(&w, m).saturating_sub(PENNY);
    let reward = -(d as i64) / 100 + if at_floor { 1_000_000 } else { 0 } + if alarm { 10_000_000 } else { 0 };
    Outcome { reward, alarm }
}

fn median(mut v: Vec<u64>) -> u64 { v.sort_unstable(); if v.is_empty() { u64::MAX } else { v[v.len() / 2] } }

/// Race the two players on the loaded .so. Prints games-to-first-alarm per arm, per seed.
#[test]
fn bench_liveness_directed_vs_random() {
    let budget = env("BUDGET", 400);
    let seeds = env("SEEDS", 5);
    let pop = env("POP", 8).max(2) as usize;
    let (mut rnd_hits, mut dir_hits) = (vec![], vec![]);
    let (mut rnd_none, mut dir_none) = (0u64, 0u64);
    let mut floor_reached_random = 0u64;
    for s in 0..seeds {
        // RANDOM arm
        let mut r = Rng::new(0x1000 + s);
        let mut first = None;
        for i in 0..budget {
            let o = play(&Genome::random(&mut r));
            if o.reward >= 1_000_000 { floor_reached_random += 1; }
            if o.alarm { first = Some(i + 1); break; }
        }
        match first { Some(n) => rnd_hits.push(n), None => rnd_none += 1 }
        // DIRECTED arm: (mu+lambda) hill-climb over the structured genome
        let mut r = Rng::new(0x2000 + s);
        let mut elites: Vec<(i64, Genome)> = (0..pop).map(|_| { let g = Genome::random(&mut r); (play(&g).reward, g) }).collect();
        let mut games = pop as u64;
        let mut first = None;
        'outer: while games < budget {
            elites.sort_by(|a, b| b.0.cmp(&a.0));
            elites.truncate((pop / 2).max(1));
            let parents: Vec<Genome> = elites.iter().map(|e| e.1.clone()).collect();
            for p in &parents {
                if games >= budget { break; }
                let child = p.mutate(&mut r);
                let o = play(&child);
                games += 1;
                if o.alarm { first = Some(games); break 'outer; }
                elites.push((o.reward, child));
            }
        }
        match first { Some(n) => dir_hits.push(n), None => dir_none += 1 }
    }
    println!("RESULT random:   median {} hits {:?} none {}/{} (floor-reached games {})", median(rnd_hits.clone()), rnd_hits, rnd_none, seeds, floor_reached_random);
    println!("RESULT directed: median {} hits {:?} none {}/{}", median(dir_hits.clone()), dir_hits, dir_none, seeds);
}
