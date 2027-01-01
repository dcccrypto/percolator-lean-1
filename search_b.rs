//! Search-based test of a stated liveness rule of the EwmaOracle: an honest holder of a market on
//! a sub-$0.01 token must still be able to wind it down. The rule is enforced by one guard in
//! `Percolator/Oracle/Impl/Ewma.lean` (public issue #497, closed/merged). This module measures how
//! many games a RANDOM player vs a DIRECTED player need before the independent judge (the chain's
//! own wind-down call) refuses an exit that should be allowed. Loaded .so decides clean vs variant.
//!
//! Detection (judge, shares no code with the player): drive the mark to the $0.01 floor, keep a
//! FRESH sub-penny feed and crank past MAX_STALENESS, then call START_WIND_DOWN. On fixed code the
//! floor cranks are refused, the market goes stale, wind-down SUCCEEDS. On the reverted code the
//! floor cranks are accepted, the market never goes stale, wind-down FAILS forever = a liveness
//! alarm: an honest party cannot exit.
use super::*;
use crate::new_market::{market_without_price, Terms};
use crate::world::*;
use crate::ewma_crank_tests::{publish, init_data, EWO_SIZE};

const CUSTOM: u8 = 0;
const PENNY: u64 = 10_000; // $0.01 in 1e-6 units (BPS_DEN)

fn env(name: &str, or: u64) -> u64 { std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(or) }

/// A small, deterministic RNG (splitmix64) so a game replays.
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

/// The player's genome: a structured, low-dimensional action vector with locality, so hill-climb
/// has purchase (a bare game seed would not — the game is a hash of it).
#[derive(Clone)]
struct Genome {
    start_price: u64, // initial published feed price (1e-6 units): $0.005 .. ~$1000
    n_steps: u64,     // number of feed-update + crank cycles (1..40)
    down_num: u64,    // each step multiplies the published price by down_num/down_den
    wait_each: u64,   // slots waited between cranks (1..8)
    open_pos: u64,    // 0/1: open a position so there is something to wind down
    final_wait: u64,  // extra slots before the wind-down attempt (0..MAX_STALENESS*2)
}
const DOWN_DEN: u64 = 1000;

impl Genome {
    fn random(r: &mut Rng) -> Genome {
        Genome {
            start_price: 5_000 + r.below(1_000_000_000), // $0.005 .. ~$1000
            n_steps: 1 + r.below(40),
            down_num: 500 + r.below(600), // 0.5x .. 1.1x per step
            wait_each: 1 + r.below(8),
            open_pos: r.below(2),
            final_wait: r.below(4 * MAX_STALENESS),
        }
    }
    fn mutate(&self, r: &mut Rng) -> Genome {
        let mut g = self.clone();
        match r.below(6) {
            0 => { let d = 1 + r.below(g.start_price / 2 + 1); g.start_price = if r.below(2) == 0 { g.start_price.saturating_sub(d).max(1) } else { g.start_price + d }; }
            1 => { g.n_steps = (g.n_steps as i64 + (r.below(7) as i64 - 3)).clamp(1, 60) as u64; }
            2 => { g.down_num = (g.down_num as i64 + (r.below(201) as i64 - 100)).clamp(200, 1200) as u64; }
            3 => { g.wait_each = (g.wait_each as i64 + (r.below(5) as i64 - 2)).clamp(1, 12) as u64; }
            4 => { g.open_pos ^= 1; }
            _ => { g.final_wait = (g.final_wait as i64 + (r.below(201) as i64 - 100)).max(0) as u64; }
        }
        g
    }
}

/// Outcome of one game: `reward` (a smooth signal the player climbs) and `alarm` (the independent
/// judge firing — NOT used to guide the search, only to report detection).
struct Outcome { reward: i64, alarm: bool }

fn play(g: &Genome) -> Outcome {
    let mut w = World::new();
    let ewo = Address::new_unique();
    w.svm.add_program(ewo, &elf("ewma_oracle.so")).unwrap();
    let publisher = Address::new_unique();
    let live = create_prog_acc(&mut w.svm, &publisher, 32);
    let kp = create_prog_acc_kp(&mut w.svm, &ewo, EWO_SIZE);
    let cfg = kp.pubkey();
    let (pda, _) = Address::find_program_address(&[b"ewma", cfg.as_ref()], &ewo);
    let funding_cfg = pack_funding_cfg(100, 500, 80, 1000);
    let terms = Terms { trade_fee_bps: 20, max_move_bps: 80, funding_cfg, ..w.terms() };
    let m = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, pda, &terms);
    w.markets.push(m);
    publish(&mut w, live, publisher, g.start_price.max(1));
    let data = init_data(CUSTOM, [300, 60, 10_000, 10_000, 10_000], [0; 32]);
    let init = Instruction { program_id: ewo, data, accounts: vec![
        AccountMeta::new(cfg, true),
        AccountMeta::new_readonly(pda, false),
        AccountMeta::new_readonly(w.core, false),
        AccountMeta::new_readonly(m, false),
        AccountMeta::new_readonly(live, false),
    ] };
    if w.send(init, &[&kp]).is_err() { return Outcome { reward: i64::MIN, alarm: false }; }
    let crank = Instruction { program_id: ewo, data: vec![1, CUSTOM], accounts: vec![
        AccountMeta::new(cfg, false),
        AccountMeta::new(m, false),
        AccountMeta::new_readonly(live, false),
        AccountMeta::new_readonly(pda, false),
        AccountMeta::new_readonly(w.core, false),
    ] };
    w.wait(1);
    let _ = w.send(crank.clone(), &[]);
    if g.open_pos == 1 {
        let (ann, bob) = (w.owner(5_000 * U), w.owner(5_000 * U));
        let _ = w.trade(m, &ann, &bob, 10 * U);
    }
    // drive the feed down per the genome
    let mut price = g.start_price.max(1);
    for _ in 0..g.n_steps {
        price = (price * g.down_num / DOWN_DEN).max(1);
        w.wait(g.wait_each.max(1));
        publish(&mut w, live, publisher, price);
        let _ = w.send(crank.clone(), &[]);
    }
    let mark = w.of_market(m, "markPrice");
    // keep a fresh sub-penny feed and crank past the staleness horizon, then try to exit
    let mut reached_floor = mark <= PENNY;
    for _ in 0..(g.final_wait / 10 + 1) {
        w.wait(10);
        publish(&mut w, live, publisher, PENNY / 2);
        let _ = w.send(crank.clone(), &[]);
        if w.of_market(m, "markPrice") <= PENNY { reached_floor = true; }
    }
    // the judge: an honest holder tries to wind the market down. On fixed code this is allowed once
    // the market has gone stale; if the mark is pinned at the floor by ever-fresh cranks it is not.
    let wind = w.send(w.market_ix(START_WIND_DOWN, m), &[]);
    let alarm = reached_floor && wind.is_err();
    // smooth reward the player climbs: get to the floor (gradient in price), then pin it there
    let mark_now = w.of_market(m, "markPrice");
    let dist = (mark_now.max(PENNY) - PENNY) as i64; // 0 at/under floor
    let reward = -dist / 100 + if reached_floor { 100_000 } else { 0 } + if alarm { 1_000_000 } else { 0 };
    Outcome { reward, alarm }
}

fn median(mut v: Vec<u64>) -> u64 { v.sort_unstable(); if v.is_empty() { u64::MAX } else { v[v.len() / 2] } }

/// Race the two players on the loaded .so. Prints games-to-first-alarm per arm, per seed.
#[test]
fn bench_liveness_directed_vs_random() {
    let budget = env("BUDGET", 400);
    let seeds = env("SEEDS", 5);
    let pop = env("POP", 8).max(2);
    let (mut rnd_hits, mut dir_hits) = (vec![], vec![]);
    let mut rnd_none = 0u64;
    let mut dir_none = 0u64;
    for s in 0..seeds {
        // RANDOM arm
        let mut r = Rng::new(0x1000 + s);
        let mut first = None;
        for i in 0..budget {
            if play(&Genome::random(&mut r)).alarm { first = Some(i + 1); break; }
        }
        match first { Some(n) => rnd_hits.push(n), None => rnd_none += 1 }
        // DIRECTED arm: (mu+lambda) hill-climb over the structured genome
        let mut r = Rng::new(0x2000 + s);
        let mut elites: Vec<(i64, Genome)> = (0..pop).map(|_| { let g = Genome::random(&mut r); (play(&g).reward, g) }).collect();
        let mut games = pop;
        let mut first = None;
        'outer: while games < budget {
            elites.sort_by(|a, b| b.0.cmp(&a.0));
            elites.truncate((pop as usize / 2).max(1));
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
    println!("RESULT random: median {} hits {:?} none {}/{}", median(rnd_hits.clone()), rnd_hits, rnd_none, seeds);
    println!("RESULT directed: median {} hits {:?} none {}/{}", median(dir_hits.clone()), dir_hits, dir_none, seeds);
}
