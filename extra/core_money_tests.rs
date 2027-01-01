
// ---- rows: one maker, its customers and others in one market, several ways to set it up ----

const K: u64 = 1_000 * U;

fn d(x: u64) -> String {
    format!("{:.0}", x as f64 / U as f64)
}

/// Contracts in the position now, rounded down.
fn worth(w: &World, o: &Owner, mkt: Address) -> u64 {
    let units = w.units(o, mkt) as u128;
    if units == 0 {
        return 0;
    }
    let long = w.of_position(o, mkt, "side") == 1;
    let (c, u) = if long { ("oiLong", "rawBasisLong") } else { ("oiShort", "rawBasisShort") };
    let (c, u) = (w.of_market(mkt, c) as u128, w.of_market(mkt, u) as u128);
    if u <= c { units as u64 } else { (units * c / u) as u64 }
}

/// Paid money and booked gain.
fn has(w: &World, o: &Owner, mkt: Address) -> u64 {
    w.money(o) + w.of_position(o, mkt, "posPnl")
}

/// One price step towards `to`, then every portfolio is settled twice, and who is broke is closed.
fn step(w: &mut World, mkt: Address, to: u64) -> bool {
    let old = w.of_market(mkt, "markPrice");
    let most = old * MAX_MOVE_BPS / 10_000;
    let next = to.clamp(old - most, old + most);
    w.prices_without_keeper(&[(mkt, next)]);
    for _ in 0..2 {
        for pfl in w.portfolios.clone() {
            if w.markets_of(pfl).is_empty() {
                continue;
            }
            if w.send(w.whole_portfolio_ix(vec![10], pfl), &[]).is_err() {
                let _ = w.send(w.whole_portfolio_ix(vec![12], pfl), &[]);
            }
        }
    }
    next == to || w.of_market(mkt, "status") != ACTIVE
}

#[derive(Clone, Copy, Debug)]
struct Plan {
    name: &'static str,
    /// What the maker has in all, and what of it lies in its portfolio.
    all: u64,
    inside: u64,
    /// The maker's rule: after this loss it closes its customers.
    stop: u64,
    /// Contracts of the pair of others, 0 for none.
    pair: u64,
    fee_bps: u64,
    buffer: u64,
    stay_bps: u64,
    guard: u64,
    /// The price goes there first and then here.
    way: [u64; 2],
    /// Another wallet takes over what it can of the customer.
    takes: bool,
    customer_money: u64,
}

impl Plan {
    fn of(name: &'static str) -> Plan {
        Plan { name, all: 50 * K, inside: 50 * K, stop: 8_500 * U, pair: 0, fee_bps: 10, buffer: 5 * K, stay_bps: 0,
            guard: 0, way: [PRICE, PRICE * 10], takes: false, customer_money: 4 * K }
    }
}

/// A customer holds 100 contracts ($10,000, a fifth of the maker's money) against the maker. Returns the maker's loss.
fn play(p: Plan) -> i64 {
    let mut w = World::new();
    let terms = Terms { im_bps: 2000, mm_bps: 1000, liq_fee_bps: 50, trade_fee_bps: p.fee_bps, max_staleness: 1500,
        min_bankruptcy_buffer_bps: p.stay_bps, ..w.terms() };
    let mkt = w.market_with(&terms);
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, mkt, p.buffer);
    let (maker, cust) = (w.owner(p.inside), w.owner(p.customer_money));
    w.trade(mkt, &cust, &maker, 100 * U).unwrap();
    let (mut put, mut others) = (0, vec![]);
    if p.pair > 0 {
        let each = p.pair * 100 * (2_000 + p.fee_bps) / 10_000 * U / U * U + U;
        let (bob, carl) = (w.owner(each), w.owner(each));
        put = 2 * each;
        w.trade(mkt, &carl, &bob, p.pair * U).unwrap();
        others = vec![bob, carl];
    }
    if p.takes {
        others.push(w.owner(30 * K));
        put += 30 * K;
    }
    let guard = (p.guard > 0).then(|| w.owner(p.guard));
    let outside = p.all - p.inside;
    let (mut stopped, mut note) = (false, String::new());
    for to in p.way {
        for _ in 0..600 {
            let there = step(&mut w, mkt, to);
            if let Some(g) = &guard {
                for o in &others {
                    let _ = w.takeover(mkt, o, g);
                }
            }
            if p.takes && w.units(&cust, mkt) > 0 {
                let _ = w.takeover(mkt, &cust, others.last().unwrap());
            }
            let maker_has = outside + has(&w, &maker, mkt);
            if !stopped && maker_has + p.stop <= p.all {
                stopped = true;
                let n = worth(&w, &cust, mkt).min(worth(&w, &maker, mkt));
                let r = if n > 0 { w.trade(mkt, &maker, &cust, n).map(|_| ()) } else { Ok(()) };
                note = format!("stop at price {}, customer had {} contracts ({:?}), maker still holds {}",
                    d(w.of_market(mkt, "markPrice")), d(n), r, d(worth(&w, &maker, mkt)));
            }
            if there || (w.units(&maker, mkt) == 0 && stopped) {
                break;
            }
        }
    }
    let m = outside + has(&w, &maker, mkt);
    let lost = p.all as i64 - m as i64;
    let theirs: u64 = others.iter().map(|o| has(&w, o, mkt)).sum();
    println!("ROW {}: maker {} -> {} (lost {:.1} %), others {} -> {}, customer {} -> {}, guard {} -> {}, buffer {} -> {}, \
        fees {}, status {}, price {}, held: maker {} customer {} others {}; {note}",
        p.name, d(p.all), d(m), lost as f64 * 100.0 / p.all as f64, d(put), d(theirs), d(p.customer_money),
        d(has(&w, &cust, mkt)), d(p.guard), d(guard.as_ref().map_or(0, |g| has(&w, g, mkt))), d(p.buffer),
        d(w.of_market(mkt, "bankruptcyBuffer")), d(w.of_market(mkt, "rewardAccrued")), w.of_market(mkt, "status"),
        d(w.of_market(mkt, "markPrice")), d(worth(&w, &maker, mkt)), d(worth(&w, &cust, mkt)),
        d(others.iter().map(|o| worth(&w, o, mkt)).sum()));
    w.check();
    lost
}

/// The same seven ways for a pair of this size. Each size is a test of its own, so they run side by side.
fn up_with(pair: u64, half: u8) {
    let base = Plan { pair, ..Plan::of("up.pair.all-inside") };
    if half == 0 {
        play(base);
        play(Plan { name: "up.pair.quarter-inside", inside: 12_500 * U, ..base });
        play(Plan { name: "up.pair.17pc-inside.stop-12pc", inside: 8_500 * U, stop: 6_000 * U, ..base });
    } else {
        play(Plan { name: "up.pair.fee-10pc", fee_bps: 1000, customer_money: 6 * K, ..base });
        play(Plan { name: "up.pair.guard", guard: 50 * K, ..base });
        play(Plan { name: "up.pair.big-buffer", buffer: 1_000 * K, stay_bps: 10_000, ..base });
    }
}

#[test]
fn rows_a_maker_up_100_0() {
    up_with(100, 0);
}

#[test]
fn rows_a_maker_up_100_1() {
    up_with(100, 1);
}

#[test]
fn rows_a_maker_up_400_0() {
    up_with(400, 0);
}

#[test]
fn rows_a_maker_up_400_1() {
    up_with(400, 1);
}

#[test]
fn rows_a_maker_up_1000_0() {
    up_with(1000, 0);
}

#[test]
fn rows_a_maker_up_1000_1() {
    up_with(1000, 1);
}

#[test]
fn rows_a_maker_up_alone() {
    let base = Plan::of("up.alone");
    play(base);
    play(Plan { name: "up.alone.quarter-inside", inside: 12_500 * U, ..base });
    play(Plan { name: "up.alone.17pc-inside.stop-12pc", inside: 8_500 * U, stop: 6_000 * U, ..base });
}

#[test]
fn rows_a_maker_takeover() {
    let base = Plan { way: [70 * U, 700 * U], customer_money: 2_050 * U, ..Plan::of("takeover.none") };
    play(base);
    play(Plan { name: "takeover.all-inside", takes: true, ..base });
    play(Plan { name: "takeover.quarter-inside", takes: true, inside: 12_500 * U, ..base });
    play(Plan { name: "takeover.17pc-inside.stop-12pc", takes: true, inside: 8_500 * U, stop: 6_000 * U, ..base });
}

#[test]
fn rows_a_maker_down() {
    let base = Plan { way: [PRICE, 20 * U], customer_money: 12 * K, ..Plan::of("down.alone") };
    play(base);
    for pair in [100, 1_000] {
        play(Plan { name: "down.pair.all-inside", pair, ..base });
        play(Plan { name: "down.pair.quarter-inside", pair, inside: 12_500 * U, ..base });
    }
}

/// After a bankruptcy emptied the maker's portfolio: who closes it, and can the maker pay in again?
#[test]
fn rows_an_emptied_portfolio() {
    let mut w = World::new();
    let terms = Terms { im_bps: 2000, mm_bps: 1000, ..w.terms() };
    let mkt = w.market_with(&terms);
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, mkt, 5 * K);
    let (maker, cust) = (w.owner(2_100 * U), w.owner(4 * K));
    w.trade(mkt, &cust, &maker, 100 * U).unwrap();
    while w.units(&maker, mkt) > 0 {
        step(&mut w, mkt, 200 * U);
    }
    println!("ROW emptied: price {}, maker money {}, buffer {}, status {}", d(w.of_market(mkt, "markPrice")),
        d(w.money(&maker)), d(w.of_market(mkt, "bankruptcyBuffer")), w.of_market(mkt, "status"));
    w.svm.set_account(maker.tok, { let mut a = w.svm.get_account(&maker.tok).unwrap();
        a.data[64..72].copy_from_slice(&(3 * K).to_le_bytes()); a }).unwrap();
    let r = w.send(w.pay_ix(DEPOSIT, maker.pfl, maker.kp.pubkey(), maker.tok, K), &[&maker.kp]);
    println!("ROW emptied.pay-in-first: {r:?}, a stranger closes it then: {:?}",
        w.send(w.close_emptied_ix(maker.pfl, cust.kp.pubkey()), &[]));
    let all = w.money(&maker);
    if all > 0 {
        println!("ROW emptied.take-out: {:?}", w.withdraw(&maker, all));
    }
    println!("ROW emptied.a-stranger-closes-it: {:?}", w.send(w.close_emptied_ix(maker.pfl, cust.kp.pubkey()), &[]));
}

/// The maker holds both sides up to the market's limit, and lends pieces of a side to customers.
#[test]
fn rows_a_full_market() {
    let mut w = World::new();
    let terms = Terms { im_bps: 2000, mm_bps: 1000, liq_fee_bps: 50, trade_fee_bps: 10, max_staleness: 1500,
        max_oi: 100 * U, ..w.terms() };
    let mkt = w.market_with(&terms);
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, mkt, 5 * K);
    let (l, s) = (w.owner(5 * K), w.owner(5 * K));
    w.trade(mkt, &l, &s, 100 * U).unwrap();
    let fees = |w: &World| d(w.of_market(mkt, "rewardAccrued"));
    println!("ROW full.start: open {}, fees {}, locked {} + {}, initial {}", d(w.of_market(mkt, "oiLong")), fees(&w),
        d(w.of_portfolio(l.pfl, "totalLockedMm")), d(w.of_portfolio(s.pfl, "totalLockedMm")),
        d(w.of_portfolio(l.pfl, "totalIm") + w.of_portfolio(s.pfl, "totalIm")));
    let (bob, carl) = (w.owner(50 * K), w.owner(50 * K));
    for n in [1, U, 100 * U] {
        println!("ROW full.others-open {n}: {:?}", w.trade(mkt, &bob, &carl, n));
    }
    let (a, b) = (w.owner(4 * K), w.owner(4 * K));
    println!("ROW full.customer-buys-60-from-long-side: {:?}", w.trade(mkt, &a, &l, 60 * U));
    println!("ROW full.customer-sells-30-to-short-side: {:?}", w.trade(mkt, &s, &b, 30 * U));
    let held = |w: &World| format!("open {}, long side {}, short side {}, customers {} and {}, fees {}",
        d(w.of_market(mkt, "oiLong")), d(worth(w, &l, mkt)), d(worth(w, &s, mkt)), d(worth(w, &a, mkt)),
        d(worth(w, &b, mkt)), d(w.of_market(mkt, "rewardAccrued")));
    println!("ROW full.after: {}; others open 1: {:?}", held(&w), w.trade(mkt, &bob, &carl, 1));
    println!("ROW full.customer-sells-back-60: {:?}", w.trade(mkt, &l, &a, 60 * U));
    println!("ROW full.customer-buys-back-30: {:?}", w.trade(mkt, &b, &s, 30 * U));
    println!("ROW full.end: {}; others open 1: {:?}", held(&w), w.trade(mkt, &bob, &carl, 1));
    // the price doubles: what both sides need
    while !step(&mut w, mkt, 140 * U) {}
    println!("ROW full.at-140: long side {} short side {} locked {} + {}", d(w.money(&l)), d(w.money(&s)),
        d(w.of_portfolio(l.pfl, "totalLockedMm")), d(w.of_portfolio(s.pfl, "totalLockedMm")));
}

/// Two ways into a full market: a broke customer, and a thin one.
#[test]
fn rows_a_full_market_gaps() {
    for thin in [false, true] {
        let mut w = World::new();
        let terms = Terms { im_bps: 2000, mm_bps: 1000, liq_fee_bps: 50, trade_fee_bps: 10, max_staleness: 1500,
            max_oi: 100 * U, ..w.terms() };
        let mkt = w.market_with(&terms);
        w.donate(DEPOSIT_BANKRUPTCY_BUFFER, mkt, 5 * K);
        let (l, s) = (w.owner(50 * K), w.owner(50 * K));
        w.trade(mkt, &l, &s, 100 * U).unwrap();
        let (a, bob, carl) = (w.owner(1_250 * U), w.owner(50 * K), w.owner(50 * K));
        w.trade(mkt, &a, &l, 60 * U).unwrap();
        if thin {
            w.prices_without_keeper(&[(mkt, 88 * U)]);
            w.refresh(a.pfl);
            let r = w.takeover(mkt, &a, &bob);
            println!("ROW gaps.thin: {r:?}, the other wallet holds {} of 60", d(worth(&w, &bob, mkt)));
        } else {
            w.prices_without_keeper(&[(mkt, 75 * U)]);
            let close = w.whole_portfolio_ix(vec![12], a.pfl);
            let open = w.trade_ix(mkt, &bob, &carl, 60 * U, 0);
            let r = w.send_all(&[close, open], &[&bob.kp, &carl.kp]);
            println!("ROW gaps.broke: {r:?}, others hold {}, open {}, long side {} short side {}", d(worth(&w, &bob, mkt)),
                d(w.of_market(mkt, "oiLong")), d(worth(&w, &l, mkt)), d(worth(&w, &s, mkt)));
        }
    }
}

/// A market for one pair only, a high smallest margin, and a price that is young for one slot.
#[test]
fn rows_settings_of_today() {
    let mut w = World::new();
    let base = Terms { im_bps: 2000, mm_bps: 1000, max_staleness: 1500, ..w.terms() };
    let one = w.market_with(&Terms { max_oi: 100 * U, ..base.clone() });
    let (maker, a, b, c) = (w.owner(50 * K), w.owner(4 * K), w.owner(4 * K), w.owner(4 * K));
    w.trade(one, &a, &maker, 100 * U).unwrap();
    println!("ROW one-pair: a second customer {:?}, others {:?}", w.trade(one, &b, &maker, U), w.trade(one, &b, &c, U));
    println!("ROW one-pair.cost: {} lamports for the account", w.svm.get_account(&one).unwrap().lamports);
    let high = w.market_with(&Terms { min_mm: 2_500 * U, ..base.clone() });
    let (small, rich) = (w.owner(100 * U), w.owner(50 * K));
    println!("ROW smallest-margin 2500: a customer with 100 buys 1: {:?}", w.trade(high, &small, &rich, U));
    let short = w.market_with(&Terms { max_staleness: 1, ..base.clone() });
    let (x, y) = (w.owner(4 * K), w.owner(4 * K));
    println!("ROW young-for-1: others open in the slot of a price {:?}", w.trade(short, &x, &y, U));
    w.wait(2);
    println!("ROW young-for-1: two slots later {:?}", w.trade(short, &x, &y, U));
    println!("ROW young-for-1: a stranger starts the wind-down {:?}", w.send(w.market_ix(START_WIND_DOWN, short), &[]));
}

/// A DEX on another coin: whoever does not hold that coin.
#[test]
fn rows_another_coin() {
    let mut w = World::new();
    let mkt = w.market();
    let (none, rich) = (w.owner(U), w.owner(1_000 * U));
    w.withdraw(&none, U).unwrap();
    let usdc = Address::new_unique();
    let data = make_spl_mint(6, 100_000_000 * U, &w.admin.pubkey());
    w.svm.set_account(usdc, Account { lamports: 10_000_000, data, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    let tok = create_tok_acc(&mut w.svm, &usdc, &none.kp.pubkey(), 50 * K);
    for op in [DEPOSIT, DEPOSIT_BANKRUPTCY_BUFFER, DEPOSIT_CROSS_MARGIN_BUFFER] {
        let place = if op == DEPOSIT { none.pfl } else { mkt };
        println!("ROW coin.pay-in-with-dollars op {op}: {:?}", w.send(w.pay_ix(op, place, none.kp.pubkey(), tok, K), &[&none.kp]));
    }
    println!("ROW coin.trade-without: {:?}", w.trade(mkt, &none, &rich, 1));
    let some = w.owner(11 * U);
    println!("ROW coin.11-got-out: buys 1 contract of 100: {:?}", w.trade(mkt, &some, &rich, U));
}

// ---- second part: how small a pair may be, leaving after a cut, a portfolio after its end, a coin behind a front ----

/// Small pairs beside a maker with everything inside, and with a quarter.
fn small_pairs(inside: u64) {
    for pair in [5, 10, 25, 50] {
        play(Plan { pair, inside, ..Plan::of(if inside == 50 * K { "small.all-inside" } else { "small.quarter-inside" }) });
    }
}

#[test]
fn rows_b_small_pairs_all() {
    small_pairs(50 * K);
}

#[test]
fn rows_b_small_pairs_quarter() {
    small_pairs(12_500 * U);
}

/// The maker is long against a short customer. A pair beside them: the short one goes broke and the long side is cut.
/// Then the customer leaves: the maker has to take the other side of what is left. Then the price runs on.
fn leaves(name: &str, pair: u64, inside: u64, leave_at: u64, stop: u64) {
    let mut w = World::new();
    let terms = Terms { im_bps: 2000, mm_bps: 1000, liq_fee_bps: 50, trade_fee_bps: 10, max_staleness: 1500, ..w.terms() };
    let mkt = w.market_with(&terms);
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, mkt, 5 * K);
    let (maker, cust) = (w.owner(inside), w.owner(30 * K));
    w.trade(mkt, &maker, &cust, 100 * U).unwrap();
    let mut others = vec![];
    if pair > 0 {
        let each = pair * 100 * 2_010 / 10_000 * U + U;
        let (bob, carl) = (w.owner(each), w.owner(each));
        w.trade(mkt, &carl, &bob, pair * U).unwrap();
        others = vec![bob, carl];
    }
    while !step(&mut w, mkt, leave_at) {}
    let before = worth(&w, &maker, mkt);
    let r = w.trade(mkt, &cust, &maker, 100 * U).map(|_| ());
    let mut note = format!("at {} the maker held {} long, the customer leaves with all 100: {r:?}", d(leave_at), d(before));
    if r.is_err() {
        let most = (1..100).rev().find(|n| w.trade(mkt, &cust, &maker, n * U).is_ok());
        note += &format!(", in one piece it gets out {most:?}");
    }
    note += &format!(", then the maker holds {} (long {})", d(worth(&w, &maker, mkt)), w.of_position(&maker, mkt, "side") == 1);
    for _ in 0..600 {
        if step(&mut w, mkt, PRICE * 10) || w.units(&maker, mkt) == 0 {
            break;
        }
    }
    let m = 50 * K - inside + has(&w, &maker, mkt);
    println!("ROW leaves.{name}: pair {pair}, maker 50000 -> {} (lost {:.1} %), others {}, customer 30000 -> {}, price {}; {note}; stop {stop}",
        d(m), (1.0 - m as f64 / (50 * K) as f64) * 100.0,
        d(others.iter().map(|o| has(&w, o, mkt)).sum()), d(has(&w, &cust, mkt)), d(w.of_market(mkt, "markPrice")));
}

#[test]
fn rows_b_leaves() {
    for pair in [0, 100, 1_000] {
        leaves("all-inside", pair, 50 * K, 125 * U, 0);
        leaves("quarter-inside", pair, 12_500 * U, 125 * U, 0);
    }
    for at in [150, 200, 250] {
        leaves("quarter-inside", 1_000, 12_500 * U, at * U, 0);
        leaves("quarter-inside", 0, 12_500 * U, at * U, 0);
    }
}

/// A portfolio that a bankruptcy emptied: a stranger comes first, or the maker pays in and goes on.
#[test]
fn rows_b_after_its_end() {
    for stranger_first in [true, false] {
        let mut w = World::new();
        let terms = Terms { im_bps: 2000, mm_bps: 1000, ..w.terms() };
        let mkt = w.market_with(&terms);
        w.donate(DEPOSIT_BANKRUPTCY_BUFFER, mkt, 5 * K);
        let (maker, cust, far) = (w.owner(2_100 * U), w.owner(4 * K), w.owner(50 * K));
        w.trade(mkt, &cust, &maker, 100 * U).unwrap();
        w.trade(mkt, &far, &cust, 100 * U).unwrap();
        while w.units(&maker, mkt) > 0 {
            step(&mut w, mkt, 200 * U);
        }
        let close = w.close_emptied_ix(maker.pfl, cust.kp.pubkey());
        if stranger_first {
            println!("ROW after-its-end: a stranger closes the emptied portfolio: {:?}", w.send(close.clone(), &[]));
        }
        let more = create_tok_acc(&mut w.svm, &w.mint, &maker.kp.pubkey(), 5 * K);
        let r = w.send(w.pay_ix(DEPOSIT, maker.pfl, maker.kp.pubkey(), more, 3 * K), &[&maker.kp]).map(|_| ());
        println!("ROW after-its-end: the maker pays in (stranger first {stranger_first}): {r:?}");
        if r.is_ok() {
            println!("ROW after-its-end: with money in it a stranger closes it: {:?}", w.send(close, &[]));
            let dead = w.send(w.clear_ix(mkt, far.pfl), &[]).map(|_| ());
            let fresh = w.owner(5 * K);
            println!("ROW after-its-end: clears the dead side {dead:?}, the maker sells again: {:?}", w.trade(mkt, &fresh, &maker, 10 * U));
        }
    }
}

/// A DEX on a coin of a front: dollars in, coins minted, paid into the Core, and back. The front's key stands for its program.
#[test]
fn rows_b_a_coin_behind_a_front() {
    let mut w = World::new();
    let front = w.admin.insecure_clone(); // the coin's mint authority here
    let mkt = w.market();
    let usdc = Address::new_unique();
    let data = make_spl_mint(6, 100_000_000 * U, &Keypair::new().pubkey());
    w.svm.set_account(usdc, Account { lamports: 10_000_000, data, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    let user = Keypair::new();
    let dollars = create_tok_acc(&mut w.svm, &usdc, &user.pubkey(), K);
    let chest = create_tok_acc(&mut w.svm, &usdc, &front.pubkey(), 0);
    let till = create_tok_acc(&mut w.svm, &w.mint, &front.pubkey(), 0);
    let pfl = create_prog_acc_kp(&mut w.svm, &w.core, size("Portfolio") + MAX_LEGS * size("Leg"));
    w.send(w.new_portfolio_ix(pfl.pubkey(), front.pubkey()), &[&pfl, &front]).unwrap();
    let token = |op: u8, amount: u64, a: Address, b: Address, who: Address| Instruction {
        program_id: TOKEN_PROGRAM_ID,
        accounts: vec![AccountMeta::new(a, false), AccountMeta::new(b, false), AccountMeta::new_readonly(who, true)],
        data: [&[op][..], &amount.to_le_bytes()].concat(),
    };
    let coin = w.mint;
    let amount = 500 * U;
    let plain = w.owner(amount);
    let r = w.withdraw(&plain, amount);
    println!("ROW front.core-alone: take out {r:?}");
    let back = w.pay_ix(DEPOSIT, plain.pfl, plain.kp.pubkey(), plain.tok, amount);
    println!("ROW front.core-alone: pay in {:?}", w.send(back, &[&plain.kp]));
    let pay_in = [token(3, amount, dollars, chest, user.pubkey()), token(7, amount, coin, till, front.pubkey()),
        w.pay_ix(DEPOSIT, pfl.pubkey(), front.pubkey(), till, amount)];
    println!("ROW front.pay-in: {:?}", w.send_all(&pay_in, &[&user, &front]));
    println!("ROW front.pay-in: chest {}, till {}, portfolio {}", d(token_amount(&w.svm, &chest)), d(token_amount(&w.svm, &till)),
        d(w.of_portfolio(pfl.pubkey(), "capital")));
    let pay_out = [w.pay_ix(WITHDRAW, pfl.pubkey(), front.pubkey(), till, amount), token(8, amount, till, coin, front.pubkey()),
        token(3, amount, chest, dollars, front.pubkey())];
    println!("ROW front.pay-out: {:?}", w.send_all(&pay_out, &[&front]));
    println!("ROW front.pay-out: chest {}, till {}, user {}", d(token_amount(&w.svm, &chest)), d(token_amount(&w.svm, &till)),
        d(token_amount(&w.svm, &dollars)));
    let _ = mkt;
}

/// A market that a stranger makes in the same DEX, with a fee: who gets the fees that two of the front's own portfolios pay there.
#[test]
fn rows_b_a_strangers_market() {
    let mut w = World::new();
    let stranger = Keypair::new();
    w.svm.airdrop(&stranger.pubkey(), 1_000_000_000).unwrap();
    let terms = Terms { im_bps: 2000, mm_bps: 1000, trade_fee_bps: 1000, reward_recipient: stranger.pubkey(), ..w.terms() };
    let mkt = w.market_with(&terms);
    let (a, b) = (w.owner(10 * K), w.owner(10 * K));
    w.trade(mkt, &a, &b, 100 * U).unwrap();
    let tok = create_tok_acc(&mut w.svm, &w.mint, &stranger.pubkey(), 0);
    let accrued = w.of_market(mkt, "rewardAccrued");
    let ix = ix_claim_reward(w.core, w.dex, mkt, stranger.pubkey(), tok, w.mint, w.vault, TOKEN_PROGRAM_ID, accrued);
    let r = w.send(ix, &[&stranger]);
    println!("ROW strangers-market: fees {}, the stranger claims {r:?} and has {} coins", d(accrued), d(token_amount(&w.svm, &tok)));
}

// ---- third part: the price key waits at the maker's stop, and what then ends the wait ----

#[derive(Clone, Copy, PartialEq, Debug)]
enum Then {
    /// No price comes any more: the market ends, by calls that nobody signs.
    End,
    /// The maker takes out all that its position does not need for its initial margin, and the price goes on.
    LetGo,
}

/// Like `play`, but after the stop the price stands while the maker still holds a position. `first`: what sets it up.
fn waits(name: &str, pair: u64, takes: bool, leave_at: Option<u64>, then: Then) {
    let mut w = World::new();
    let terms = Terms { im_bps: 2000, mm_bps: 1000, liq_fee_bps: 50, trade_fee_bps: 10, max_staleness: 1500, ..w.terms() };
    let mkt = w.market_with(&terms);
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, mkt, 5 * K);
    let all = 50 * K;
    let (maker, cust) = (w.owner(all), w.owner(if takes { 2_050 * U } else { 30 * K }));
    // the customer is long, and short where it leaves early
    let r = if leave_at.is_some() { w.trade(mkt, &maker, &cust, 100 * U) } else { w.trade(mkt, &cust, &maker, 100 * U) };
    r.unwrap();
    let mut others = vec![];
    let mut put = 0;
    if pair > 0 {
        let each = pair * 100 * 2_010 / 10_000 * U + U;
        let (bob, carl) = (w.owner(each), w.owner(each));
        w.trade(mkt, &carl, &bob, pair * U).unwrap();
        others = vec![bob, carl];
        put = 2 * each;
    }
    if takes {
        others.push(w.owner(30 * K));
        put += 30 * K;
        while !step(&mut w, mkt, 70 * U) {
            if w.units(&cust, mkt) > 0 {
                let _ = w.takeover(mkt, &cust, &others[0]);
            }
        }
    }
    if let Some(at) = leave_at {
        while !step(&mut w, mkt, at) {}
        w.trade(mkt, &cust, &maker, 100 * U).unwrap();
    }
    let (mut outside, mut steps, mut note) = (0, 0, String::new());
    let mut let_go = false;
    for _ in 0..700 {
        let there = step(&mut w, mkt, PRICE * 10);
        steps += 1;
        let has_now = outside + has(&w, &maker, mkt);
        if has_now + 8_500 * U <= all && !let_go {
            let n = worth(&w, &cust, mkt).min(worth(&w, &maker, mkt));
            if n > 0 && leave_at.is_none() {
                w.trade(mkt, &maker, &cust, n).unwrap();
            }
            note = format!("stop after {steps} steps at price {}, maker has {} and still holds {}",
                d(w.of_market(mkt, "markPrice")), d(has_now), d(worth(&w, &maker, mkt)));
            if w.units(&maker, mkt) == 0 || then == Then::End {
                break;
            }
            w.refresh(maker.pfl);
            let spare = w.money(&maker).saturating_sub(w.of_portfolio(maker.pfl, "totalIm"));
            let r = w.withdraw(&maker, spare).map(|_| ());
            note += &format!(", takes out {}: {r:?}", d(spare));
            outside = if r.is_ok() { spare } else { 0 };
            let_go = true;
        }
        if there || w.units(&maker, mkt) == 0 {
            break;
        }
    }
    if then == Then::End && w.units(&maker, mkt) > 0 {
        w.wait(1_501);
        let r14 = w.send(w.market_ix(START_WIND_DOWN, mkt), &[]).map(|_| ());
        for _ in 0..3 {
            for pfl in w.portfolios.clone() {
                let _ = w.send(w.whole_portfolio_ix(vec![10], pfl), &[]);
                let _ = w.send(w.clear_ix(mkt, pfl), &[]);
            }
        }
        w.wait(1);
        let r16 = w.send(w.market_ix(RESOLVE, mkt), &[]).map(|_| ());
        for pfl in w.portfolios.clone() {
            if w.position(pfl, mkt).is_some() {
                let _ = w.send(w.claim_ix(mkt, pfl), &[]);
            }
        }
        note += &format!("; wind-down {r14:?}, resolve {r16:?}");
        outside = w.money(&maker);
        note += &format!(", the maker takes out {}: {:?}", d(outside), w.withdraw(&maker, outside).map(|_| ()));
    }
    let m = outside + has(&w, &maker, mkt);
    println!("ROW waits.{name}.{then:?}: pair {pair}, maker 50000 -> {} (lost {:.1} %), others {} -> {}, customer -> {}, buffer {}, \
        status {}, price {}; {note}", d(m), (1.0 - m as f64 / all as f64) * 100.0, d(put),
        d(others.iter().map(|o| has(&w, o, mkt)).sum()), d(has(&w, &cust, mkt)), d(w.of_market(mkt, "bankruptcyBuffer")),
        w.of_market(mkt, "status"), d(w.of_market(mkt, "markPrice")));
    w.check();
}

fn waits_all(then: Then) {
    waits("alone", 0, false, None, then);
    for pair in [25, 100, 400, 1_000] {
        waits("pair", pair, false, None, then);
    }
    waits("takeover", 0, true, None, then);
    for pair in [100, 1_000] {
        waits("customer-leaves", pair, false, Some(125 * U), then);
    }
}

#[test]
fn rows_c_waits_then_end() {
    waits_all(Then::End);
}

#[test]
fn rows_c_waits_then_let_go() {
    waits_all(Then::LetGo);
}

/// A full market: two customers close with each other and two others open, in one transaction. And a customer who is closed broke.
#[test]
fn rows_c_a_full_market_again() {
    let start = || {
        let mut w = World::new();
        let terms = Terms { im_bps: 2000, mm_bps: 1000, liq_fee_bps: 50, trade_fee_bps: 10, max_staleness: 1500,
            max_oi: 100 * U, ..w.terms() };
        let mkt = w.market_with(&terms);
        w.donate(DEPOSIT_BANKRUPTCY_BUFFER, mkt, 5 * K);
        let (l, s) = (w.owner(25 * K), w.owner(25 * K));
        w.trade(mkt, &l, &s, 100 * U).unwrap();
        let (ann, bob) = (w.owner(1_010 * U), w.owner(1_010 * U));
        w.trade(mkt, &ann, &l, 50 * U).unwrap();
        w.trade(mkt, &s, &bob, 50 * U).unwrap();
        (w, mkt, l, s, ann, bob)
    };
    let (mut w, mkt, _l, _s, ann, bob) = start();
    let (x, y) = (w.owner(5 * K), w.owner(5 * K));
    let leave = w.trade_ix(mkt, &bob, &ann, 50 * U, 0);
    let enter = w.trade_ix(mkt, &x, &y, 50 * U, 0);
    println!("ROW full2.two-customers-make-room: {:?}", w.send_all(&[leave], &[&bob.kp, &ann.kp]));
    println!("ROW full2.two-others-open: {:?}, hold {}", w.send_all(&[enter], &[&x.kp, &y.kp]), d(worth(&w, &x, mkt)));
    let (mut w, mkt, l, s, ann, bob) = start();
    while !step(&mut w, mkt, 125 * U) {}
    println!("ROW full2.a-broke-customer: long side {} short side {} ann {} bob {}", d(worth(&w, &l, mkt)), d(worth(&w, &s, mkt)),
        d(worth(&w, &ann, mkt)), d(worth(&w, &bob, mkt)));
}

// ---- fourth part: a pair alone and the bankruptcy buffer; a broke portfolio with a second market ----

/// Two wallets, no maker. The price rises by a quarter and everybody is settled at every step.
#[test]
fn rows_d_a_pair_and_the_buffer() {
    for pair in [100, 1_000, 5_000, 20_000] {
        for money_bps in [2_011, 2_060] {
            let mut w = World::new();
            let terms = Terms { im_bps: 2000, mm_bps: 1000, liq_fee_bps: 50, trade_fee_bps: 10, max_staleness: 1500, ..w.terms() };
            let mkt = w.market_with(&terms);
            w.donate(DEPOSIT_BANKRUPTCY_BUFFER, mkt, 5 * K);
            let (bob, carl) = (w.owner(pair * money_bps * U / 100), w.owner(pair * money_bps * U / 100));
            w.trade(mkt, &carl, &bob, pair * U).unwrap();
            let put = w.money(&bob) + w.money(&carl) + w.of_market(mkt, "rewardAccrued");
            while !step(&mut w, mkt, 125 * U) && w.units(&bob, mkt) > 0 {}
            println!("ROW buffer: pair {pair}, each {} bps: wallets {} -> {}, buffer 5000 -> {}, fees {}, status {}", money_bps, d(put),
                d(has(&w, &bob, mkt) + has(&w, &carl, mkt)), d(w.of_market(mkt, "bankruptcyBuffer")),
                d(w.of_market(mkt, "rewardAccrued")), w.of_market(mkt, "status"));
            w.check();
        }
    }
}

/// Bob is broke here, and holds a losing position in a market of his own whose price is old.
#[test]
fn rows_d_broke_beside_an_old_price() {
    let mut w = World::new();
    let terms = Terms { im_bps: 2000, mm_bps: 1000, liq_fee_bps: 50, max_staleness: 1500, ..w.terms() };
    let mkt = w.market_with(&terms);
    let own = w.market_with(&Terms { max_staleness: 100, ..terms.clone() });
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, mkt, 5 * K);
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, own, K);
    let (bob, carl, dave) = (w.owner(2_100 * U), w.owner(30 * K), w.owner(30 * K));
    w.trade(mkt, &carl, &bob, 100 * U).unwrap();
    w.trade(own, &bob, &dave, 2 * U).unwrap();
    w.prices_without_keeper(&[(mkt, PRICE), (own, 70 * U)]);
    let both = w.markets.clone();
    w.markets.retain(|m| *m == mkt);
    w.prices_without_keeper(&[(mkt, 130 * U)]);
    w.markets = both;
    println!("ROW old-price: closes the broke one: {:?}", w.send(w.whole_portfolio_ix(vec![12], bob.pfl), &[]));
    println!("ROW old-price: ends the other market first: {:?}", w.send(w.market_ix(START_WIND_DOWN, own), &[]));
    println!("ROW old-price: closes the broke one again: {:?}, holds {}", w.send(w.whole_portfolio_ix(vec![12], bob.pfl), &[]),
        d(worth(&w, &bob, mkt)));
}

// ---- fifth part: the maker also stops when its position is worth more than half of its money, and then hands the position to a second portfolio ----

/// `hand`: the maker gives its whole position to a second portfolio that holds the initial margin only. Otherwise it takes its spare money out, as `LetGo`.
fn hands_over(name: &str, pair: u64, takes: bool, leave_at: Option<u64>, hand: bool) {
    let mut w = World::new();
    let terms = Terms { im_bps: 2000, mm_bps: 1000, liq_fee_bps: 50, trade_fee_bps: 10, max_staleness: 1500, ..w.terms() };
    let mkt = w.market_with(&terms);
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, mkt, 5 * K);
    let all = 50 * K;
    let (maker, cust) = (w.owner(all), w.owner(if takes { 2_050 * U } else { 30 * K }));
    let r = if leave_at.is_some() { w.trade(mkt, &maker, &cust, 100 * U) } else { w.trade(mkt, &cust, &maker, 100 * U) };
    r.unwrap();
    let mut others = vec![];
    let mut put = 0;
    if pair > 0 {
        let each = pair * 100 * 2_010 / 10_000 * U + U;
        let (bob, carl) = (w.owner(each), w.owner(each));
        w.trade(mkt, &carl, &bob, pair * U).unwrap();
        others = vec![bob, carl];
        put = 2 * each;
    }
    if takes {
        others.push(w.owner(30 * K));
        put += 30 * K;
        while !step(&mut w, mkt, 70 * U) {
            if w.units(&cust, mkt) > 0 {
                let _ = w.takeover(mkt, &cust, &others[0]);
            }
        }
    }
    if let Some(at) = leave_at {
        while !step(&mut w, mkt, at) {}
        w.trade(mkt, &cust, &maker, 100 * U).unwrap();
    }
    let (mut second, mut outside, mut note, mut stopped) = (None, 0, String::new(), false);
    for _ in 0..700 {
        let there = step(&mut w, mkt, PRICE * 10);
        let price = w.of_market(mkt, "markPrice");
        let has_now = has(&w, &maker, mkt);
        let worth_now = worth(&w, &maker, mkt) * (price / 1_000) / (U / 1_000);
        if !stopped && (has_now + 8_500 * U <= all || 2 * worth_now > has_now) {
            stopped = true;
            let n = worth(&w, &cust, mkt).min(worth(&w, &maker, mkt));
            if n > 0 && leave_at.is_none() {
                w.trade(mkt, &maker, &cust, n).unwrap();
            }
            let n = worth(&w, &maker, mkt);
            note = format!("stop at price {}, maker has {} and holds {}", d(price), d(has(&w, &maker, mkt)), d(n));
            if w.units(&maker, mkt) == 0 {
                break;
            }
            w.refresh(maker.pfl);
            if hand {
                let value = n * (price / 1_000) / (U / 1_000);
                let give = value / 5 + value / 1_000 + U;
                w.withdraw(&maker, give).unwrap();
                let other = w.owner(give);
                let r = w.trade(mkt, &maker, &other, n).map(|_| ());
                note += &format!(", hands over with {}: {r:?}, holds {}", d(give), d(worth(&w, &maker, mkt)));
                let next = w.owner(5 * K);
                let r = w.trade(mkt, &next, &maker, 10 * U).map(|_| ());
                note += &format!(", sells 10 to a new customer: {r:?}");
                let r = w.trade(mkt, &maker, &next, 10 * U).map(|_| ());
                note += &format!(", buys them back: {r:?}");
                second = Some(other);
            } else {
                let spare = w.money(&maker).saturating_sub(w.of_portfolio(maker.pfl, "totalIm"));
                w.withdraw(&maker, spare).unwrap();
                outside = spare;
            }
        }
        if there {
            break;
        }
    }
    let m = outside + has(&w, &maker, mkt) + second.as_ref().map_or(0, |o| has(&w, o, mkt));
    println!("ROW hands.{name}.{}: pair {pair}, maker 50000 -> {} (lost {:.1} %), others {} -> {}, buffer {}, status {}, price {}; {note}",
        if hand { "hand-over" } else { "let-go" }, d(m), (1.0 - m as f64 / all as f64) * 100.0, d(put),
        d(others.iter().map(|o| has(&w, o, mkt)).sum()), d(w.of_market(mkt, "bankruptcyBuffer")), w.of_market(mkt, "status"),
        d(w.of_market(mkt, "markPrice")));
    w.check();
}

#[test]
fn rows_e_hand_over() {
    for hand in [true, false] {
        for pair in [25, 100, 400, 1_000, 5_000] {
            hands_over("pair", pair, false, None, hand);
        }
        hands_over("takeover", 0, true, None, hand);
        for pair in [100, 1_000, 5_000] {
            hands_over("customer-leaves", pair, false, Some(125 * U), hand);
        }
    }
}
