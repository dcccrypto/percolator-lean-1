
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
