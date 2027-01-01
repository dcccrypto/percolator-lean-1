
// ---- rows: what our track does in Core, on upstream's own file ----

fn rows_say(name: &str, ok: bool, got: String) {
    println!("ROW {} {name}: {got}", if ok { "AS-READ" } else { "OTHER" });
}

/// Op 0 knows two kinds of DEX, and a wallet needs nobody's signature for a portfolio.
#[test]
fn rows_kinds_of_dex() {
    let mut w = World::new();
    let before = (w.dex, w.vault);
    for flags in [0u8, 1, 2, 3] {
        let key = create_prog_acc_kp(&mut w.svm, &w.core, size("Dex"));
        (w.dex, w.vault) = (key.pubkey(), derive_dex_vault(&w.core, &key.pubkey()).0);
        let mut ix = w.new_dex_ix();
        ix.data = vec![0, flags];
        let r = w.send(ix, &[&key]);
        rows_say("dex-flags", r.is_ok() == (flags < 2), format!("flags {flags}: {r:?}"));
    }
    (w.dex, w.vault) = before;
    let ann = w.owner(U);
    rows_say("portfolio-without-the-dex-key", w.money(&ann) == U, format!("money {}", w.money(&ann)));
}

/// Pool and seat trade one contract. Two wallets trade one contract beside them, and the buyer of the two goes broke.
#[test]
fn rows_two_wallets_beside_a_pair() {
    for wallets in [false, true] {
        let mut w = World::new();
        let mkt = w.market();
        w.donate(DEPOSIT_BANKRUPTCY_BUFFER, mkt, 100 * U);
        let (pool, seat) = (w.owner(1_000 * U), w.owner(1_000 * U));
        w.trade(mkt, &seat, &pool, U).unwrap();
        let (thin, rich) = (w.owner(11 * U), w.owner(1_000 * U));
        if wallets {
            w.trade(mkt, &thin, &rich, U).unwrap();
        }
        w.prices_without_keeper(&[(mkt, 85 * U)]);
        if wallets {
            w.send(w.whole_portfolio_ix(vec![12], thin.pfl), &[]).unwrap();
        }
        let of = |n: &str| w.of_market(mkt, n);
        let (contracts, units) = (of("oiShort"), of("rawBasisShort"));
        let left = (w.units(&pool, mkt) as u128 * contracts as u128 / units.max(1) as u128) as u64;
        rows_say("wallets-beside-the-pool", if wallets { left < U } else { left == U },
            format!("wallets {wallets}: seat long {}, pool short {left} of {U}, status {}, buffer {}",
                w.units(&seat, mkt), of("status"), of("bankruptcyBuffer")));
        w.check();
    }
}

/// A buffer with a key: who may still pay in while the market winds down, and after the end.
#[test]
fn rows_paying_in_at_the_end() {
    let mut w = World::new();
    let backer = Keypair::new();
    let terms = Terms { bankruptcy_buffer_auth: backer.pubkey(), ..w.terms() };
    let mkt = w.market_with(&terms);
    w.wait(MAX_STALENESS + 1);
    w.send(w.market_ix(START_WIND_DOWN, mkt), &[]).unwrap();
    let late = Keypair::new();
    let tok = create_tok_acc(&mut w.svm, &w.mint, &late.pubkey(), 9 * U);
    let pay = w.pay_ix(DEPOSIT_BANKRUPTCY_BUFFER, mkt, late.pubkey(), tok, 3 * U);
    let r = w.send(pay.clone(), &[&late]);
    rows_say("pay-in-winding-down", r.is_ok(), format!("{r:?}"));
    let r = w.send(w.market_ix(RESOLVE, mkt), &[]);
    rows_say("resolve-in-the-slot-of-the-wind-down", r.is_err(), format!("{r:?}"));
    w.wait(1);
    w.send(w.market_ix(RESOLVE, mkt), &[]).unwrap();
    let r = w.send(pay, &[&late]);
    rows_say("pay-in-after-the-end", r.is_err(), format!("{r:?}"));
    w.check();
}

/// Two winners are owed $10 each and the market holds $10. Ann has $20 of paid money.
fn rows_half_paid(w: &mut World) -> (Address, Address, Owner, Owner) {
    let (btc, eth) = (w.market(), w.market());
    let (ann, cat, rich) = (w.owner(20 * U), w.owner(500 * U), w.owner(5_000 * U));
    let (l1, l2) = (w.owner(500 * U), w.owner(500 * U));
    w.trade(eth, &l1, &ann, U).unwrap();
    w.trade(eth, &l2, &cat, U).unwrap();
    w.prices_without_keeper(&[(btc, 90 * U), (eth, 90 * U)]);
    w.refresh(ann.pfl);
    w.refresh(cat.pfl);
    w.refresh(l1.pfl);
    w.refresh(ann.pfl);
    println!("ROW NOTE half-paid: ann has {} paid, {} unpaid; market holds {}, owes {}", w.money(&ann),
        w.of_position(&ann, eth, "posPnl"), w.of_market(eth, "realizedPool"), w.of_market(eth, "totalPosPnl"));
    (btc, eth, ann, rich)
}

/// Ann's margins after the trade are more than her paid money. Our file refuses this (107).
#[test]
fn rows_an_unpaid_gain_and_a_new_position() {
    for same_market in [false, true] {
        for units in [U * 12 / 10, U * 16 / 10, U * 18 / 10] {
            let mut w = World::new();
            let (btc, eth, ann, rich) = rows_half_paid(&mut w);
            let r = if same_market { w.trade(eth, &rich, &ann, units) } else { w.trade(btc, &ann, &rich, units) };
            let (paid, asked) = (w.money(&ann), w.of_portfolio(ann.pfl, "totalIm"));
            rows_say("opens-on-an-unpaid-gain", r.is_ok() == (units < U * 18 / 10),
                format!("same market {same_market}, {units} units: {r:?}; paid {paid}, initial margins {asked}, \
                    what our controller asks (paid >= margins) {}", paid >= asked));
        }
    }
}

/// A wallet with a portfolio and no money: it takes no trade and no thin position.
#[test]
fn rows_a_wallet_without_money() {
    let mut w = World::new();
    let mkt = w.market();
    let (none, rich, vic) = (w.owner(U), w.owner(1_000 * U), w.owner(20 * U));
    w.withdraw(&none, U).unwrap();
    let r = [w.trade(mkt, &none, &rich, 1), w.trade(mkt, &none, &rich, U)];
    rows_say("no-money-no-trade", r.iter().all(|r| r.is_err()), format!("{r:?}"));
    w.trade(mkt, &vic, &rich, 2 * U).unwrap();
    w.prices_without_keeper(&[(mkt, 91 * U)]);
    w.refresh(vic.pfl);
    let r = w.takeover(mkt, &vic, &none);
    rows_say("no-money-no-takeover", r.is_err(), format!("thin seat has {}: {r:?}", w.money(&vic)));
    let fresh = w.owner(1_000 * U);
    let r = w.takeover(mkt, &vic, &fresh);
    rows_say("the-same-takeover-with-money", r.is_ok() && w.units(&fresh, mkt) > 0, format!("{r:?}, took {}", w.units(&fresh, mkt)));
}
