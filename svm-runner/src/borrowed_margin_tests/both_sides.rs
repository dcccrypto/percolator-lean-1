//! Measured on every program, for the comparison: the buffer (#485), and what an honest winner does.
use super::*;

/// The key takes the buffer out in the slot before a loss that it would have paid. What the winner does not get.
#[test]
fn buffer_taken_before_the_loss() {
    // with a share (#485): 5% and 10% of $10,000
    let shares: &[u64] = if world::has("Market", "minBufferBps") { &[0, 500, 1_000] } else { &[0] };
    for (takes, min_buffer_bps) in shares.iter().flat_map(|s| [(false, *s), (true, *s)]) {
        let mut w = World::new();
        let key = w.owner(U);
        let btc = w.market_with(&Terms { buffer_auth: key.kp.pubkey(), min_buffer_bps, ..w.terms() });
        w.donate(DEPOSIT_BUFFER, btc, 1_000 * U);
        let (ann, bob) = (w.owner(1_000 * U), w.owner(100_000 * U));
        w.trade(btc, &ann, &bob, 100 * U).unwrap();
        let before = w.money(&bob);
        let mut price = PRICE;
        for i in 0..15 {
            price -= price * MAX_MOVE_BPS / 10_000;
            if i == 14 && takes {
                // all, or else as much as goes in steps of $10
                let mut took = 0;
                for n in [1_000, 500].into_iter().chain([10; 50]) {
                    let sent = w.send(w.pay_ix(WITHDRAW_BUFFER, btc, key.kp.pubkey(), key.tok, n * U), &[&key.kp]);
                    took += if sent.is_ok() { n } else { 0 };
                }
                println!("share {min_buffer_bps}: the key takes ${took} of the buffer");
            }
            w.wait(2);
            w.price(btc, price);
        }
        let won = 100 * (PRICE - price);
        w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
        w.refresh(bob.pfl);
        if w.of_market(btc, "status") == WINDING_DOWN {
            w.send(w.clear_ix(btc, bob.pfl), &[]).unwrap();
            w.wait(1);
            w.send(w.market_ix(RESOLVE, btc), &[]).unwrap();
            w.send(w.claim_ix(btc, bob.pfl), &[]).unwrap();
        }
        println!("buffer: takes {takes}: market status {}, Bob won {won}, does not get {}", w.of_market(btc, "status"),
            won - (w.money(&bob) - before));
    }
}

/// Ann's gain in `eth` is booked and waits for its losers. She wants to use it in `btc`.
#[test]
fn an_honest_winner() {
    for (paid, insurance) in [(0, 0), (1, 0), (5, 0), (9, 0), (10, 0), (0, 50), (0, 200)] {
        let mut w = World::new();
        let (btc, eth) = (w.market(), w.market_with(&Terms { max_front_bps: 10_000, ..w.terms() }));
        let (ann, bob) = (w.owner(1_000 * U), w.owner(100_000 * U));
        let losers: Vec<Owner> = (0..10).map(|_| w.owner(200 * U)).collect();
        for l in &losers {
            w.trade(eth, &ann, l, 10 * U).unwrap();
        }
        if insurance > 0 {
            w.donate(DEPOSIT_INSURANCE, eth, insurance * U);
        }
        w.prices_without_keeper(&[(eth, 102 * U)]);
        w.refresh(ann.pfl);
        for l in &losers[..paid] {
            w.refresh(l.pfl);
        }
        // everything she has goes into `btc`: the largest she can open, with the gain and without a refresh of anybody
        let largest = |w: &World, first: &[Instruction]| {
            let (mut low, mut high) = (0, 100);
            while low < high {
                let n = (low + high + 1) / 2;
                let mut t = World { svm: w.svm.clone(), payer: w.payer.insecure_clone(), admin: w.admin.insecure_clone(),
                    markets: w.markets.clone(), portfolios: w.portfolios.clone(), used: vec![], inner: vec![], ..*w };
                let ixs = [first, &[w.trade_ix(btc, &ann, &bob, n * U / 10, 0)]].concat();
                if t.send_all(&ixs, &[&ann.kp, &bob.kp]).is_ok() { low = n } else { high = n - 1 }
            }
            low
        };
        let me = w.whole_portfolio_ix(vec![10], ann.pfl);
        let waits = w.of_position(&ann, eth, "posPnl");
        let alone = largest(&w, &[]);
        let mine = largest(&w, &[me.clone()]);
        let mut all: Vec<Instruction> = losers.iter().map(|l| w.whole_portfolio_ix(vec![10], l.pfl)).collect();
        all.push(me);
        println!("losers refreshed {paid} of 10, insurance {insurance}: gain waiting {waits}; largest new position, coins/10: \
            alone {alone}, after her refresh {mine}, after the refresh of the losers and hers in the same transaction {}",
            largest(&w, &all));
        if paid == 0 && insurance == 0 {
            all.push(w.trade_ix(btc, &ann, &bob, U, 0));
            println!("that transaction: {:?} (units, bytes)", w.send_all(&all, &[&ann.kp, &bob.kp]));
        }
    }
}
