
// ---- rows: what our track does in the pools, on upstream's own file ----

fn rows_say(name: &str, ok: bool, got: String) {
    println!("ROW {} {name}: {got}", if ok { "AS-READ" } else { "OTHER" });
}

/// These instructions in one transaction, signed by the holder.
fn rows_try(p: &mut Pool, ixs: &[Instruction], more: &[&Keypair]) -> Result<(u64, usize), String> {
    let holder = p.holder.insecure_clone();
    p.w.send_all(ixs, &[&[&holder][..], more].concat())
}

/// A payment into the buffer, as the payout of the fees makes it.
fn rows_pay(p: &mut Pool, amount: u64) -> (Keypair, Instruction) {
    let who = Keypair::new();
    let tok = create_tok_acc(&mut p.w.svm, &p.w.mint, &who.pubkey(), amount);
    let ix = p.w.pay_ix(DEPOSIT_BANKRUPTCY_BUFFER, p.mkt, who.pubkey(), tok, amount);
    (who, ix)
}

fn rows_had(p: &Pool) -> u64 {
    token_amount(&p.w.svm, &p.tok)
}

/// An empty buffer, and fees that wait. Alone, and with the payout in front in the same transaction.
#[test]
fn rows_giving_up_shares() {
    for paid_first in [false, true] {
        let mut p = Pool::new(Kind::BankruptcyBuffer, WAIT);
        let (ann, bob) = (p.w.owner(110 * U), p.w.owner(1_000 * U));
        let mkt = p.mkt;
        p.w.trade(mkt, &ann, &bob, 10 * U).unwrap();
        p.w.prices_without_keeper(&[(mkt, 60 * U)]);
        p.w.send(p.w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
        let cash = p.cash();
        let (who, pay) = rows_pay(&mut p, 50 * U);
        let give_up = p.forfeit();
        let r = if paid_first { rows_try(&mut p, &[pay, give_up], &[&who]) } else { rows_try(&mut p, &[give_up], &[]) };
        rows_say("giving-up-shares", r.is_err() == paid_first, format!("buffer {cash}, paid first {paid_first}: {r:?}"));
    }
}

/// Somebody asks to leave, and $50 come in: after the request, or in front of it in the same transaction.
#[test]
fn rows_asking_to_leave() {
    for paid_first in [false, true] {
        let mut p = Pool::new(Kind::BankruptcyBuffer, WAIT);
        let all = p.shares();
        let (who, pay) = rows_pay(&mut p, 50 * U);
        let ask = p.request(all);
        if paid_first {
            rows_try(&mut p, &[pay, ask], &[&who]).unwrap();
        } else {
            rows_try(&mut p, &[ask], &[]).unwrap();
            p.w.send(pay, &[&who]).unwrap();
        }
        p.w.wait(WAIT);
        let (due, before) = (p.part(all), rows_had(&p));
        let leave = p.withdraw(all, 1);
        rows_try(&mut p, &[leave], &[]).unwrap();
        let got = rows_had(&p) - before;
        rows_say("asking-to-leave", (got + 2 >= due) == paid_first, format!("paid first {paid_first}: got {got}, the part is {due}"));
        p.w.check();
    }
}

/// Somebody has asked, $50 come in, and the market ends. Then: the withdrawal as it is, or asked again.
#[test]
fn rows_leaving_after_the_end() {
    for again in [false, true] {
        let mut p = Pool::new(Kind::BankruptcyBuffer, WAIT);
        let (all, mkt) = (p.shares(), p.mkt);
        let ask = p.request(all);
        rows_try(&mut p, &[ask], &[]).unwrap();
        let (who, pay) = rows_pay(&mut p, 50 * U);
        p.w.send(pay, &[&who]).unwrap();
        p.w.wait(WAIT);
        p.w.send(p.w.market_ix(crate::world::START_WIND_DOWN, mkt), &[]).unwrap();
        p.w.wait(1);
        p.w.send(p.w.market_ix(crate::world::RESOLVE, mkt), &[]).unwrap();
        if again {
            let ask_again = [p.cancel(), p.request(all)];
            rows_try(&mut p, &ask_again, &[]).unwrap();
            p.w.wait(WAIT);
        }
        let (due, before) = (p.part(all), rows_had(&p));
        let leave = p.withdraw(all, 1);
        rows_try(&mut p, &[leave], &[]).unwrap();
        let got = rows_had(&p) - before;
        rows_say("leaving-after-the-end", (got + 2 >= due) == again, format!("asked again {again}: got {got}, the part is {due}"));
        p.w.check();
    }
}
