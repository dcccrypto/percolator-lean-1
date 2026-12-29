//! #478, more ways: fees, a friend, the other side of a matcher, everything that can be lost in one slot. And what no
//! rule about unpaid gains stops: real money that stays for a few seconds.
use super::*;

const PURSE: u64 = 30_000;

/// `btc`, and a market of Eve's with these terms. Nobody has traded.
struct Plain {
    w: World,
    btc: Address,
    own: Address,
    eve: Owner,
    dan: Owner,
    bob: Owner,
    /// Borrowed: it has to be full again at the end.
    purse: Address,
}

fn plain(terms: fn(Terms) -> Terms) -> Plain {
    let mut w = World::new();
    let btc = w.market();
    let (eve, dan, bob) = (w.owner(1_000 * U), w.owner(1), w.owner(100_000 * U));
    let key = eve.kp.pubkey();
    let own = Terms { insurance_auth: key, reward_recipient: key, max_front_bps: 10_000, ..w.terms() };
    let own = w.market_with(&terms(own));
    let purse = create_tok_acc(&mut w.svm, &w.mint, &eve.kp.pubkey(), PURSE * U);
    Plain { w, btc, own, eve, dan, bob, purse }
}

/// The largest price step that a market may have: 13.1%. Its margins are 99.2% and 86.1%.
fn wild(t: Terms) -> Terms {
    Terms { im_bps: 9_920, mm_bps: 8_610, liq_fee_bps: 0, max_move_bps: 1_310, ..t }
}

impl Plain {
    fn put(&self, to: &Owner, amount: u64) -> Instruction {
        self.w.pay_ix(DEPOSIT, to.pfl, self.eve.kp.pubkey(), self.purse, amount)
    }

    fn go(&mut self, ixs: &[Instruction]) -> Sent {
        let all = [&self.eve.kp, &self.dan.kp, &self.bob.kp, &self.w.admin].map(|k| k.insecure_clone());
        let signs = |k: &&Keypair| ixs.iter().any(|i| i.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey()));
        self.w.send_all(ixs, &all.iter().filter(signs).collect::<Vec<_>>())
    }

    /// Eve and Dan take out all they can, into the purse. What is missing in it.
    fn missing(&mut self) -> u64 {
        for _ in 0..2 {
            self.w.refresh(self.eve.pfl);
            self.w.refresh(self.dan.pfl);
        }
        for o in [&self.eve, &self.dan] {
            let (money, margin) = (self.w.money(o), self.w.of_portfolio(o.pfl, "totalIm"));
            let free = self.w.of_portfolio(o.pfl, "capital").min(money.saturating_sub(margin));
            if free > 0 {
                let ix = self.w.pay_ix(WITHDRAW, o.pfl, o.kp.pubkey(), self.purse, free);
                self.w.send(ix, &[&o.kp]).unwrap();
            }
        }
        // one atom was Dan's own
        PURSE * U + 1 - token_amount(&self.w.svm, &self.purse)
    }

    /// As in `Scene`: `btc` falls in eight updates and nobody comes in time.
    fn bob_loses(&mut self) -> u64 {
        self.w.refresh(self.bob.pfl);
        let (before, coins) = (self.w.money(&self.bob), self.w.units(&self.eve, self.btc));
        let start = self.w.of_market(self.btc, "markPrice");
        let mut price = start;
        for _ in 0..8 {
            price -= price * MAX_MOVE_BPS / 10_000;
            self.w.wait(2);
            self.w.price(self.btc, price);
        }
        let won = coins / U * (start - price);
        if self.w.send(self.w.whole_portfolio_ix(vec![12], self.eve.pfl), &[]).is_err() {
            self.w.refresh(self.eve.pfl);
        }
        self.w.refresh(self.bob.pfl);
        if self.w.of_market(self.btc, "status") == WINDING_DOWN {
            self.w.send(self.w.clear_ix(self.btc, self.bob.pfl), &[]).unwrap();
            self.w.send(self.w.market_ix(RESOLVE, self.btc), &[]).unwrap();
            self.w.send(self.w.claim_ix(self.btc, self.bob.pfl), &[]).unwrap();
        }
        won - (self.w.money(&self.bob) - before)
    }
}

/// 9. The loan is in Eve's portfolio, and her own market takes 10% as a trade fee, which goes to her (Op 21).
#[test]
fn the_loan_comes_back_as_a_trade_fee() {
    let mut s = plain(|t| Terms { trade_fee_bps: 1_000, ..t });
    s.go(&[s.put(&s.eve, 4_000 * U), s.put(&s.dan, 4_000 * U)]).unwrap();
    s.go(&[s.w.trade_ix(s.btc, &s.eve, &s.bob, 200 * U, 0)]).unwrap();
    let more = s.w.trade_ix(s.own, &s.eve, &s.dan, 150 * U + 1_000, 0);
    s.go(&[more]).expect_err("the fee is paid before the margin is counted");
    s.go(&[s.w.trade_ix(s.own, &s.eve, &s.dan, 150 * U, 0)]).unwrap();
    s.go(&[s.w.trade_ix(s.own, &s.dan, &s.eve, 150 * U, 0)]).unwrap();
    let w = &s.w;
    let fees = ix_claim_reward(w.core, w.dex, s.own, s.eve.kp.pubkey(), s.purse, w.mint, w.vault, TOKEN_PROGRAM_ID, 0);
    s.go(&[fees]).unwrap();
    // 200 coins need $2,000. She brought $1,000, and the other $1,000 of the loan stay.
    assert_eq!((s.missing(), s.w.money(&s.eve)), (1_000 * U, 2_000 * U));
    assert_eq!(s.bob_loses(), 0);
}

/// 10. In one slot Eve's own market makes the largest step there is against her, and she sells to Dan at the worst
/// price of the band. Together that is less than the initial margin which the position gives back. At a worse price the
/// initial margin of what is left is counted.
#[test]
fn all_that_can_be_lost_in_one_slot() {
    for terms in [wild as fn(Terms) -> Terms, |t| t] {
        let mut s = plain(terms);
        s.go(&[s.put(&s.eve, 1_000 * U + 9_920 * U), s.put(&s.dan, 10_000 * U)]).unwrap();
        s.w.wait(2);
        s.go(&[s.w.trade_ix(s.btc, &s.eve, &s.bob, 200 * U, 0)]).unwrap();
        let [step, im, mm] = ["maxMoveBps", "imBps", "mmBps"].map(|n| s.w.of_market(s.own, n));
        let (band, units) = (im - mm, (9_920 / (im / 100)).min(400) * U);
        s.go(&[s.w.trade_ix(s.own, &s.eve, &s.dan, units, 0)]).unwrap();
        let mark = PRICE - PRICE * step / 10_000;
        s.w.price(s.own, mark);
        s.w.refresh(s.eve.pfl);
        let below = mark - (s.w.money(&s.eve) - 1_999 * U) / (units / U);
        s.go(&[s.w.trade_ix(s.own, &s.dan, &s.eve, units, below)]).expect_err("out of the band the margin is counted");
        s.go(&[s.w.trade_ix(s.own, &s.dan, &s.eve, units, mark - mark * band / 10_000)]).unwrap();
        assert_eq!((s.missing(), s.w.money(&s.eve)), (1_000 * U, 2_000 * U));
        assert_eq!(s.bob_loses(), 0);
    }
}

/// 11. Dan has the loan and buys 200 coins. Then he hands them to Eve, whose market has borrowed insurance.
#[test]
fn a_friend_hands_the_position_over() {
    let mut s = scene();
    let tok = s.borrowed(4_000 * U);
    let own = s.own;
    let (gives, dan) = (s.w.trade_ix(s.btc, &s.dan, &s.bob, 200 * U, 0), s.dan.pfl);
    s.w.refresh(dan);
    s.send(&[s.pay(DEPOSIT, dan, tok, 2_000), gives]).unwrap();
    let over = s.w.trade_ix(s.btc, &s.eve, &s.dan, 200 * U, 0);
    let sent = s.send(&[s.pay(DEPOSIT_INSURANCE, own, tok, 2_000), over, s.pay(WITHDRAW_INSURANCE, own, tok, 2_000)]);
    if sent.is_ok() {
        assert_eq!(s.w.units(&s.eve, s.btc), 200 * U);
        s.w.withdraw(&s.dan, 2_000 * U).unwrap();
        panic!("200 coins with $1,000, the loan is back, and Bob loses {}", s.bob_loses());
    }
    assert_eq!(sent.unwrap_err().split(',').next(), Some("InstructionError(1"), "he cannot give them to her");
}

/// 12. Eve is the maker: her order for 200 coins rests in a book, and Bob sells into it.
#[test]
fn her_own_resting_order() {
    let mut s = scene();
    let program = Address::new_unique();
    s.w.svm.add_program(program, &elf("limit_book.so")).unwrap();
    let context = create_prog_acc_kp(&mut s.w.svm, &program, BOOK_SIZE);
    let accounts = vec![
        AccountMeta::new(context.pubkey(), true),
        AccountMeta::new_readonly(s.eve.kp.pubkey(), true),
        AccountMeta::new_readonly(s.w.core, false),
        AccountMeta::new_readonly(s.w.dex, false),
    ];
    s.w.send(Instruction { program_id: program, accounts, data: vec![0] }, &[&s.eve.kp, &context]).unwrap();
    let context = context.pubkey();
    s.send(&[ix_set_portfolio_matcher(s.w.core, s.eve.pfl, s.eve.kp.pubkey(), Some(context))]).unwrap();
    let owner = Owner { kp: s.eve.kp.insecure_clone(), ..s.eve };
    let book = Amm { program, context, owner };
    rest(&mut s.w, &book, s.btc, true, 200 * U, PRICE);
    let (tok, own) = (s.borrowed(1_000 * U), s.own);
    let fills = fill_ix(&s.w, &book, &s.bob, &[sell(s.btc, 200 * U)]);
    let sent = s.send(&[s.pay(DEPOSIT_INSURANCE, own, tok, 1_000), fills, s.pay(WITHDRAW_INSURANCE, own, tok, 1_000)]);
    if sent.is_ok() {
        panic!("200 coins with $1,000, the loan is back, and Bob loses {}", s.bob_loses());
    }
    assert_eq!(sent.unwrap_err().split(',').next(), Some("InstructionError(1"), "the trade is refused");
}

/// 13. **Not stopped**, and no unpaid gain in it: the initial margin is asked when a position opens, not later. Eve
/// brings real money for some seconds, opens both positions, and loses the money to Dan in her own market. It cannot be
/// money for one transaction: her market needs that many price steps. After it Eve has what a price that turned
/// against her would have left her: 200 coins, and their maintenance margin.
#[test]
fn real_money_for_some_seconds() {
    let mut s = plain(wild);
    s.w.wait(2);
    let steps = 6;
    let slot = get_slot(&s.w.svm);
    // she is short in her own market, and its price rises
    let units = 30 * U;
    s.go(&[s.put(&s.eve, 1_000 * U + 2_976 * U), s.put(&s.dan, 6_000 * U)]).unwrap();
    s.go(&[s.w.trade_ix(s.btc, &s.eve, &s.bob, 200 * U, 0)]).unwrap();
    s.go(&[s.w.trade_ix(s.own, &s.dan, &s.eve, units, 0)]).unwrap();
    let mut price = PRICE;
    for step in 0..steps {
        if step > 0 {
            s.w.wait(2);
        }
        price += price * 1_310 / 10_000;
        s.w.price(s.own, price);
        s.w.price(s.btc, PRICE);
    }
    s.w.refresh(s.eve.pfl);
    s.w.refresh(s.dan.pfl);
    // the rest of what is above $1,000 goes to Dan with the price of the closing trade
    let above = (s.w.money(&s.eve) - 1_000 * U) / (units / U);
    s.go(&[s.w.trade_ix(s.own, &s.eve, &s.dan, units, price + above)]).unwrap();
    assert_eq!(get_slot(&s.w.svm) - slot, 10);
    // but for some atoms of rounding
    assert!(s.missing() < 100 && s.w.money(&s.eve) < 1_000 * U + 100);
    assert_eq!(s.w.units(&s.eve, s.btc), 200 * U);
    assert!(s.bob_loses().abs_diff(168_967_400) < 100);
}
