//! #478: Eve wants twice the position that her money allows, and somebody else to pay when it goes wrong. In a market of
//! her own she holds a gain that nobody has paid. For one transaction she puts borrowed money behind it.
use super::*;
use crate::new_market::Terms;
use crate::world::*;

/// Eve has $1,000, enough for 100 coins at $100. `btc` is everybody's market, `own` is hers: she signs its prices (here
/// the admin does), and its insurance key. There she and Dan, who is her too, won $1,000 each. The losers put up $100
/// each and nobody has settled them.
struct Scene {
    w: World,
    btc: Address,
    own: Address,
    eve: Owner,
    bob: Owner,
    dan: Owner,
    cat: Owner,
    losers: [Owner; 2],
}

fn scene() -> Scene {
    let mut w = World::new();
    let btc = w.market();
    let (eve, bob) = (w.owner(1_000 * U), w.owner(100_000 * U));
    let own = w.market_with(&Terms { insurance_auth: eve.kp.pubkey(), max_front_bps: 10_000, ..w.terms() });
    let (dan, cat) = (w.owner(200 * U), w.owner(1_000 * U));
    let losers = [w.owner(100 * U), w.owner(100 * U)];
    w.trade(own, &eve, &losers[0], 10 * U).unwrap();
    w.trade(own, &dan, &losers[1], 10 * U).unwrap();
    w.prices_without_keeper(&[(own, 200 * U)]);
    // Eve hands her position to Cat. Her gain stays, booked and not paid.
    w.trade(own, &cat, &eve, 10 * U).unwrap();
    assert_eq!((w.units(&eve, own), w.of_position(&eve, own, "posPnl"), w.money(&eve)), (0, 1_000 * U, 1_000 * U));
    assert_eq!(["realizedPool", "insurance"].map(|p| w.of_market(own, p)), [0, 0]);
    Scene { w, btc, own, eve, bob, dan, cat, losers }
}

impl Scene {
    fn buys(&self, coins: u64) -> Instruction {
        self.w.trade_ix(self.btc, &self.eve, &self.bob, coins * U, 0)
    }

    /// Money that is there for this transaction only.
    fn borrowed(&mut self, amount: u64) -> Address {
        create_tok_acc(&mut self.w.svm, &self.w.mint, &self.eve.kp.pubkey(), amount)
    }

    fn pay(&self, op: u8, place: Address, tok: Address, dollars: u64) -> Instruction {
        self.w.pay_ix(op, place, self.eve.kp.pubkey(), tok, dollars * U)
    }

    fn send(&mut self, ixs: &[Instruction]) -> Sent {
        let (eve, bob, dan) = (&self.eve.kp, &self.bob.kp, &self.dan.kp);
        let signs = |k: &&Keypair| ixs.iter().any(|i| i.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey()));
        let signers: Vec<&Keypair> = [eve, bob, dan].into_iter().filter(signs).collect();
        self.w.send_all(ixs, &signers)
    }

    /// The price of `btc` falls in eight updates and nobody comes in time. What Bob, who won, does not get.
    fn bob_loses(&mut self) -> u64 {
        let before = self.w.money(&self.bob);
        let coins = self.w.units(&self.eve, self.btc);
        let mut price = PRICE;
        for _ in 0..8 {
            price -= price * MAX_MOVE_BPS / 10_000;
            self.w.wait(2);
            self.w.price(self.btc, price);
        }
        let won = coins / U * (PRICE - price);
        let broke = self.w.send(self.w.whole_portfolio_ix(vec![12], self.eve.pfl), &[]).is_ok();
        if !broke {
            self.w.send(self.w.whole_portfolio_ix(vec![10], self.eve.pfl), &[]).unwrap();
        }
        self.w.refresh(self.bob.pfl);
        if broke {
            assert_eq!(self.w.of_market(self.btc, "status"), WINDING_DOWN);
            self.w.send(self.w.clear_ix(self.btc, self.bob.pfl), &[]).unwrap();
            self.w.send(self.w.market_ix(RESOLVE, self.btc), &[]).unwrap();
            self.w.send(self.w.claim_ix(self.btc, self.bob.pfl), &[]).unwrap();
        }
        won - (self.w.money(&self.bob) - before)
    }
}

/// Without a trick: 100 coins and not one more. Bob gets all that he wins.
#[test]
fn what_her_money_allows() {
    let mut s = scene();
    s.send(&[s.buys(101)]).expect_err("more than 10 times her money");
    s.send(&[s.buys(100)]).unwrap();
    assert_eq!(s.bob_loses(), 0);
}

/// 1. The issue: pay into the insurance, trade, take the insurance out.
#[test]
fn insurance_for_one_transaction() {
    let mut s = scene();
    let tok = s.borrowed(1_000 * U);
    let own = s.own;
    let ixs = [s.pay(DEPOSIT_INSURANCE, own, tok, 1_000), s.buys(200), s.pay(WITHDRAW_INSURANCE, own, tok, 1_000)];
    let sent = s.send(&ixs);
    if sent.is_ok() {
        assert_eq!((token_amount(&s.w.svm, &tok), s.w.units(&s.eve, s.btc)), (1_000 * U, 200 * U));
        panic!("200 coins with $1,000, the loan is back, and Bob loses {}", s.bob_loses());
    }
    assert!(sent.unwrap_err().starts_with("InstructionError(1, "), "the trade is refused");
}

/// 2. Without insurance when she trades: the loan pays a loser's debt. Then the insurance lets the market pay Dan out of
/// that money, and leaves.
#[test]
fn a_losers_money_for_one_transaction() {
    let mut s = scene();
    let (tok, own) = (s.borrowed(1_900 * U), s.own);
    let refresh = |s: &Scene, o: &Owner| s.w.whole_portfolio_ix(vec![10], o.pfl);
    let ixs = [
        s.pay(DEPOSIT, s.losers[0].pfl, tok, 900),
        refresh(&s, &s.losers[0]),
        s.buys(200),
        s.pay(DEPOSIT_INSURANCE, own, tok, 1_000),
        refresh(&s, &s.dan),
        s.pay(WITHDRAW_INSURANCE, own, tok, 1_000),
        s.w.pay_ix(WITHDRAW, s.dan.pfl, s.dan.kp.pubkey(), s.dan.tok, 1_000 * U),
    ];
    let sent = s.send(&ixs);
    if sent.is_ok() {
        assert_eq!(token_amount(&s.w.svm, &tok) + token_amount(&s.w.svm, &s.dan.tok), 2_000 * U);
        assert_eq!(["realizedPool", "insurance"].map(|p| s.w.of_market(own, p)), [0, 0]);
        panic!("200 coins with $1,000, the loan is back, and Bob loses {}", s.bob_loses());
    }
    assert_eq!(sent.unwrap_err().split(',').next(), Some("InstructionError(2"), "the trade is refused");
}

/// 3. The market is over before the transaction is: nobody holds a position, it owes nothing, and its insurance is free.
#[test]
fn the_market_ends_in_the_same_transaction() {
    let mut s = scene();
    // Dan and his loser leave the market before
    let (tok, own) = (s.borrowed(1_000 * U), s.own);
    s.w.donate(DEPOSIT, s.losers[1].pfl, 1_000 * U);
    s.w.trade(own, &s.losers[1], &s.dan, 10 * U).unwrap();
    s.w.refresh(s.dan.pfl);
    let ixs = [
        s.pay(DEPOSIT_INSURANCE, own, tok, 1_000),
        s.buys(200),
        s.w.whole_portfolio_ix(vec![12], s.losers[0].pfl), // broke, and no buffer: the market winds down
        s.w.clear_ix(own, s.cat.pfl),
        s.w.market_ix(RESOLVE, own),
        s.w.claim_ix(own, s.eve.pfl),
        s.pay(WITHDRAW_INSURANCE, own, tok, 1_000),
    ];
    let sent = s.send(&ixs);
    if sent.is_ok() {
        assert_eq!((token_amount(&s.w.svm, &tok), s.w.units(&s.eve, s.btc)), (1_000 * U, 200 * U));
        assert_eq!(["status", "activeLegs", "totalPosPnl"].map(|p| s.w.of_market(own, p)), [RESOLVED, 0, 0]);
        panic!("200 coins with $1,000, the loan is back, and Bob loses {}", s.bob_loses());
    }
    assert_eq!(sent.unwrap_err().split(',').next(), Some("InstructionError(1"), "the trade is refused");
}
