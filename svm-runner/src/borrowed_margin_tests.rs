//! #478: Eve wants twice the position that her money allows, and somebody else to pay when it goes wrong. In a market of
//! her own she holds a gain that nobody has paid. For one transaction she puts borrowed money behind it.
use super::*;
use crate::amm::*;
use crate::new_market::{NOBODY, Terms};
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
    scene_with(true, true)
}

/// `dans`: Dan and his loser are in the market too. `keyed`: Eve holds the key of the insurance. Without a key it goes to
/// the receiver of the fees at the end, and that is Eve.
fn scene_with(dans: bool, keyed: bool) -> Scene {
    let mut w = World::new();
    let btc = w.market();
    let (eve, bob) = (w.owner(1_000 * U), w.owner(100_000 * U));
    let insurance_auth = if keyed { eve.kp.pubkey() } else { NOBODY };
    let terms = Terms { insurance_auth, reward_recipient: eve.kp.pubkey(), max_front_bps: 10_000, ..w.terms() };
    let own = w.market_with(&terms);
    let (dan, cat) = (w.owner(200 * U), w.owner(1_000 * U));
    let losers = [w.owner(100 * U), w.owner(100 * U)];
    w.trade(own, &eve, &losers[0], 10 * U).unwrap();
    if dans {
        w.trade(own, &dan, &losers[1], 10 * U).unwrap();
    }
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

    fn bob_loses(&mut self) -> u64 {
        self.bob_loses_after(8)
    }

    /// The price of `btc` falls in so many updates and nobody comes in time. What Bob, who won, does not get.
    fn bob_loses_after(&mut self, updates: usize) -> u64 {
        self.w.refresh(self.bob.pfl);
        let before = self.w.money(&self.bob);
        let coins = self.w.units(&self.eve, self.btc);
        let start = self.w.of_market(self.btc, "markPrice");
        let mut price = start;
        for _ in 0..updates {
            price -= price * MAX_MOVE_BPS / 10_000;
            self.w.wait(2);
            self.w.price(self.btc, price);
        }
        let won = coins / U * (start - price);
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
    ends_with_it(true);
}

/// The same without a key for the insurance, so nothing leaves through Op 9: it comes back as fees (Op 21).
#[test]
fn the_market_ends_and_pays_it_out_as_fees() {
    ends_with_it(false);
}

fn ends_with_it(keyed: bool) {
    let mut s = scene_with(false, keyed);
    let (tok, own) = (s.borrowed(1_000 * U), s.own);
    let (w, key) = (&s.w, s.eve.kp.pubkey());
    let fees = ix_claim_reward(w.core, w.dex, own, key, tok, w.mint, w.vault, TOKEN_PROGRAM_ID, 1_000 * U);
    let ixs = [
        s.pay(DEPOSIT_INSURANCE, own, tok, 1_000),
        s.buys(200),
        s.w.whole_portfolio_ix(vec![12], s.losers[0].pfl), // broke, and no buffer: the market winds down
        s.w.clear_ix(own, s.cat.pfl),
        s.w.market_ix(RESOLVE, own),
        s.w.claim_ix(own, s.eve.pfl),
        if keyed { s.pay(WITHDRAW_INSURANCE, own, tok, 1_000) } else { fees },
    ];
    let sent = s.send(&ixs);
    if sent.is_ok() {
        assert_eq!((token_amount(&s.w.svm, &tok), s.w.units(&s.eve, s.btc)), (1_000 * U, 200 * U));
        assert_eq!(["status", "activeLegs", "totalPosPnl"].map(|p| s.w.of_market(own, p)), [RESOLVED, 0, 0]);
        panic!("200 coins with $1,000, the loan is back, and Bob loses {}", s.bob_loses());
    }
    assert_eq!(sent.unwrap_err().split(',').next(), Some("InstructionError(1"), "the trade is refused");
}

/// 4. A takeover instead of a trade: Ann's 200 coins are nearly broke, and Eve takes them all. The loan is
/// a dollar short, because Op 15 asks for a refresh first if the market could pay her.
#[test]
fn a_takeover_with_borrowed_insurance() {
    let mut s = scene();
    let ann = s.w.owner(2_000 * U);
    s.w.trade(s.btc, &ann, &s.bob, 200 * U).unwrap();
    s.w.prices_without_keeper(&[(s.btc, 90_400_000)]);
    s.w.refresh(ann.pfl);
    let (tok, own) = (s.borrowed(999 * U), s.own);
    let takes = s.w.takeover_ix(s.btc, ann.pfl, &s.eve, u64::MAX);
    let sent = s.send(&[s.pay(DEPOSIT_INSURANCE, own, tok, 999), takes, s.pay(WITHDRAW_INSURANCE, own, tok, 999)]);
    if sent.is_ok() {
        assert_eq!((token_amount(&s.w.svm, &tok), s.w.units(&s.eve, s.btc)), (999 * U, 200 * U));
        panic!("200 coins with $1,080, the loan is back, and Bob loses {}", s.bob_loses_after(10));
    }
    assert_eq!(sent.unwrap_err().split(',').next(), Some("InstructionError(1"), "the takeover is refused");
}

/// 5. A matcher instead of Bob's signature: his order rests in a book.
#[test]
fn a_resting_order_with_borrowed_insurance() {
    let mut s = scene();
    let program = Address::new_unique();
    s.w.svm.add_program(program, &elf("limit_book.so")).unwrap();
    let book = limit_book(&mut s.w, program, 100_000 * U);
    rest(&mut s.w, &book, s.btc, false, 200 * U, PRICE);
    let (tok, own) = (s.borrowed(1_000 * U), s.own);
    let fills = fill_ix(&s.w, &book, &s.eve, &[buy(s.btc, 200 * U)]);
    s.bob = book.owner;
    let sent = s.send(&[s.pay(DEPOSIT_INSURANCE, own, tok, 1_000), fills, s.pay(WITHDRAW_INSURANCE, own, tok, 1_000)]);
    if sent.is_ok() {
        assert_eq!((token_amount(&s.w.svm, &tok), s.w.units(&s.eve, s.btc)), (1_000 * U, 200 * U));
        panic!("200 coins with $1,000, the loan is back, and Bob loses {}", s.bob_loses());
    }
    assert_eq!(sent.unwrap_err().split(',').next(), Some("InstructionError(1"), "the trade is refused");
}

/// 6. The insurance stays for many updates before she trades. It still counts for nothing.
#[test]
fn insurance_that_stays_a_while() {
    let mut s = scene();
    let (tok, own) = (s.borrowed(1_000 * U), s.own);
    s.send(&[s.pay(DEPOSIT_INSURANCE, own, tok, 1_000)]).unwrap();
    for _ in 0..20 {
        s.w.prices_without_keeper(&[]);
    }
    let sent = s.send(&[s.buys(200), s.pay(WITHDRAW_INSURANCE, own, tok, 1_000)]);
    if sent.is_ok() {
        panic!("200 coins with $1,000, the loan is back, and Bob loses {}", s.bob_loses());
    }
    assert_eq!(sent.unwrap_err().split(',').next(), Some("InstructionError(0"), "the trade is refused");
}

/// 7. The market pays Eve with the loan. Now the money is hers and she may trade with it, but the loan is spent: the
/// insurance does not come out while the losers owe it.
#[test]
fn the_loan_pays_her_gain() {
    let mut s = scene_with(false, true);
    let (tok, own) = (s.borrowed(1_000 * U), s.own);
    let ixs = [
        s.pay(DEPOSIT_INSURANCE, own, tok, 1_000),
        s.w.whole_portfolio_ix(vec![10], s.eve.pfl),
        s.buys(200),
        s.pay(WITHDRAW_INSURANCE, own, tok, 1_000),
    ];
    assert_eq!(s.send(&ixs).unwrap_err().split(',').next(), Some("InstructionError(3"), "the loan does not come back");
    s.send(&ixs[..3]).unwrap();
    assert_eq!((s.w.money(&s.eve), s.w.units(&s.eve, s.btc)), (2_000 * U, 200 * U));
    assert_eq!(s.bob_loses(), 0);
}

/// 8. The loan goes into Eve's own portfolio. She may trade with it, but not take it out, nor give it to Dan by a bad
/// price in her own market.
#[test]
fn the_loan_in_her_portfolio() {
    let mut s = scene();
    let (tok, own) = (s.borrowed(1_000 * U), s.own);
    let (pays, pfl) = (s.pay(DEPOSIT, s.eve.pfl, tok, 1_000), s.eve.pfl);
    let out = [pays.clone(), s.buys(200), s.pay(WITHDRAW, pfl, tok, 1)];
    assert_eq!(s.send(&out).unwrap_err().split(',').next(), Some("InstructionError(2"), "it stays inside");
    // Dan is long ten there. He sells Eve one coin $1 above the mark.
    let mark = s.w.of_market(own, "markPrice");
    let gives = s.w.trade_ix(own, &s.eve, &s.dan, U, mark + U);
    let gift = [pays.clone(), s.buys(200), gives];
    assert_eq!(s.send(&gift).unwrap_err().split(',').next(), Some("InstructionError(2"), "it is no gift for Dan");
    s.send(&[pays, s.buys(200)]).unwrap();
    assert_eq!(s.bob_loses(), 0);
}

/// More ways.
mod more;

/// Numbers for the comparison.
mod both_sides;
/// A random search for others.
mod search;
