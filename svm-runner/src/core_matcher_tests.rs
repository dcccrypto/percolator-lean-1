//! Core and the real matchers on the real virtual machine: trades that only the taker signs (Op 23).
//! The PropAmm asks 0.5% from the mark, and 0.1% more per contract.
use super::*;
use crate::amm::*;
use crate::new_market::Terms;
use crate::world::*;

/// One market of the request, as in `Percolator/MatcherRequest.lean`.
#[derive(Debug, PartialEq)]
struct Told {
    /// The taker buys, the price is old, and the side of the maker: 1 is long, 2 is short.
    flags: [u8; 3],
    market: u64,
    units: u64,
    mark: u64,
    band_bps: u64,
    maker_contracts: u64,
}

/// What the matcher was told in the last transaction.
fn told(w: &World) -> Vec<Told> {
    let [request] = &w.inner[..] else { panic!("{} calls", w.inner.len()) };
    let number = |row: &[u8], at: usize| u64::from_le_bytes(row[at..at + 8].try_into().unwrap());
    let rows = request[16..].chunks(48).map(|r| Told {
        flags: r[..3].try_into().unwrap(),
        market: number(r, 8),
        units: number(r, 16),
        mark: number(r, 24),
        band_bps: number(r, 32),
        maker_contracts: number(r, 40),
    });
    let rows: Vec<Told> = rows.collect();
    assert_eq!(request[..2], [2, rows.len() as u8]);
    rows
}

/// Only the taker signs. The PropAmm names the price, and its owner takes the gain out.
#[test]
fn a_prop_amm_fills_at_its_price() {
    let mut w = World::new();
    let btc = w.market();
    let amm = prop_amm(&mut w, 200 * U, &[btc]);
    let ann = w.owner(200 * U);
    let (cu, bytes) = fill(&mut w, &amm, &ann, &[buy(btc, 5 * U)]).unwrap(); // at 101
    println!("       [core] a trade with a PropAmm: {cu} CU, {bytes} bytes");
    assert_eq!((w.units(&ann, btc), w.units(&amm.owner, btc)), (5 * U, 5 * U));
    fill(&mut w, &amm, &ann, &[sell(btc, 5 * U)]).unwrap(); // at 99
    w.check();
    // and the other way round: Ann sells at 99 and buys at 101
    fill(&mut w, &amm, &ann, &[sell(btc, 5 * U)]).unwrap();
    fill(&mut w, &amm, &ann, &[buy(btc, 5 * U)]).unwrap();
    w.check();
    assert_eq!(w.all_withdraw([&ann, &amm.owner]), [180 * U, 220 * U]);
    assert_eq!(token_amount(&w.svm, &w.vault), 0);
}

/// Core takes no worse price than the taker's limit, and only the matcher that the maker chose.
#[test]
fn the_taker_and_the_maker_are_asked() {
    let mut w = World::new();
    let btc = w.market();
    let (amm, other) = (prop_amm(&mut w, 200 * U, &[btc]), prop_amm(&mut w, 200 * U, &[btc]));
    let ann = w.owner(200 * U);
    let with = |ask: Ask, limit: u64| Ask { limit, ..ask };
    let (dear, cheap) = (with(buy(btc, 5 * U), 101 * U - 1), with(sell(btc, 5 * U), 99 * U + 1));
    for (ask, why) in [(dear, "101 is above her limit"), (cheap, "99 is below her limit")] {
        let ix = fill_ix(&w, &amm, &ann, &[ask]);
        w.refused(ix, &[&ann.kp], why);
        assert_eq!(told(&w).len(), 1, "the matcher answered, and Core refused it");
    }
    let unsigned = {
        let mut ix = fill_ix(&w, &amm, &ann, &[buy(btc, U)]);
        ix.accounts[2].is_signer = false;
        ix
    };
    w.refused(unsigned, &[], "the taker has not signed");
    let mixed = Amm { program: other.program, context: other.context, owner: amm.owner };
    let ix = fill_ix(&w, &mixed, &ann, &[buy(btc, U)]);
    w.refused(ix, &[&ann.kp], "the matcher of another portfolio");
    let amm = Amm { program: amm.program, context: amm.context, owner: mixed.owner };
    let limits = [with(buy(btc, 5 * U), 101 * U), with(sell(btc, 5 * U), 99 * U)];
    for ask in limits {
        fill(&mut w, &amm, &ann, &[ask]).unwrap();
    }
    fill(&mut w, &amm, &ann, &[buy(btc, 2 * U)]).unwrap();
    let ask = Ask { only_reduces: true, ..sell(btc, 3 * U) };
    let ix = fill_ix(&w, &amm, &ann, &[ask]);
    w.refused(ix, &[&ann.kp], "it would turn her around");
    w.check();
}

/// The matcher learns all that its price depends on. The PropAmm goes on after the price moved, also in a market whose
/// one side is cut, and it names no price when the mark is old.
#[test]
fn what_the_matcher_is_told() {
    let mut w = World::new();
    let btc = w.market_with(&Terms { im_bps: 1_050, ..w.terms() }); // the band is im - mm
    let id = w.of_market(btc, "marketId");
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, btc, 50 * U);
    let amm = prop_amm(&mut w, 1_000 * U, &[btc]);
    let (ann, cat, dan) = (w.owner(46 * U), w.owner(300 * U), w.owner(300 * U));
    fill(&mut w, &amm, &ann, &[buy(btc, 4 * U)]).unwrap(); // at 100.9
    let first = Told { flags: [1, 0, 0], market: id, units: 4 * U, mark: PRICE, band_bps: 550, maker_contracts: 0 };
    assert_eq!(told(&w), [first]);
    fill(&mut w, &amm, &cat, &[buy(btc, 6 * U)]).unwrap();
    let next =
        Told { flags: [1, 0, 2], market: id, units: 6 * U, mark: PRICE, band_bps: 550, maker_contracts: 4 * U };
    assert_eq!(told(&w), [next]);

    // Ann owes $51.60 and has $46. The bankruptcy buffer pays the rest, and the side of the PropAmm is cut.
    w.prices_without_keeper(&[(btc, 88 * U)]);
    w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
    assert_eq!(w.of_market(btc, "status"), ACTIVE);
    w.keeper();
    fill(&mut w, &amm, &dan, &[buy(btc, U)]).unwrap();
    let [row] = &told(&w)[..] else { panic!() };
    assert_eq!((row.flags, row.mark), ([1, 0, 2], 88 * U));
    w.check();

    w.wait(MAX_STALENESS + 1);
    let error = fill(&mut w, &amm, &dan, &[sell(btc, U)]).unwrap_err();
    assert!(error.contains("Custom(106)"), "{error}");
    assert_eq!(told(&w)[0].flags, [0, 1, 2]);
}

/// Eight markets in one call. The taker's margin is checked once, after all of them.
#[test]
fn eight_markets_with_one_signature() {
    let mut w = World::new();
    let markets: Vec<Address> = (0..8).map(|_| w.market()).collect();
    let amm = prop_amm(&mut w, 1_000 * U, &markets);
    let ann = w.owner(1_000 * U);
    let asks = |turned: bool| -> Vec<Ask> {
        markets.iter().enumerate().map(|(i, m)| if (i % 2 == 0) != turned { buy(*m, U) } else { sell(*m, U) }).collect()
    };
    let opened = fill(&mut w, &amm, &ann, &asks(false)).unwrap();
    assert_eq!((told(&w).len(), w.markets_of(ann.pfl).len()), (8, 8));
    let closed = fill(&mut w, &amm, &ann, &asks(true)).unwrap();
    println!("       [core] eight markets with a PropAmm: {} CU, {} bytes", opened.0.max(closed.0), opened.1);
    assert!(w.markets_of(ann.pfl).is_empty() && w.markets_of(amm.owner.pfl).is_empty());
    w.check();
    w.all_withdraw([&ann, &amm.owner]);
    assert_eq!(token_amount(&w.svm, &w.vault), 0);
}

/// Each has eight markets, and only one is the same. That makes fifteen in one trade, the most there can be.
#[test]
fn fifteen_markets_with_a_matcher() {
    let mut w = World::new();
    let markets: Vec<Address> = (0..15).map(|_| w.market()).collect();
    let amm = prop_amm(&mut w, 500 * U, &markets[7..]);
    let (ann, cat) = (w.owner(500 * U), w.owner(2_000 * U));
    for (o, theirs) in [(&ann, &markets[..8]), (&amm.owner, &markets[7..])] {
        for m in theirs {
            w.trade(*m, o, &cat, U).unwrap();
            let next = w.owner(100 * U);
            w.trade(*m, &cat, &next, U).unwrap(); // Cat needs the place again
        }
    }
    let (cu, bytes) = fill(&mut w, &amm, &ann, &[buy(markets[7], 2 * U)]).unwrap();
    println!("       [core] fifteen markets with a PropAmm: {cu} CU, {bytes} bytes");
    assert_eq!((w.units(&ann, markets[7]), w.units(&amm.owner, markets[7])), (3 * U, U));
    w.check();
}

/// Each account of the two programs is too short or too long. Core says no, or the matcher does; nothing crashes.
#[test]
fn accounts_of_a_wrong_length_with_a_matcher() {
    let mut w = World::new();
    let btc = w.market();
    let amm = prop_amm(&mut w, 100 * U, &[btc]);
    let ann = w.owner(100 * U);
    fill(&mut w, &amm, &ann, &[buy(btc, U)]).unwrap();
    let ix = fill_ix(&w, &amm, &ann, &[buy(btc, U)]);
    for account in [w.dex, ann.pfl, amm.owner.pfl, amm.context, btc] {
        w.wrong_lengths(account, &ix, &[&ann.kp]);
    }
    w.check();
}

/// "MRET", the first four bytes of a matcher's account.
const MARKER: u32 = u32::from_le_bytes(*b"MRET");
/// `MAX_PRICE` in `Percolator/Layout.lean`.
const MAX_PRICE: u64 = 1_000_000 * U;

/// A test program gives each wrong answer once. Core refuses it, and nothing changes. The right answer works.
#[test]
fn wrong_answers_are_refused() {
    #[derive(Clone, Copy)]
    struct Answer {
        marker: u32,
        status: u32,
        /// What the matcher adds to the number of the last request.
        next: u64,
        price: u64,
        units: u64,
    }
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let program = Address::new_unique();
    w.svm.add_program(program, &elf("test_matcher.so")).unwrap();
    let context = create_prog_acc(&mut w.svm, &program, PROP_AMM_SIZE);
    let amm = Amm { program, context, owner: w.owner(200 * U) };
    let choose = ix_set_portfolio_matcher(w.core, amm.owner.pfl, amm.owner.kp.pubkey(), Some(context));
    w.send(choose, &[&amm.owner.kp]).unwrap();
    let (ann, bob) = (w.owner(200 * U), w.owner(200 * U));
    w.trade(btc, &bob, &ann, 2 * U).unwrap(); // Ann is short 2

    let right = Answer { marker: MARKER, status: 0, next: 1, price: 101 * U, units: 3 * U };
    let ask = Ask { limit: 101 * U, ..buy(btc, 3 * U) };
    let any_price = Ask { limit: u64::MAX, ..ask };
    let sale = Ask { limit: 101 * U + 1, ..sell(btc, 3 * U) };
    let reduce = Ask { only_reduces: true, ..ask };
    let (data, argument) = ("InvalidAccountData", "InvalidArgument");
    let wrong = [
        ("another marker", vec![ask], Answer { marker: MARKER + 1, ..right }, data),
        ("a status that is not 0", vec![ask], Answer { status: 7, ..right }, data),
        ("the number of the last request", vec![ask], Answer { next: 0, ..right }, data),
        ("a number too high", vec![ask], Answer { next: 2, ..right }, data),
        ("price 0", vec![ask], Answer { price: 0, ..right }, data),
        ("a price above the maximum", vec![any_price], Answer { price: MAX_PRICE + 1, ..right }, data),
        ("a price above the limit of a buyer", vec![ask], Answer { price: 101 * U + 1, ..right }, argument),
        ("a price below the limit of a seller", vec![sale], right, argument),
        ("nothing", vec![ask], Answer { units: 0, ..right }, data),
        ("more than she asked for", vec![ask], Answer { units: 3 * U + 1, ..right }, data),
        ("more than she can reduce", vec![reduce], right, argument),
        ("no answer for the second market", vec![ask, buy(eth, U)], right, data),
    ];
    let mut send = |asks: &[Ask], answer: Answer| {
        let mut account = w.svm.get_account(&context).unwrap();
        account.data[..4].copy_from_slice(&answer.marker.to_le_bytes());
        account.data[4..8].copy_from_slice(&answer.status.to_le_bytes());
        for (at, word) in [(200, answer.price), (208, answer.units), (216, answer.next)] {
            account.data[at..at + 8].copy_from_slice(&word.to_le_bytes());
        }
        w.svm.set_account(context, account).unwrap();
        let all = |w: &World| [w.dex, w.vault, ann.pfl, amm.owner.pfl, context, btc, eth].map(|a| w.data(a));
        let before = all(&w);
        let sent = fill(&mut w, &amm, &ann, asks);
        assert_eq!(told(&w).len(), asks.len(), "the matcher was asked");
        assert_eq!(all(&w) == before, sent.is_err());
        sent
    };
    for (what, asks, answer, why) in wrong {
        let error = send(&asks, answer).expect_err(what);
        assert!(error.contains(why), "{what}: {error}");
    }
    send(&[reduce], Answer { units: 2 * U, ..right }).unwrap(); // she asked for 3 and gets the 2 that she can reduce
    send(&[ask], right).unwrap();
    w.check();
    assert_eq!(w.units(&ann, btc), 3 * U);
}

/// Two resting orders cross. Whoever sees it pays in, buys from one, sells to the other and takes everything out, all
/// in one transaction. Or nothing happens.
#[test]
fn pay_in_buy_sell_and_take_out_at_once() {
    let mut w = World::new();
    let btc = w.market();
    let program = Address::new_unique();
    w.svm.add_program(program, &elf("limit_book.so")).unwrap();
    let (cheap, dear) = (limit_book(&mut w, program, 100 * U), limit_book(&mut w, program, 100 * U));
    rest(&mut w, &cheap, btc, false, 2 * U, 99_750_000);
    rest(&mut w, &dear, btc, true, 2 * U, 100_500_000);
    let ann = w.owner(50 * U);
    w.withdraw(&ann, 50 * U).unwrap(); // all her money is in her wallet
    let pay = |w: &World, op: u8, amount: u64| w.pay_ix(op, ann.pfl, ann.kp.pubkey(), ann.tok, amount);
    let all = |w: &World, out: u64| {
        // she has no position before the first and after the second trade, so both pass the same accounts
        [
            pay(w, DEPOSIT, 50 * U),
            fill_ix(w, &cheap, &ann, &[buy(btc, 2 * U)]),
            fill_ix(w, &dear, &ann, &[sell(btc, 2 * U)]),
            pay(w, WITHDRAW, out),
        ]
    };
    let too_much = all(&w, 51_500_001);
    w.send_all(&too_much, &[&ann.kp]).unwrap_err();
    assert_eq!((token_amount(&w.svm, &ann.tok), w.units(&cheap.owner, btc)), (50 * U, 0));
    let right = all(&w, 51_500_000);
    let (cu, bytes) = w.send_all(&right, &[&ann.kp]).unwrap();
    println!("       [core] pay in, two trades, take out: {cu} CU, {bytes} bytes");
    assert_eq!(token_amount(&w.svm, &ann.tok), 51_500_000);
    assert_eq!((w.units(&cheap.owner, btc), w.units(&dear.owner, btc)), (2 * U, 2 * U));
    w.check();
}

/// Eight markets in one call to a limit book: each is filled by its own resting order, at the order's price.
#[test]
fn eight_resting_orders_with_one_signature() {
    let mut w = World::new();
    let markets: Vec<Address> = (0..8).map(|_| w.market()).collect();
    let program = Address::new_unique();
    w.svm.add_program(program, &elf("limit_book.so")).unwrap();
    let book = limit_book(&mut w, program, 1_000 * U);
    let ann = w.owner(1_000 * U);
    for (place, mkt) in markets.iter().enumerate() {
        rest_at(&mut w, &book, place as u8, *mkt, place % 2 == 1, U, PRICE);
    }
    let asks: Vec<Ask> =
        markets.iter().enumerate().map(|(i, m)| if i % 2 == 0 { buy(*m, U) } else { sell(*m, U) }).collect();
    let (cu, bytes) = fill(&mut w, &book, &ann, &asks).unwrap();
    println!("       [core] eight markets with a limit book: {cu} CU, {bytes} bytes");
    for mkt in &markets {
        assert_eq!((w.units(&ann, *mkt), w.units(&book.owner, *mkt)), (U, U));
    }
    w.check();
    fill(&mut w, &book, &ann, &asks).expect_err("the orders are used up");
}

/// A resting order takes a trader out at a price inside the band, 5% here. Farther away the book refuses, and both
/// have to sign.
#[test]
fn out_through_a_resting_order() {
    let mut w = World::new();
    let btc = w.market();
    let program = Address::new_unique();
    w.svm.add_program(program, &elf("limit_book.so")).unwrap();
    let book = limit_book(&mut w, program, 50 * U);
    let ann = w.owner(25 * U);
    w.trade(btc, &ann, &book.owner, U).unwrap();
    rest(&mut w, &book, btc, true, U, 82 * U);
    let ix = fill_ix(&w, &book, &ann, &[sell(btc, U)]);
    let error = w.send(ix.clone(), &[&ann.kp]).unwrap_err();
    assert!(error.contains("Custom(301)"), "{error}");
    rest(&mut w, &book, btc, true, U, 95 * U);
    w.send(ix, &[&ann.kp]).unwrap();
    w.check();
    assert_eq!(w.all_withdraw([&ann, &book.owner]), [20 * U, 55 * U]);
}

/// A price that is too old gets no quote from the book, however plain the order.
#[test]
fn no_resting_order_at_an_old_price() {
    let mut w = World::new();
    let btc = w.market();
    let program = Address::new_unique();
    w.svm.add_program(program, &elf("limit_book.so")).unwrap();
    let book = limit_book(&mut w, program, 50 * U);
    let ann = w.owner(25 * U);
    w.trade(btc, &ann, &book.owner, U).unwrap();
    rest(&mut w, &book, btc, true, U, PRICE);
    let ix = fill_ix(&w, &book, &ann, &[sell(btc, U)]);
    w.wait(MAX_STALENESS + 1);
    let error = w.send(ix.clone(), &[&ann.kp]).unwrap_err();
    assert!(error.contains("Custom(301)"), "{error}");
    w.prices(&[(btc, PRICE)]);
    w.send(ix, &[&ann.kp]).unwrap();
    w.check();
}

/// Lena's order rests while the price falls in another market. It is not filled as long as that loss is hidden, nor if
/// what stays lacks its maintenance margin. An order that closes enough is filled.
#[test]
fn a_resting_order_of_an_owner_in_trouble() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let program = Address::new_unique();
    w.svm.add_program(program, &elf("limit_book.so")).unwrap();
    let lena = limit_book(&mut w, program, 100 * U);
    let (cat, sam) = (w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(btc, &lena.owner, &cat, 2 * U).unwrap();
    w.trade(eth, &lena.owner, &cat, 6 * U).unwrap();
    rest(&mut w, &lena, btc, false, 2 * U, 96 * U);
    w.prices_without_keeper(&[(eth, 88 * U)]);
    let ix = fill_ix(&w, &lena, &sam, &[buy(btc, 2 * U)]);
    w.refused(ix.clone(), &[&sam.kp], "she has lost $72, and it is not booked");
    assert!(w.inner.is_empty(), "the book is not even asked");
    w.refresh(lena.owner.pfl);
    assert_eq!(w.money(&lena.owner), 28 * U);
    let error = w.send(ix, &[&sam.kp]).expect_err("$20 would be left, and the other position needs $26.40");
    assert!(error.contains("Custom(107)"), "{error}");
    rest(&mut w, &lena, eth, false, 6 * U, 86 * U);
    fill(&mut w, &lena, &sam, &[buy(eth, 6 * U)]).unwrap();
    assert_eq!((w.money(&lena.owner), w.markets_of(lena.owner.pfl)), (16 * U, vec![btc]));
    w.check();
}

/// A side is cut, so a position is not a whole number of contracts. The matcher is told it rounded down, the same as a
/// fill counts it: a matcher that fills exactly the told contracts leaves its maker flat, and not on the other side.
#[test]
fn a_fill_of_the_told_contracts_closes_a_cut_position() {
    let mut w = World::new();
    let btc = w.market_with(&Terms { im_bps: 1_050, ..w.terms() });
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, btc, 50 * U);
    let program = Address::new_unique();
    w.svm.add_program(program, &elf("test_matcher.so")).unwrap();
    let context = create_prog_acc(&mut w.svm, &program, PROP_AMM_SIZE);
    let amm = Amm { program, context, owner: w.owner(1_000 * U) };
    let choose = ix_set_portfolio_matcher(w.core, amm.owner.pfl, amm.owner.kp.pubkey(), Some(context));
    w.send(choose, &[&amm.owner.kp]).unwrap();
    let (ann, cat) = (w.owner(46 * U), w.owner(300 * U));
    let (dan, eve, bob) = (w.owner(300 * U), w.owner(300 * U), w.owner(300 * U));
    // the maker is short 10 of 13
    w.trade(btc, &ann, &amm.owner, 4 * U).unwrap();
    w.trade(btc, &cat, &amm.owner, 6 * U).unwrap();
    w.trade(btc, &eve, &dan, 3 * U).unwrap();
    // Ann owes more than she has: the short side is cut to 9 contracts for 13 units
    w.prices_without_keeper(&[(btc, 88 * U)]);
    w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
    w.keeper();

    let send = |w: &mut World, status: u32, units: u64| {
        let mut account = w.svm.get_account(&context).unwrap();
        account.data[..4].copy_from_slice(&MARKER.to_le_bytes());
        account.data[4..8].copy_from_slice(&status.to_le_bytes());
        for (at, word) in [(200, 88 * U), (208, units), (216, 1)] {
            account.data[at..at + 8].copy_from_slice(&word.to_le_bytes());
        }
        w.svm.set_account(context, account).unwrap();
        let ask = Ask { limit: 88 * U, ..sell(btc, units) };
        fill(w, &amm, &bob, &[ask])
    };
    // the request says what the maker has; a refused answer changes nothing
    send(&mut w, 7, U).unwrap_err();
    let had = told(&w)[0].maker_contracts;
    assert_eq!(had, 10 * U * 9 / 13); // 6.923076, not 6.923077
    send(&mut w, 0, had).unwrap();
    assert_eq!(w.units(&amm.owner, btc), 0);
    w.check();
}
