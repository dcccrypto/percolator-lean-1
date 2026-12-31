//! Core Op 2 `CreateMarket` on the real virtual machine: what works, what is refused, and what it costs.
//! The promises are in `Percolator/Core/Audit/CreateMarket.lean`.
use super::*;
use crate::new_market::{market_at, Terms, MARKET_SIZE};

/// The most compute units that a new market may use.
const COST: u64 = 800;
const MAX_STALENESS: u64 = 1_512_000;

/// Places of the numbers in the data. Eight bytes each.
const MM_BPS: usize = 9;
const TRADE_FEE_BPS: usize = 25;
const MAX_STALENESS_AT: usize = 49;
/// Places of the keys in the data.
const REWARD_RECIPIENT: usize = 81;
const CROSS_MARGIN_BUFFER_AUTH: usize = 113;
const RENT_TO: usize = 177;
const BANKRUPTCY_BUFFER_SHARE: usize = 209;

struct New {
    svm: LiteSVM,
    prog: Address,
    payer: Keypair,
    metas: Vec<AccountMeta>,
    market: Keypair,
}

/// A dex whose next market gets the number 7, and an unused account for the market.
fn start() -> New {
    let mut svm = LiteSVM::new();
    let (prog, payer) = (Address::new_unique(), Keypair::new());
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
    svm.add_program(prog, &std::fs::read(repo_root().join("build/percolator.so")).unwrap()).unwrap();
    let (mint, oracle) = (Address::new_unique(), Address::new_unique());
    let mut data = vec![0x50, 0x44, 0x45, 0x58, 255, 6, 0, 0];
    data.extend_from_slice(mint.as_ref());
    data.extend_from_slice(Address::new_unique().as_ref());
    data.extend_from_slice(&7u64.to_le_bytes());
    assert_eq!(data.len(), 80);
    let dex = create_prog_acc(&mut svm, &prog, data.len());
    let mut account = svm.get_account(&dex).unwrap();
    account.data = data;
    svm.set_account(dex, account).unwrap();
    let market = create_prog_acc_kp(&mut svm, &prog, MARKET_SIZE);
    let metas = vec![
        AccountMeta::new(dex, false),
        AccountMeta::new(market.pubkey(), true),
        AccountMeta::new_readonly(mint, false),
        AccountMeta::new_readonly(oracle, false),
    ];
    New { svm, prog, payer, metas, market }
}

/// Margins of 10% and 4.61%, the least for steps of 0.8% and a takeover fee of 0.5%.
fn terms() -> Vec<u8> {
    let mut data = vec![2u8];
    for number in [1000u64, 461, 50, 5, 80, 1_000_000, MAX_STALENESS, 1, 0, 5000] {
        data.extend_from_slice(&number.to_le_bytes());
    }
    for key in [1u8, 2, 0, 4] {
        data.extend_from_slice(&[key; 32]);
    }
    data.extend_from_slice(&500u64.to_le_bytes()); // the bankruptcy buffer's share
    assert_eq!(data.len(), 217);
    data
}

fn with(at: usize, number: u64) -> Vec<u8> {
    let mut data = terms();
    data[at..at + 8].copy_from_slice(&number.to_le_bytes());
    data
}

fn without(mut data: Vec<u8>, key: usize) -> Vec<u8> {
    data[key..key + 32].fill(0);
    data
}

impl New {
    /// The compute units, or the error.
    fn send(&mut self, data: Vec<u8>) -> Result<u64, String> {
        self.svm.expire_blockhash();
        let ix = Instruction { program_id: self.prog, accounts: self.metas.clone(), data };
        let message = Message::new(&[ix], Some(&self.payer.pubkey()));
        let mut keys = vec![&self.payer];
        if self.metas[1].is_signer {
            keys.push(&self.market);
        }
        let tx = Transaction::new(&keys, message, self.svm.latest_blockhash());
        self.svm.send_transaction(tx).map(|d| d.compute_units_consumed).map_err(|no| format!("{:?}", no.err))
    }
}

#[test]
fn a_new_market_is_what_was_asked_for() {
    let mut n = start();
    let (dex, market) = (n.metas[0].pubkey, n.metas[1].pubkey);
    let before = n.svm.get_account(&dex).unwrap();
    let units = n.send(terms()).unwrap();
    println!("       [create market] {units} CU");
    assert!(units <= COST, "{units} CU, at most {COST}");
    // in the dex only the next number changes
    let mut expected = before.data;
    expected[72..80].copy_from_slice(&8u64.to_le_bytes());
    let after = n.svm.get_account(&dex).unwrap();
    assert_eq!((after.data, after.lamports, after.owner), (expected, before.lamports, before.owner));
    let data = n.svm.get_account(&market).unwrap().data;
    let word = |at: usize| u64::from_le_bytes(data[at..at + 8].try_into().unwrap());
    // number, dex, oracle, no price
    assert_eq!(word(8), 7);
    assert_eq!(&data[16..48], dex.as_ref());
    assert_eq!(&data[48..80], n.metas[3].pubkey.as_ref());
    assert_eq!(word(280), 0);
    assert_eq!(word(464), 500);
    // reward key, cross-margin buffer key, no bankruptcy buffer key, and who gets the SOL back
    for (at, key) in [(80, 1u8), (112, 2), (144, 0), (176, 4)] {
        assert_eq!(data[at..at + 32], [key; 32]);
    }
    // the same account cannot become a market twice
    assert!(n.send(terms()).is_err());
}

#[test]
fn the_limits_from_both_sides() {
    for (data, works, why) in [
        (with(MM_BPS, 461), true, "the least margin for five moves and the fee"),
        (with(MM_BPS, 460), false, "one less"),
        (with(MM_BPS, 912), true, "the initial margin covers one move against a short: 912 + 80 + 8"),
        (with(MM_BPS, 913), false, "it does not"),
        (with(MAX_STALENESS_AT, MAX_STALENESS), true, "the longest silence"),
        (with(MAX_STALENESS_AT, MAX_STALENESS + 1), false, "one slot more"),
        (without(terms(), RENT_TO), false, "nobody gets the SOL back"),
        (without(terms(), CROSS_MARGIN_BUFFER_AUTH), true, "the reward recipient gets what is left"),
        (without(terms(), REWARD_RECIPIENT), false, "nobody gets the trading fees"),
        (without(with(TRADE_FEE_BPS, 0), REWARD_RECIPIENT), true, "there are no trading fees"),
        (terms()[..216].to_vec(), false, "one byte less"),
        (with(BANKRUPTCY_BUFFER_SHARE, 10_000), true, "a bankruptcy buffer share of all that is open"),
        (with(BANKRUPTCY_BUFFER_SHARE, 10_001), false, "more than that"),
        ([terms(), vec![0]].concat(), false, "one byte more"),
    ] {
        let sent = start().send(data);
        assert_eq!(sent.is_ok(), works, "{why}: {sent:?}");
    }
}

#[test]
fn the_accounts_must_be_right() {
    let changes: [(&str, fn(&mut New)); 5] = [
        ("the market does not sign", |n| n.metas[1].is_signer = false),
        ("a fifth account", |n| n.metas.push(AccountMeta::new_readonly(Address::new_unique(), false))),
        ("only three accounts", |n| n.metas.truncate(3)),
        ("another mint", |n| n.metas[2].pubkey = Address::new_unique()),
        ("the market account was used", |n| {
            let mut used = n.svm.get_account(&n.market.pubkey()).unwrap();
            used.data[0] = 1;
            n.svm.set_account(n.market.pubkey(), used).unwrap();
        }),
    ];
    for (why, change) in changes {
        let mut n = start();
        change(&mut n);
        assert!(n.send(terms()).is_err(), "{why}");
    }
}

/// What the other tests start from: the default terms are accepted, and the oracle gives the first price.
#[test]
fn a_market_for_the_other_tests() {
    let mut n = start();
    let oracle = Keypair::new();
    let terms = Terms::of(n.payer.pubkey());
    let (dex, mint) = (n.metas[0].pubkey, n.metas[2].pubkey);
    let market = market_at(&mut n.svm, &n.payer, n.prog, dex, mint, &oracle, 100 * POS_SCALE, &terms);
    let data = n.svm.get_account(&market).unwrap().data;
    assert_eq!(data[280..288], (100 * POS_SCALE).to_le_bytes());
}
