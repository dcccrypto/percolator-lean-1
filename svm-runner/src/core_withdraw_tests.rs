//! Core Op 7 `WithdrawCollateral` on the real virtual machine: what works, what is refused, and what it costs.
//! The promises are in `Percolator/Core/Audit/WithdrawCollateral.lean`.
use super::*;

/// The most compute units that a withdrawal may use with so many open positions.
const COST: [(usize, u64); 5] = [(0, 2_400), (1, 2_800), (2, 3_200), (3, 3_600), (8, 6_300)];

const INSUFFICIENT_MARGIN: u32 = 107;
const INSUFFICIENT_FUNDS: u32 = 108;
const OWNER_MISMATCH: u32 = 111;
const STALE_POSITION: u32 = 122;

/// Where the numbers of a portfolio are, and the places for its positions.
const FREE: usize = 104;
const PLACES: usize = 136;
const PLACE: usize = 96;

const DOLLAR: u64 = 1_000_000;
/// A price may be so many slots old.
const MAX_AGE: u64 = 100;

struct Owner {
    svm: LiteSVM,
    prog: Address,
    payer: Keypair,
    owner: Keypair,
    dex: Address,
    mint: Address,
    vault: Address,
    portfolio: Address,
    wallet: Address,
    markets: Vec<Address>,
}

fn put(data: &mut [u8], words: &[(usize, u64)], keys: &[(usize, &Address)]) {
    for (at, word) in words {
        data[*at..*at + 8].copy_from_slice(&word.to_le_bytes());
    }
    for (at, key) in keys {
        data[*at..*at + 32].copy_from_slice(key.as_ref());
    }
}

fn give(svm: &mut LiteSVM, prog: &Address, data: Vec<u8>) -> Address {
    let address = create_prog_acc(svm, prog, data.len());
    let mut account = svm.get_account(&address).unwrap();
    account.data = data;
    svm.set_account(address, account).unwrap();
    address
}

/// $1000 of free money, and one contract long at $100 in each market. Initial margin 10%, maintenance margin 5%.
fn start(markets: usize) -> Owner {
    let mut svm = LiteSVM::new();
    let (prog, payer, owner) = (Address::new_unique(), Keypair::new(), Keypair::new());
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
    svm.add_program(prog, &std::fs::read(repo_root().join("build/percolator.so")).unwrap()).unwrap();
    svm.warp_to_slot(10);
    let mint = Address::new_unique();
    let mut data = vec![0u8; 82];
    data[0..4].copy_from_slice(&1u32.to_le_bytes());
    data[44] = 6;
    data[45] = 1;
    svm.set_account(mint, Account { lamports: 10_000_000, data, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 })
        .unwrap();
    // the address of the vault depends on the address of the dex
    let dex = Keypair::new().pubkey();
    let (vault, bump) = Address::find_program_address(&[&b"dvlt"[..], dex.as_ref()], &prog);
    let mut data = vec![0x50, 0x44, 0x45, 0x58, bump, 6, 0, 0];
    data.resize(80, 0);
    put(&mut data, &[(72, 9)], &[(8, &mint), (40, &vault)]);
    svm.set_account(dex, Account { lamports: 10_000_000, data, owner: prog, executable: false, rent_epoch: 0 }).unwrap();
    let tokens = create_tok_acc(&mut svm, &mint, &vault, 10_000 * DOLLAR);
    let tokens = svm.get_account(&tokens).unwrap();
    svm.set_account(vault, tokens).unwrap();
    let wallet = create_tok_acc(&mut svm, &mint, &owner.pubkey(), 0);

    let markets: Vec<Address> = (0..markets as u64)
        .map(|id| {
            let mut data = vec![0u8; crate::new_market::MARKET_SIZE];
            data[0..4].copy_from_slice(b"MKTP");
            put(
                &mut data,
                &[
                    (8, id + 1), (208, 1000), (216, 500), (264, MAX_AGE), (280, 100 * DOLLAR), (288, 10), (304, 7), (312, 7),
                    (320, DOLLAR), (328, DOLLAR), (336, DOLLAR), (344, DOLLAR), (352, 2),
                ],
                &[(16, &dex)],
            );
            give(&mut svm, &prog, data)
        })
        .collect();
    let mut data = vec![0u8; PLACES + 8 * PLACE];
    data[0..4].copy_from_slice(b"PFLO");
    let n = markets.len() as u64;
    put(
        &mut data,
        &[(FREE, 1000 * DOLLAR), (112, 5 * n * DOLLAR), (120, 5 * n * DOLLAR), (128, 10 * n * DOLLAR)],
        &[(8, &dex), (40, &owner.pubkey())],
    );
    for (j, market) in markets.iter().enumerate() {
        let place = &mut data[PLACES + j * PLACE..];
        place[0] = 1;
        place[1] = 1;
        put(
            place,
            &[(8, j as u64 + 1), (48, DOLLAR), (56, 7), (72, 5 * DOLLAR), (80, 10 * DOLLAR), (88, 5 * DOLLAR)],
            &[(16, market)],
        );
    }
    let portfolio = give(&mut svm, &prog, data);
    Owner { svm, prog, payer, owner, dex, mint, vault, portfolio, wallet, markets }
}

impl Owner {
    fn withdraw(&self, amount: u64) -> Instruction {
        let ix = ix_withdraw_collateral(
            self.prog, self.dex, self.portfolio, self.owner.pubkey(), self.wallet, self.mint, self.vault, TOKEN_PROGRAM_ID,
            amount,
        );
        with_trailing_markets(ix, &self.markets)
    }

    /// The compute units, or the error.
    fn send(&mut self, ix: Instruction, signer: &Keypair) -> Result<u64, String> {
        self.svm.expire_blockhash();
        let message = Message::new(&[ix], Some(&self.payer.pubkey()));
        let tx = Transaction::new(&[&self.payer, signer], message, self.svm.latest_blockhash());
        self.svm.send_transaction(tx).map(|done| done.compute_units_consumed).map_err(|no| format!("{:?}", no.err))
    }

    fn take(&mut self, ix: Instruction) -> u64 {
        let owner = self.owner.insecure_clone();
        self.send(ix, &owner).unwrap()
    }

    fn refused(&mut self, ix: Instruction, signer: &Keypair, code: u32, why: &str) {
        let no = self.send(ix, signer).expect_err(why);
        assert_eq!(no, format!("InstructionError(0, Custom({code}))"), "{why}");
    }

    fn money(&self) -> (u64, u64, u64) {
        (
            read_u64(&self.svm, &self.portfolio, FREE),
            token_amount(&self.svm, &self.wallet),
            token_amount(&self.svm, &self.vault),
        )
    }
}

#[test]
fn withdraw_pays_exactly_and_costs_little() {
    for (markets, most) in COST {
        let mut o = start(markets);
        let amount = 2 * DOLLAR;
        let (free, mine, vault) = o.money();
        let data = |o: &Owner, key: &Address| o.svm.get_account(key).unwrap().data;
        let (dex, before) = (data(&o, &o.dex), data(&o, &o.portfolio));
        let units = o.take(o.withdraw(amount));
        assert_eq!(o.money(), (free - amount, mine + amount, vault - amount));
        // the dex stays, and in the portfolio only the free money changes
        assert_eq!(data(&o, &o.dex), dex);
        let after = data(&o, &o.portfolio);
        assert!((0..after.len()).all(|i| (FREE..FREE + 8).contains(&i) || after[i] == before[i]));
        println!("       [withdraw] {markets} positions: {units} CU");
        assert!(units <= most, "{markets} positions: {units} CU, at most {most}");
    }
}

#[test]
fn withdraw_leaves_exactly_the_initial_margin() {
    let mut o = start(1);
    let owner = o.owner.insecure_clone();
    // $1000 free and $5 locked, less the initial margin of $10
    let most = 995 * DOLLAR;
    o.refused(o.withdraw(1000 * DOLLAR + 1), &owner, INSUFFICIENT_FUNDS, "more than the free money");
    o.refused(o.withdraw(most + 1), &owner, INSUFFICIENT_MARGIN, "one more than the margin allows");
    o.take(o.withdraw(most));
}

#[test]
fn withdraw_refuses_others_missing_markets_and_old_prices() {
    let mut o = start(2);
    let (owner, other) = (o.owner.insecure_clone(), Keypair::new());
    let mut ix = o.withdraw(1);
    ix.accounts[2].pubkey = other.pubkey();
    o.refused(ix, &other, OWNER_MISMATCH, "not the owner");
    let mut ix = o.withdraw(1);
    ix.accounts.pop();
    o.refused(ix, &owner, STALE_POSITION, "a market is missing");
    // an account that nobody asked for does no harm behind the markets
    let mut ix = o.withdraw(1);
    ix.accounts.push(AccountMeta::new_readonly(other.pubkey(), false));
    o.take(ix);
    o.svm.warp_to_slot(10 + MAX_AGE);
    o.take(o.withdraw(1));
    o.svm.warp_to_slot(11 + MAX_AGE);
    o.refused(o.withdraw(1), &owner, STALE_POSITION, "the price is one slot too old");
}

#[test]
fn withdraw_needs_no_price_without_positions() {
    let mut o = start(0);
    o.svm.warp_to_slot(1_000_000);
    o.take(o.withdraw(1000 * DOLLAR));
    assert_eq!(o.money().0, 0);
}
