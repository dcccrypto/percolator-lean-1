//! A new market for the tests: Core Op 2, and then the first price of its oracle (Op 4).
//! What Op 2 asks for: `Percolator/Core/Audit/CreateMarket.lean`.
use super::*;

/// The size of a market account.
pub(crate) const MARKET_SIZE: usize = 464;
/// No key: "nobody".
pub(crate) const NOBODY: Address = Address::new_from_array([0; 32]);

/// What the creator asks for, in the order of the data.
#[derive(Clone)]
pub(crate) struct Terms {
    pub im_bps: u64,
    pub mm_bps: u64,
    pub liq_fee_bps: u64,
    pub trade_fee_bps: u64,
    pub max_move_bps: u64,
    pub max_oi: u64,
    pub max_staleness: u64,
    pub min_mm: u64,
    pub funding_cfg: u64,
    pub max_front_bps: u64,
    pub reward_recipient: Address,
    pub insurance_auth: Address,
    pub buffer_auth: Address,
    pub rent_to: Address,
    /// Only where the program has this field (issue 485).
    pub min_buffer_bps: u64,
}

impl Terms {
    /// Margins of 10% and 5%, steps of 0.75%, a takeover fee of 1%, no trading fee and no funding.
    /// `creator` receives the rewards, what is left at the end, and the SOL of the account.
    pub(crate) fn of(creator: Address) -> Terms {
        Terms {
            im_bps: 1000, mm_bps: 500, liq_fee_bps: 100, trade_fee_bps: 0, max_move_bps: 75,
            max_oi: 1_000_000 * POS_SCALE, max_staleness: 200, min_mm: 1, funding_cfg: 0, max_front_bps: 5000,
            reward_recipient: creator, insurance_auth: NOBODY, buffer_auth: NOBODY, rent_to: creator, min_buffer_bps: 0,
        }
    }

    pub(crate) fn data(&self) -> Vec<u8> {
        let mut data = vec![2u8];
        for number in [
            self.im_bps, self.mm_bps, self.liq_fee_bps, self.trade_fee_bps, self.max_move_bps, self.max_oi,
            self.max_staleness, self.min_mm, self.funding_cfg, self.max_front_bps,
        ] {
            data.extend_from_slice(&number.to_le_bytes());
        }
        for key in [self.reward_recipient, self.insurance_auth, self.buffer_auth, self.rent_to] {
            data.extend_from_slice(key.as_ref());
        }
        if crate::world::has("Market", "minBufferBps") {
            data.extend_from_slice(&self.min_buffer_bps.to_le_bytes());
        }
        data
    }
}

/// `market` signs. `oracle` need not: it is only written down.
pub(crate) fn ix_new_market(
    prog: Address, dex: Address, market: Address, mint: Address, oracle: Address, terms: &Terms,
) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(market, true),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(oracle, false),
        ],
        data: terms.data(),
    }
}

/// A market without a price. For an oracle that is a program: its own crank gives the first price.
pub(crate) fn market_without_price(
    svm: &mut LiteSVM, payer: &Keypair, prog: Address, dex: Address, mint: Address, oracle: Address, terms: &Terms,
) -> Address {
    let market = create_prog_acc_kp(svm, &prog, crate::world::size("Market"));
    send_ok(svm, ix_new_market(prog, dex, market.pubkey(), mint, oracle, terms), payer, &[payer, &market]);
    market.pubkey()
}

/// A market with its first price, one slot later: a price is refused in the slot of the creation. No step limits a
/// first price.
pub(crate) fn market_at(
    svm: &mut LiteSVM, payer: &Keypair, prog: Address, dex: Address, mint: Address, oracle: &Keypair, price: u64,
    terms: &Terms,
) -> Address {
    let market = market_without_price(svm, payer, prog, dex, mint, oracle.pubkey(), terms);
    set_slot(svm, get_slot(svm) + 1);
    send_ok(svm, ix_update_oracle(prog, market, oracle.pubkey(), price), payer, &[payer, oracle]);
    market
}
