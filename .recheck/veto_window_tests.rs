//! Incentives: a change that a vote passed starts `delay - 1` whole epochs after it is applied at the earliest.
//! The promise is `VetoInTime` in `Percolator/Incentives/Audit/History.lean`.
use super::*;
use crate::incentives_kit::*;
use crate::world::elf;

const EPOCH: u64 = 1_000;
const START: u64 = 100;
const PASSED: u8 = 1;
const VETOED: u8 = 2;
const SET_RATE: u8 = 2;

struct Votes {
    svm: LiteSVM,
    payer: Keypair,
    inc: Address,
    gov: Address,
    realm: Address,
    cfg: Address,
}

/// A distributor whose changes wait for `delay` epochs, with one target. Its schedule starts at slot `START`.
fn distributor(delay: u64) -> Result<Votes, String> {
    let mut svm = mainnet_svm();
    let (payer, cfg) = (Keypair::new(), Keypair::new());
    svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
    let (inc, gov, realm) = (Address::new_unique(), Address::new_unique(), Address::new_unique());
    svm.add_program(inc, &elf("incentives_module.so")).unwrap();
    set_slot(&mut svm, START);
    let mint = Address::new_unique();
    let data = make_spl_mint(6, 0, &mint_auth(inc, cfg.pubkey()));
    let owner = TOKEN_PROGRAM_ID;
    svm.set_account(mint, Account { lamports: SPL_TOKEN_RENT_MIN, data, owner, executable: false, rent_epoch: 0 })
        .unwrap();
    let empty = Account { lamports: 100_000_000, data: vec![0; CFG_SIZE], owner: inc, executable: false, rent_epoch: 0 };
    svm.set_account(cfg.pubkey(), empty).unwrap();
    let schedule = Schedule { init_mint: 1_000, ramp: 0, terminal: 1_000, epoch_len: EPOCH, delay, max_targets: 4 };
    let init = ix_init(inc, cfg.pubkey(), mint, &schedule, gov, realm);
    send_ixs_try(&mut svm, &[init], &payer, &[&payer, &cfg])?;
    let first = First { key: Address::new_unique(), kind: 0, program: Address::new_unique(), weight: 5_000 };
    send_ok(&mut svm, ix_add_first(inc, cfg.pubkey(), payer.pubkey(), first, true), &payer, &[&payer, &cfg]);
    Ok(Votes { svm, payer, inc, gov, realm, cfg: cfg.pubkey() })
}

impl Votes {
    /// The Governance program has a proposal here for a new rate, passed or vetoed.
    fn proposal(&mut self, key: Address, state: u8, number: u64) {
        let mut data = b"GVRP".to_vec();
        data.extend([state, SET_RATE, 0, 0]);
        data.extend(self.realm.as_ref());
        data.extend(number.to_le_bytes());
        data.extend([0; 64]);
        for word in [5_000, START + EPOCH, 0, 0] {
            data.extend(u64::to_le_bytes(word));
        }
        assert_eq!(data.len(), 144);
        self.svm
            .set_account(key, Account { lamports: 10_000_000, data, owner: self.gov, executable: false, rent_epoch: 0 })
            .unwrap();
    }

    fn send(&mut self, ix: Instruction) -> Result<u64, String> {
        send_ixs_try(&mut self.svm, &[ix], &self.payer, &[&self.payer])
    }
}

/// A vote passes a new rate, and it is applied in the last slot of an epoch. If a veto of that vote has passed, the
/// rate can be taken back in the next slot and still in the last slot of the next epoch, with the shortest delay.
#[test]
fn a_change_applied_in_the_last_slot_of_an_epoch_can_be_vetoed() {
    let shortest = (0..5).find(|delay| distributor(*delay).is_ok()).unwrap();
    let last = START + EPOCH - 1;
    for later in [1, EPOCH] {
        let mut v = distributor(shortest).unwrap();
        let (change, payer) = (Address::new_unique(), v.payer.pubkey());
        v.proposal(change, PASSED, 1);
        set_slot(&mut v.svm, last);
        let cu = v.send(ix_apply_rate(v.inc, v.cfg, change, payer)).unwrap();
        println!("       [incentives] apply a rate: {cu} CU");
        assert_eq!(read_u64(&v.svm, &v.cfg, 168), 5_000, "the new rate waits");
        v.proposal(change, VETOED, 1);
        set_slot(&mut v.svm, last + later);
        v.send(ix_veto_rate(v.inc, v.cfg, change)).unwrap_or_else(|e| panic!("delay {shortest}, {later} slots later: {e}"));
        assert_eq!(read_u64(&v.svm, &v.cfg, 176), 0, "nothing waits");
    }
}

/// A delay of 1 epoch may be over in the next slot, so no config starts with it.
#[test]
fn a_delay_of_one_epoch_is_refused() {
    for delay in [0, 1] {
        let error = distributor(delay).map(|_| ()).expect_err("no time for a veto");
        assert!(error.contains("InvalidArgument"), "{error}");
    }
    distributor(2).map(|_| ()).unwrap();
}
