//! Incentives: until an added target starts, the vote that added it can be vetoed, whatever else is voted.
//! The promise is `AddedUntilStart` in `Percolator/Incentives/Audit/History.lean`.
use super::*;
use crate::incentives_kit::*;
use crate::world::elf;

const EPOCH: u64 = 1_000;
const START: u64 = 100;
const DELAY: u64 = 2;
const PASSED: u8 = 1;
const VETOED: u8 = 2;
const ADD_TARGET: u8 = 0;
const SET_WEIGHT: u8 = 1;

struct Votes {
    svm: LiteSVM,
    payer: Keypair,
    inc: Address,
    gov: Address,
    realm: Address,
    cfg: Address,
    first: Address,
}

#[derive(Clone, Copy)]
struct Vote {
    at: Address,
    number: u64,
    kind: u8,
    key: Address,
    receipts: Address,
    weight: u64,
}

/// A distributor for at most two targets. The first one has half of the weight.
fn distributor() -> Votes {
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
    let schedule = Schedule { init_mint: 1_000, ramp: 0, terminal: 1_000, epoch_len: EPOCH, delay: DELAY, max_targets: 2 };
    send_ok(&mut svm, ix_init(inc, cfg.pubkey(), mint, &schedule, gov, realm), &payer, &[&payer, &cfg]);
    let key = Address::new_unique();
    let first = First { key, kind: 0, program: Address::new_unique(), weight: 5_000 };
    send_ok(&mut svm, ix_add_first(inc, cfg.pubkey(), payer.pubkey(), first, true), &payer, &[&payer, &cfg]);
    let first = target_of(inc, cfg.pubkey(), key);
    Votes { svm, payer, inc, gov, realm, cfg: cfg.pubkey(), first }
}

impl Votes {
    /// The Governance program has this proposal, passed or vetoed.
    fn proposal(&mut self, v: Vote, state: u8) {
        let mut data = b"GVRP".to_vec();
        data.extend([state, v.kind, 0, 0]);
        data.extend(self.realm.as_ref());
        data.extend(v.number.to_le_bytes());
        data.extend(v.key.as_ref());
        data.extend(v.receipts.as_ref());
        for word in [v.weight, START + EPOCH, 0, 0] {
            data.extend(u64::to_le_bytes(word));
        }
        assert_eq!(data.len(), 144);
        self.svm
            .set_account(v.at, Account { lamports: 10_000_000, data, owner: self.gov, executable: false, rent_epoch: 0 })
            .unwrap();
    }

    fn send(&mut self, ix: Instruction) -> Result<u64, String> {
        send_ixs_try(&mut self.svm, &[ix], &self.payer, &[&self.payer])
    }

    fn add(&mut self, v: Vote) -> Result<u64, String> {
        self.send(ix_add_target(self.inc, self.cfg, v.at, self.payer.pubkey(), v.key))
    }

    fn weigh(&mut self, v: Vote) -> Result<u64, String> {
        self.send(ix_apply_weight(self.inc, self.cfg, v.at, self.payer.pubkey(), v.key))
    }

    fn veto_add(&mut self, v: Vote) -> Result<u64, String> {
        let target = target_of(self.inc, self.cfg, v.key);
        self.send(ix_veto_add(self.inc, self.cfg, v.at, target, self.payer.pubkey()))
    }
}

fn vote(number: u64, kind: u8, key: Address, weight: u64) -> Vote {
    Vote { at: Address::new_unique(), number, kind, key, receipts: Address::new_unique(), weight }
}

/// Votes 1 and 2 add Vic's new vault with a false receipt program and give it the weight 0, in one slot. All holders
/// veto both. The target goes, and a third vote adds the vault with the right program.
#[test]
fn a_second_vote_does_not_save_an_added_target_from_its_veto() {
    for later in [0, EPOCH - 1, DELAY * EPOCH - 1] {
        let mut v = distributor();
        let vault = Address::new_unique();
        let target = target_of(v.inc, v.cfg, vault);
        let (added, weight) = (vote(1, ADD_TARGET, vault, 0), vote(2, SET_WEIGHT, target, 0));
        v.proposal(added, PASSED);
        v.proposal(weight, PASSED);
        v.add(added).unwrap();
        let second = v.weigh(weight);
        assert_eq!(read_u64(&v.svm, &v.cfg, 184), 2, "both places are taken");

        v.proposal(added, VETOED);
        v.proposal(weight, VETOED);
        set_slot(&mut v.svm, START + later);
        if second.is_ok() {
            v.send(ix_veto_weight(v.inc, v.cfg, weight.at, target)).unwrap();
        }
        v.veto_add(added).unwrap_or_else(|e| panic!("all holders veto the target, and it stays: {e}"));
        assert_eq!(lamports(&v.svm, &target), 0, "the target is closed");
        assert_eq!(read_u64(&v.svm, &v.cfg, 184), 1, "its place is free");

        let right = vote(3, ADD_TARGET, vault, 5_000);
        v.proposal(right, PASSED);
        v.add(right).unwrap();
        assert_eq!(&v.svm.get_account(&target).unwrap().data[72..104], right.receipts.as_ref());
    }
}

/// The other vote is not lost: it is refused up to the last slot before the target starts, and goes through then.
#[test]
fn the_second_vote_goes_through_when_the_target_starts() {
    let mut v = distributor();
    let vault = Address::new_unique();
    let target = target_of(v.inc, v.cfg, vault);
    let (added, weight) = (vote(1, ADD_TARGET, vault, 2_000), vote(2, SET_WEIGHT, target, 3_000));
    v.proposal(added, PASSED);
    v.proposal(weight, PASSED);
    v.add(added).unwrap();
    let starts = START + DELAY * EPOCH;
    for slot in [START, starts - 1] {
        set_slot(&mut v.svm, slot);
        let error = v.weigh(weight).expect_err("the target has not started");
        assert!(error.contains("InvalidArgument"), "{error}");
    }
    set_slot(&mut v.svm, starts);
    v.weigh(weight).unwrap();
    assert_eq!(read_u64(&v.svm, &target, 104), 2_000, "the first weight is in force");
    assert_eq!(read_u64(&v.svm, &target, 112), 3_000, "the next one waits");
}

/// For a target with a weight in force nothing is new: a later vote takes the place of one that waits.
#[test]
fn a_later_weight_still_replaces_one_that_waits() {
    let mut v = distributor();
    let target = v.first;
    for (number, weight) in [(1, 4_000), (2, 3_000)] {
        let change = vote(number, SET_WEIGHT, target, weight);
        v.proposal(change, PASSED);
        let cu = v.weigh(change).unwrap();
        println!("       [incentives] apply weight {number}: {cu} CU");
        assert_eq!(read_u64(&v.svm, &target, 112), weight);
    }
}
