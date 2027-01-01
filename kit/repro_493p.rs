//! #493: a retired target still counts against `maxTargets`. Proposals are written as accounts, so no vote is run.
use super::*;
use crate::incentives_kit::*;
use crate::world::elf;

const PROP_MAGIC: u32 = 0x50525647;

#[test]
fn a_retired_target_still_takes_a_place() {
    assert!(third_target(2).is_err(), "max_targets 2: the place of the retired target is not free");
    assert!(third_target(3).is_ok(), "max_targets 3: control");
}

fn third_target(max_targets: u64) -> Result<u64, String> {
    let mut svm = mainnet_svm();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
    let (gov, inc) = (Keypair::new().pubkey(), Keypair::new().pubkey());
    svm.add_program(inc, &elf("incentives_module.so")).unwrap();
    set_slot(&mut svm, 1_000);
    let realm = set_realm(&mut svm, gov, 100);
    let cfg = Keypair::new();
    let mint = Keypair::new().pubkey();
    svm.set_account(mint, Account { lamports: SPL_TOKEN_RENT_MIN, data: make_spl_mint(0, 100, &mint_auth(inc, cfg.pubkey())),
        owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    svm.set_account(cfg.pubkey(), Account { lamports: 100_000_000, data: vec![0u8; CFG_SIZE], owner: inc,
        executable: false, rent_epoch: 0 }).unwrap();
    let (t1, t2, t3) = (Keypair::new().pubkey(), Keypair::new().pubkey(), Keypair::new().pubkey());
    let receipts = Keypair::new().pubkey();
    let s = Schedule { init_mint: 1_000_000, ramp: 0, terminal: 1_000_000, epoch_len: 1_000, delay: 1, max_targets };
    init_with_targets(&mut svm, inc, &payer, &cfg, mint, &s, gov, realm, &[
        First { key: t1, kind: 0, program: receipts, weight: 5_000 },
        First { key: t2, kind: 0, program: receipts, weight: 1_000 },
    ]);

    // A passed proposal of `gov`: kind 0 adds a target, kind 1 sets a weight.
    let proposal = |svm: &mut LiteSVM, kind: u8, id: u64, key: Address, value: u64, voted: u64| {
        let mut d = vec![0u8; 144];
        d[0..4].copy_from_slice(&PROP_MAGIC.to_le_bytes());
        d[4] = 1;
        d[5] = kind;
        d[8..40].copy_from_slice(realm.as_ref());
        d[40..48].copy_from_slice(&id.to_le_bytes());
        d[48..80].copy_from_slice(key.as_ref());
        d[80..112].copy_from_slice(receipts.as_ref());
        d[112..120].copy_from_slice(&value.to_le_bytes());
        d[120..128].copy_from_slice(&voted.to_le_bytes());
        let k = Keypair::new().pubkey();
        svm.set_account(k, Account { lamports: 10_000_000, data: d, owner: gov, executable: false, rent_epoch: 0 }).unwrap();
        k
    };

    // T2 is retired: weight 0, then the pool of the first epoch without it.
    let second = target_of(inc, cfg.pubkey(), t2);
    let retire = proposal(&mut svm, 1, 1, second, 0, 1_000);
    send_ok(&mut svm, ix_apply_weight(inc, cfg.pubkey(), retire, payer.pubkey(), second), &payer, &[&payer]);
    set_slot(&mut svm, 4_000);
    send_ok(&mut svm, ix_open_pool(inc, cfg.pubkey(), second, payer.pubkey(), 3), &payer, &[&payer]);

    let add = proposal(&mut svm, 0, 2, t3, 1_000, 4_000);
    send_ixs_try(&mut svm, &[ix_add_target(inc, cfg.pubkey(), add, payer.pubkey(), t3)], &payer, &[&payer])
}
