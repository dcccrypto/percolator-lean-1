use litesvm::LiteSVM;
use sha2::{Digest, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

const TOKEN_PROGRAM_ID: Address =
    Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const SYSTEM_PROGRAM_ID: Address =
    Address::from_str_const("11111111111111111111111111111111");

const DEX_SIZE: usize = 136;
const DEX_VAULT_BALANCE: usize = 88;
const DEX_TOTAL_CAPITAL: usize = 96;
const DEX_TOTAL_INSURANCE: usize = 104;
const DEX_TOTAL_RESIDUAL: usize = 112;
const DEX_TOTAL_REWARDS: usize = 120;
const DEX_TOTAL_BUFFER: usize = 128;

const MKT_SIZE: usize = 464;
const MKT_INSURANCE: usize = 184;
const MKT_INS_FRONTED: usize = 360;
const MKT_REALIZED_POOL: usize = 176;
const MKT_MARK_PRICE: usize = 80;
const MKT_LAST_ORACLE_SLOT: usize = 88;

const PFL_SIZE: usize = 976;
const INS_REC_SIZE: usize = 136;
const INS_REC_SHARES: usize = 8;
const POS_SCALE: u64 = 1_000_000;

// Same environment as percolator-lean svm-runner `mainnet_svm()`: mainnet slot 483181481, 258 gates.
fn mainnet_svm() -> LiteSVM {
    use agave_feature_set::*;
    let mut features = LiteSVM::mainnet_feature_set();
    for (gate, slot) in [
        (virtual_address_space_adjustments::ID, 473_472_000),
        (account_data_direct_mapping::ID, 473_904_000),
        (direct_account_pointers_in_program_input::ID, 476_064_000),
        (enable_sha512_syscall::ID, 476_496_000),
        (set_lamports_per_byte_to_2575::ID, 479_520_000),
        (disable_sbpf_v0_v1_v2_deployment::ID, 479_952_000),
    ] {
        features.activate(&gate, slot);
    }
    assert_eq!(features.active().len(), 258);
    LiteSVM::default()
        .with_feature_set(features)
        .with_builtins()
        .with_lamports(1_000_000_000_000_000)
        .with_sysvars()
        .with_feature_accounts()
        .with_default_programs()
        .with_sigverify(true)
        .with_blockhash_check(true)
}

fn set_slot(svm: &mut LiteSVM, slot: u64) {
    let mut c: Clock = svm.get_sysvar();
    c.slot = slot;
    svm.set_sysvar(&c);
}

fn read_u64(svm: &LiteSVM, addr: &Address, off: usize) -> u64 {
    let acc = svm.get_account(addr).expect("account exists");
    u64::from_le_bytes(acc.data[off..off + 8].try_into().unwrap())
}

fn create_prog_acc(svm: &mut LiteSVM, owner: &Address, size: usize) -> Address {
    let kp = Keypair::new();
    svm.set_account(
        kp.pubkey(),
        Account {
            lamports: 100_000_000,
            data: vec![0u8; size],
            owner: *owner,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    kp.pubkey()
}

fn create_prog_acc_kp(svm: &mut LiteSVM, owner: &Address, size: usize) -> Keypair {
    let kp = Keypair::new();
    svm.set_account(
        kp.pubkey(),
        Account {
            lamports: 100_000_000,
            data: vec![0u8; size],
            owner: *owner,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    kp
}

fn create_mint(svm: &mut LiteSVM, decimals: u8, supply: u64) -> Address {
    let kp = Keypair::new();
    let mut data = vec![0u8; 82];
    data[36..44].copy_from_slice(&supply.to_le_bytes());
    data[44] = decimals;
    data[45] = 1; // is_initialized
    svm.set_account(
        kp.pubkey(),
        Account {
            lamports: 10_000_000,
            data,
            owner: TOKEN_PROGRAM_ID,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    kp.pubkey()
}

fn create_tok_acc(svm: &mut LiteSVM, mint: &Address, owner: &Address, amount: u64) -> Address {
    let kp = Keypair::new();
    let mut data = vec![0u8; 165];
    data[0..32].copy_from_slice(mint.as_ref());
    data[32..64].copy_from_slice(owner.as_ref());
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    data[108] = 1; // Initialized
    svm.set_account(
        kp.pubkey(),
        Account {
            lamports: 10_000_000,
            data,
            owner: TOKEN_PROGRAM_ID,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    kp.pubkey()
}

fn send_ok(svm: &mut LiteSVM, ix: Instruction, payer: &Keypair, signers: &[&Keypair]) {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(signers, msg, bh);
    svm.send_transaction(tx).expect("expected tx to succeed");
}

fn send_err(svm: &mut LiteSVM, ix: Instruction, payer: &Keypair, signers: &[&Keypair]) -> String {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(signers, msg, bh);
    match svm.send_transaction(tx) {
        Ok(_) => panic!("expected tx to fail, but it SUCCEEDED"),
        Err(e) => format!("{:?}", e.err),
    }
}

fn ix_init_dex(
    prog: Address, dex: Address, admin: Address, mint: Address, vault_pda: Address, bump: u8,
) -> Instruction {
    let mut data = vec![0u8; 12];
    data[0] = 0;
    data[1] = bump;
    data[2] = 6; // decimals
    data[3] = 0; // allow_freeze
    data[4..12].copy_from_slice(&2_039_280u64.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(admin, true),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
        data,
    }
}

fn ix_create_market(
    prog: Address, dex: Address, mkt: Address, mint: Address, oracle_auth: Address,
    creator: Address, init_price: u64, max_front_bps: u16, ins_auth: Address,
) -> Instruction {
    let mut data = vec![0u8; 155];
    data[0] = 2;
    data[1..9].copy_from_slice(&init_price.to_le_bytes());
    data[9..17].copy_from_slice(&1000u64.to_le_bytes()); // im_bps 10%
    data[17..25].copy_from_slice(&600u64.to_le_bytes()); // mm_bps 6%
    data[25..33].copy_from_slice(&50u64.to_le_bytes());  // liq_fee_bps
    data[33..41].copy_from_slice(&0u64.to_le_bytes());   // trade_fee_bps
    data[41..49].copy_from_slice(&100u64.to_le_bytes()); // max_move_bps 1% (k5=501 <= mm=600, mm+move=700 <= im=1000)
    data[49..57].copy_from_slice(&(1_000_000 * POS_SCALE).to_le_bytes()); // max_oi
    data[57..65].copy_from_slice(&10u64.to_le_bytes());  // exit_window
    data[65..73].copy_from_slice(&500u64.to_le_bytes()); // max_staleness
    data[73..81].copy_from_slice(&1u64.to_le_bytes());   // min_mm
    data[121..123].copy_from_slice(&max_front_bps.to_le_bytes());
    data[123..155].copy_from_slice(ins_auth.as_ref());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(oracle_auth, false),
            AccountMeta::new_readonly(creator, true),
        ],
        data,
    }
}

fn ix_init_portfolio(prog: Address, dex: Address, pfl: Address, owner: Address) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(pfl, false),
            AccountMeta::new_readonly(owner, true),
        ],
        data: vec![5],
    }
}

fn ix_deposit_collateral(
    prog: Address, dex: Address, pfl: Address, owner: Address, owner_tok: Address,
    mint: Address, vault_pda: Address, amount: u64,
) -> Instruction {
    let mut data = vec![6u8];
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(pfl, false),
            AccountMeta::new_readonly(owner, true),
            AccountMeta::new(owner_tok, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ],
        data,
    }
}

fn ix_withdraw_collateral(
    prog: Address, dex: Address, pfl: Address, owner: Address, dest_tok: Address,
    mint: Address, vault_pda: Address, mkt: Address, amount: u64,
) -> Instruction {
    let mut data = vec![7u8];
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(pfl, false),
            AccountMeta::new_readonly(owner, true),
            AccountMeta::new(dest_tok, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            AccountMeta::new_readonly(mkt, false),
        ],
        data,
    }
}

fn ix_deposit_insurance(
    prog: Address, dex: Address, mkt: Address, depositor: Address, src_tok: Address,
    mint: Address, vault_pda: Address, amount: u64,
) -> Instruction {
    let mut data = vec![8u8];
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new_readonly(depositor, true),
            AccountMeta::new(src_tok, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ],
        data,
    }
}

fn ix_update_oracle(prog: Address, mkt: Address, oracle_auth: Address, new_price: u64) -> Instruction {
    let mut data = vec![0u8; 18];
    data[0] = 4;
    data[1..9].copy_from_slice(&new_price.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(mkt, false),
            AccountMeta::new_readonly(oracle_auth, true),
        ],
        data,
    }
}

fn ix_trade(
    prog: Address, dex: Address, mkt: Address,
    pfl_l: Address, owner_l: Address, pfl_s: Address, owner_s: Address,
    mode: u8, qty: u64,
) -> Instruction {
    let mut data = vec![0u8; 18];
    data[0] = 11;
    data[1] = mode;
    data[2..10].copy_from_slice(&qty.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new(pfl_l, false),
            AccountMeta::new_readonly(owner_l, true),
            AccountMeta::new(pfl_s, false),
            AccountMeta::new_readonly(owner_s, true),
        ],
        data,
    }
}

fn ix_refresh_leg(prog: Address, dex: Address, mkt: Address, pfl: Address) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new(pfl, false),
        ],
        data: vec![10, 0],
    }
}

fn ix_ins_init_pool(
    ins_prog: Address, pool: Address, payer: Address, mkt: Address, dex: Address,
    mint: Address, perc_prog: Address, bump: u8, cooldown: u64, delay: u64,
) -> Instruction {
    let mut data = vec![0u8];
    data.push(bump);
    data.extend_from_slice(&cooldown.to_le_bytes());
    data.extend_from_slice(&2_060_160u64.to_le_bytes());
    data.extend_from_slice(&delay.to_le_bytes());
    data.push(0u8); // poolKind = 0 (Insurance)
    Instruction {
        program_id: ins_prog,
        accounts: vec![
            AccountMeta::new(pool, false),
            AccountMeta::new(payer, true),
            AccountMeta::new_readonly(mkt, false),
            AccountMeta::new_readonly(dex, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(perc_prog, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
        data,
    }
}

fn ix_ins_deposit(
    ins_prog: Address, pool: Address, receipt: Address, receipt_signer: bool, owner: Address,
    dex: Address, mkt: Address, src_tok: Address, mint: Address, vault_pda: Address,
    perc_prog: Address, amount: u64,
) -> Instruction {
    let mut data = vec![1u8];
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: ins_prog,
        accounts: vec![
            AccountMeta::new(pool, false),
            AccountMeta::new(receipt, receipt_signer),
            AccountMeta::new_readonly(owner, true),
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new(src_tok, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            AccountMeta::new_readonly(perc_prog, false),
        ],
        data,
    }
}

fn ix_ins_request_withdraw(
    ins_prog: Address, pool: Address, receipt: Address, owner: Address, mkt: Address, shares: u64,
) -> Instruction {
    let mut data = vec![4u8];
    data.extend_from_slice(&shares.to_le_bytes());
    Instruction {
        program_id: ins_prog,
        accounts: vec![
            AccountMeta::new_readonly(pool, false),
            AccountMeta::new(receipt, false),
            AccountMeta::new_readonly(owner, true),
            AccountMeta::new_readonly(mkt, false),
        ],
        data,
    }
}

fn ix_ins_withdraw(
    ins_prog: Address, pool: Address, receipt: Address, owner: Address,
    dex: Address, mkt: Address, dest_tok: Address, mint: Address, vault_pda: Address,
    perc_prog: Address, burn_shares: u64,
) -> Instruction {
    let mut data = vec![2u8];
    data.extend_from_slice(&burn_shares.to_le_bytes());
    Instruction {
        program_id: ins_prog,
        accounts: vec![
            AccountMeta::new(pool, false),
            AccountMeta::new(receipt, false),
            AccountMeta::new_readonly(owner, true),
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new(dest_tok, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            AccountMeta::new_readonly(perc_prog, false),
        ],
        data,
    }
}

fn main() {
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let core_path = std::env::args().nth(1).unwrap_or_else(|| root.join("build/percolator.so").to_string_lossy().into_owned());
    let ins_path = std::env::args().nth(2).unwrap_or_else(|| root.join("build/insurance_module.so").to_string_lossy().into_owned());

    let core_elf = std::fs::read(&core_path).expect("read percolator.so");
    let ins_elf = std::fs::read(&ins_path).expect("read insurance_module.so");
    let core_sha = format!("{:x}", Sha256::digest(&core_elf));
    let ins_sha = format!("{:x}", Sha256::digest(&ins_elf));
    println!("percolator.so       : {} B, sha256={}", core_elf.len(), core_sha);
    println!("insurance_module.so : {} B, sha256={}", ins_elf.len(), ins_sha);

    let mut svm = mainnet_svm();
    let perc_prog = Keypair::new().pubkey();
    let ins_prog = Keypair::new().pubkey();
    svm.add_program(perc_prog, &core_elf).expect("load core");
    svm.add_program(ins_prog, &ins_elf).expect("load ins");
    set_slot(&mut svm, 100);

    let payer = Keypair::new();
    let admin = Keypair::new();
    let oracle = Keypair::new();
    let alice = Keypair::new();
    let long_tr = Keypair::new();
    let short_tr = Keypair::new();
    let depositor = Keypair::new();
    for kp in [&payer, &admin, &oracle, &alice, &long_tr, &short_tr, &depositor] {
        svm.airdrop(&kp.pubkey(), 10_000_000_000).unwrap();
    }

    // High-supply quote mint (total supply = u64::MAX).
    let mint = create_mint(&mut svm, 6, u64::MAX);
    let dex = create_prog_acc(&mut svm, &perc_prog, DEX_SIZE);
    let (vault_pda, vault_bump) =
        Address::find_program_address(&[b"dvlt", dex.as_ref()], &perc_prog);
    send_ok(&mut svm, ix_init_dex(perc_prog, dex, admin.pubkey(), mint, vault_pda, vault_bump), &payer, &[&payer, &admin]);

    // Create market M with maxFrontBps = 10_000 and insuranceAuth = delayed-exit InsurancePool (delay = 10 slots).
    let mkt = create_prog_acc(&mut svm, &perc_prog, MKT_SIZE);
    let cooldown: u64 = 0;
    // DELAY=0 runs the immediate-exit variant (legacy 4-seed pool address).
    let delay: u64 = std::env::var("DELAY").ok().and_then(|v| v.parse().ok()).unwrap_or(10);
    let (pool, pool_bump) = if delay > 0 {
        Address::find_program_address(
            &[b"ins_pool", mkt.as_ref(), &cooldown.to_le_bytes(), &delay.to_le_bytes()],
            &ins_prog,
        )
    } else {
        Address::find_program_address(&[b"ins_pool", mkt.as_ref(), &cooldown.to_le_bytes()], &ins_prog)
    };
    send_ok(
        &mut svm,
        ix_create_market(perc_prog, dex, mkt, mint, oracle.pubkey(), admin.pubkey(), 100 * POS_SCALE, 10_000, pool),
        &payer,
        &[&payer, &admin],
    );
    send_ok(
        &mut svm,
        ix_ins_init_pool(ins_prog, pool, payer.pubkey(), mkt, dex, mint, perc_prog, pool_bump, cooldown, delay),
        &payer,
        &[&payer],
    );

    // Alice (honest LP) deposits 500_000_000 into the delayed-exit insurance pool.
    let alice_tok = create_tok_acc(&mut svm, &mint, &alice.pubkey(), 1_000_000_000);
    let alice_rec = create_prog_acc_kp(&mut svm, &ins_prog, INS_REC_SIZE);
    send_ok(
        &mut svm,
        ix_ins_deposit(
            ins_prog, pool, alice_rec.pubkey(), true, alice.pubkey(),
            dex, mkt, alice_tok, mint, vault_pda, perc_prog, 500_000_000,
        ),
        &payer,
        &[&payer, &alice, &alice_rec],
    );
    let alice_shares = read_u64(&svm, &alice_rec.pubkey(), INS_REC_SHARES);
    println!("Alice deposited 500_000_000 -> shares = {}", alice_shares);
    assert_eq!(alice_shares, 499_999_000);

    // Two traders open 2_000_000 contracts (= 200M notional at price 100) with 50M collateral each.
    let long_pfl = create_prog_acc(&mut svm, &perc_prog, PFL_SIZE);
    let short_pfl = create_prog_acc(&mut svm, &perc_prog, PFL_SIZE);
    send_ok(&mut svm, ix_init_portfolio(perc_prog, dex, long_pfl, long_tr.pubkey()), &payer, &[&payer, &long_tr]);
    send_ok(&mut svm, ix_init_portfolio(perc_prog, dex, short_pfl, short_tr.pubkey()), &payer, &[&payer, &short_tr]);
    let long_tok = create_tok_acc(&mut svm, &mint, &long_tr.pubkey(), 50_000_000);
    let short_tok = create_tok_acc(&mut svm, &mint, &short_tr.pubkey(), 50_000_000);
    send_ok(&mut svm, ix_deposit_collateral(perc_prog, dex, long_pfl, long_tr.pubkey(), long_tok, mint, vault_pda, 50_000_000), &payer, &[&payer, &long_tr]);
    send_ok(&mut svm, ix_deposit_collateral(perc_prog, dex, short_pfl, short_tr.pubkey(), short_tok, mint, vault_pda, 50_000_000), &payer, &[&payer, &short_tr]);

    // Trade mode 0: long_tr buys 2_000_000 (= 2.0 * POS_SCALE) from short_tr at mark 100.
    send_ok(
        &mut svm,
        ix_trade(perc_prog, dex, mkt, long_pfl, long_tr.pubkey(), short_pfl, short_tr.pubkey(), 0, 2 * POS_SCALE),
        &payer,
        &[&payer, &long_tr, &short_tr],
    );

    // Oracle moves +1% per 2-slot step from 100 -> 158 (within max_move_bps = 100):
    // long (2 * POS_SCALE) gains +116_000_000 while short hasn't settled -> Core fronts 116_000_000!
    let mut cur_slot = 100u64;
    let mut price = 100 * POS_SCALE;
    while price < 158 * POS_SCALE {
        cur_slot += 2;
        set_slot(&mut svm, cur_slot);
        let step = (price / 100).max(1);
        price = (price + step).min(158 * POS_SCALE);
        send_ok(&mut svm, ix_update_oracle(perc_prog, mkt, oracle.pubkey(), price), &payer, &[&payer, &oracle]);
    }
    send_ok(&mut svm, ix_refresh_leg(perc_prog, dex, mkt, long_pfl), &payer, &[&payer]);
    let fronted_now = read_u64(&svm, &mkt, MKT_INS_FRONTED);
    let ins_now = read_u64(&svm, &mkt, MKT_INSURANCE);
    println!("After winner RefreshLeg: mkt.insurance={}, mkt.insFronted={}", ins_now, fronted_now);
    assert_eq!(fronted_now, 116_000_000);

    // Winner withdraws 130_000_000 free capital (50M initial + 116M fronted - ~32M IM = ~134M free).
    send_ok(
        &mut svm,
        ix_withdraw_collateral(perc_prog, dex, long_pfl, long_tr.pubkey(), long_tok, mint, vault_pda, mkt, 130_000_000),
        &payer,
        &[&payer, &long_tr],
    );

    let vault_bal = read_u64(&svm, &dex, DEX_VAULT_BALANCE);
    let cap_tot = read_u64(&svm, &dex, DEX_TOTAL_CAPITAL);
    let ins_cur = read_u64(&svm, &mkt, MKT_INSURANCE);
    let fronted_cur = read_u64(&svm, &mkt, MKT_INS_FRONTED);
    println!(
        "Before Core Op 8 top-up: vaultBalance={}, totalCapital={}, mkt.insurance={}, mkt.insFronted={}",
        vault_bal, cap_tot, ins_cur, fronted_cur
    );
    assert!(fronted_cur > cap_tot, "need insFronted ({fronted_cur}) > totalCapital ({cap_tot})");

    // Permissionless Core Op 8 DepositInsurance brings vaultBalance to u64::MAX - 1_000_000.
    let deposit_amt = u64::MAX - vault_bal - 1_000_000;
    let dep_tok = create_tok_acc(&mut svm, &mint, &depositor.pubkey(), deposit_amt);
    send_ok(
        &mut svm,
        ix_deposit_insurance(perc_prog, dex, mkt, depositor.pubkey(), dep_tok, mint, vault_pda, deposit_amt),
        &payer,
        &[&payer, &depositor],
    );

    let final_vault = read_u64(&svm, &dex, DEX_VAULT_BALANCE);
    let final_cap = read_u64(&svm, &dex, DEX_TOTAL_CAPITAL);
    let final_ins = read_u64(&svm, &mkt, MKT_INSURANCE);
    let final_res = read_u64(&svm, &dex, DEX_TOTAL_RESIDUAL);
    let final_rew = read_u64(&svm, &dex, DEX_TOTAL_REWARDS);
    let final_buf = read_u64(&svm, &dex, DEX_TOTAL_BUFFER);
    let final_fronted = read_u64(&svm, &mkt, MKT_INS_FRONTED);
    let nav_u128 = final_ins as u128 + final_fronted as u128;
    println!("After permissionless Core Op 8 DepositInsurance:");
    println!("  Dex.vaultBalance = {} (<= u64::MAX)", final_vault);
    println!("  5-bucket sum     = {} (exact match)", final_cap + final_ins + final_res + final_rew + final_buf);
    println!("  mkt.insurance    = {}", final_ins);
    println!("  mkt.insFronted   = {}", final_fronted);
    println!("  ins + insFronted = {} (exceeds u64::MAX = {} by {})", nav_u128, u64::MAX, nav_u128 - u64::MAX as u128);
    assert_eq!(final_vault, final_cap + final_ins + final_res + final_rew + final_buf);
    assert!(nav_u128 > u64::MAX as u128);

    if delay > 0 {
    // 1. Alice tries to queue her delayed withdrawal via InsuranceModule Op 4 RequestWithdraw -> FAILS!
    let req_err = send_err(
        &mut svm,
        ix_ins_request_withdraw(ins_prog, pool, alice_rec.pubkey(), alice.pubkey(), mkt, alice_shares),
        &payer,
        &[&payer, &alice],
    );
    println!("Alice Op 4 RequestWithdraw FAILED: {}", req_err);
    assert!(req_err.contains("ArithmeticOverflow"), "expected ArithmeticOverflow, got {req_err}");

    // 2. Alice tries direct Op 2 Withdraw without a queued request -> FAILS with Custom(511) (withdrawNotRequested)!
    let wd_err = send_err(
        &mut svm,
        ix_ins_withdraw(
            ins_prog, pool, alice_rec.pubkey(), alice.pubkey(),
            dex, mkt, alice_tok, mint, vault_pda, perc_prog, alice_shares,
        ),
        &payer,
        &[&payer, &alice],
    );
    println!("Alice Op 2 Withdraw FAILED: {}", wd_err);
    assert!(wd_err.contains("Custom(511)"), "expected Custom(511) withdrawNotRequested, got {wd_err}");
    } else {
    // 3. New LP trying Op 1 Deposit via InsuranceModule also FAILS with ArithmeticOverflow!
    let dep_err = send_err(
        &mut svm,
        ix_ins_deposit(
            ins_prog, pool, alice_rec.pubkey(), false, alice.pubkey(),
            dex, mkt, alice_tok, mint, vault_pda, perc_prog, 10_000,
        ),
        &payer,
        &[&payer, &alice],
    );
    println!("Alice Op 1 Deposit FAILED: {}", dep_err);
    assert!(dep_err.contains("ArithmeticOverflow"), "expected ArithmeticOverflow, got {dep_err}");

    // delay = 0: Op 2 Withdraw is cash-only (`mkt.insurance`) and never adds insFronted -> must still succeed.
    send_ok(
        &mut svm,
        ix_ins_withdraw(
            ins_prog, pool, alice_rec.pubkey(), alice.pubkey(),
            dex, mkt, alice_tok, mint, vault_pda, perc_prog, alice_shares / 2,
        ),
        &payer,
        &[&payer, &alice],
    );
    println!("delay=0: Alice Op 2 Withdraw of half her shares SUCCEEDED (not affected)");
    }

    if delay > 0 {
    // 3. New LP trying Op 1 Deposit via InsuranceModule also FAILS with ArithmeticOverflow!
    let dep_err = send_err(
        &mut svm,
        ix_ins_deposit(
            ins_prog, pool, alice_rec.pubkey(), false, alice.pubkey(),
            dex, mkt, alice_tok, mint, vault_pda, perc_prog, 10_000,
        ),
        &payer,
        &[&payer, &alice],
    );
    println!("Alice Op 1 Deposit FAILED: {}", dep_err);
    assert!(dep_err.contains("ArithmeticOverflow"), "expected ArithmeticOverflow, got {dep_err}");

    }
    // 4. Contrast: Core's own realizeWinnerPnl (#56 #15 saturated add) STILL SUCCEEDS in this exact state!
    cur_slot += 2;
    set_slot(&mut svm, cur_slot);
    send_ok(&mut svm, ix_update_oracle(perc_prog, mkt, oracle.pubkey(), 159 * POS_SCALE), &payer, &[&payer, &oracle]);
    send_ok(&mut svm, ix_refresh_leg(perc_prog, dex, mkt, long_pfl), &payer, &[&payer]);
    println!(
        "Core RefreshLeg (realizeWinnerPnl with #56 #15 saturation) SUCCEEDED! mkt.insFronted = {}",
        read_u64(&svm, &mkt, MKT_INS_FRONTED)
    );
    println!("\nALL ASSERTIONS PASSED: Finding 1 reproduced end-to-end on live 258-feature mainnet LiteSVM!");
    let _ = (ins_now, fronted_now, read_u64(&svm, &mkt, MKT_REALIZED_POOL), read_u64(&svm, &mkt, MKT_MARK_PRICE), read_u64(&svm, &mkt, MKT_LAST_ORACLE_SLOT), DEX_TOTAL_INSURANCE);
}
