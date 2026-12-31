//! What Solana (LiteSVM) does with the cases of `Examples/CallsVerifyModel.lean`.
use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_rent::Rent,
    solana_signer::Signer,
    solana_transaction::Transaction,
    std::{path::PathBuf, process::Command},
};

const TOKEN: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const INCINERATOR: Address = Address::from_str_const("1nc1nerator11111111111111111111111111111111");
const CLOCK: Address = Address::from_str_const("SysvarC1ock11111111111111111111111111111111");
const PROG: Address = Address::new_from_array([9; 32]);
const NOOP: Address = Address::new_from_array([8; 32]);

fn build(module: &str, entry: &str) -> Vec<u8> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = std::env::temp_dir().join(format!("calls_verify_{}_{entry}.so", std::process::id()));
    let status = Command::new(root.join(".lake/build/bin/lean-svm"))
        .args(["build", module, &format!("{module}.{entry}"), "-o"])
        .arg(&out)
        .arg("--certify")
        .env("LEAN_PATH", root.join(".lake/build/lib/lean"))
        .current_dir(&root)
        .status()
        .expect("invoke lean-svm");
    assert!(status.success(), "{entry} must pass --certify");
    println!("CERTIFY {module}.{entry}: ACCEPTED");
    let elf = std::fs::read(&out).unwrap();
    let _ = std::fs::remove_file(out);
    elf
}

fn new_svm() -> (LiteSVM, Keypair) {
    let mut svm = LiteSVM::new();
    let mut rent = Rent::default();
    rent.lamports_per_byte = 2575;
    #[allow(deprecated)]
    let threshold = &mut rent.exemption_threshold;
    *threshold = 1.0f64.to_le_bytes();
    svm.set_sysvar(&rent);
    if let Ok(path) = std::env::var("TOKEN_SO") {
        svm.add_program(TOKEN, &std::fs::read(path).unwrap()).unwrap();
    }
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    (svm, payer)
}

fn put(svm: &mut LiteSVM, key: Address, owner: Address, lamports: u64, data: Vec<u8>) {
    svm.set_account(key, Account { lamports, data, owner, executable: false, rent_epoch: u64::MAX }).unwrap();
}

/// Returns whether the transaction succeeded.
fn send(svm: &mut LiteSVM, payer: &Keypair, extra: &[&Keypair], name: &str, ix: Instruction) -> bool {
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let mut signers: Vec<&Keypair> = vec![payer];
    signers.extend_from_slice(extra);
    let tx = Transaction::new(&signers, msg, svm.latest_blockhash());
    match svm.send_transaction(tx) {
        Ok(_) => {
            println!("CHAIN {name}: OK");
            true
        }
        Err(e) => {
            println!("CHAIN {name}: ERR({:?}) last log: {:?}", e.err, e.meta.logs.last());
            false
        }
    }
}

fn mint(auth: &Address, supply: u64) -> Vec<u8> {
    let mut d = vec![0u8; 82];
    d[0..4].copy_from_slice(&1u32.to_le_bytes());
    d[4..36].copy_from_slice(auth.as_ref());
    d[36..44].copy_from_slice(&supply.to_le_bytes());
    d[44] = 6;
    d[45] = 1;
    d
}

fn token(mint: &Address, owner: &Address, amount: u64, state: u8, native: Option<u64>, tail: u8) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    d[0..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = state;
    if let Some(reserve) = native {
        d[109..113].copy_from_slice(&1u32.to_le_bytes());
        d[113..121].copy_from_slice(&reserve.to_le_bytes());
    }
    d[164] = tail;
    d
}

fn key(n: u8) -> Address {
    Address::new_from_array([n; 32])
}

/// `relay`: accounts `[token, a, b, c]`, `c` signs.
fn relay_case(
    elf: &[u8],
    name: &str,
    a: (Address, Address, u64, Vec<u8>),
    b: (Address, Address, u64, Vec<u8>),
    c: &Keypair,
    writable: (bool, bool),
    n: u8,
    metas: [u8; 9],
    call: Vec<u8>,
) -> bool {
    let (mut svm, payer) = new_svm();
    svm.add_program(PROG, elf).unwrap();
    for x in [&a, &b] {
        put(&mut svm, x.0, x.1, x.2, x.3.clone());
    }
    let mk = |k: Address, w: bool| if w { AccountMeta::new(k, false) } else { AccountMeta::new_readonly(k, false) };
    let mut data = vec![n];
    data.extend_from_slice(&metas);
    data.extend_from_slice(&call);
    let ix = Instruction {
        program_id: PROG,
        accounts: vec![
            AccountMeta::new_readonly(TOKEN, false),
            mk(a.0, writable.0),
            mk(b.0, writable.1),
            AccountMeta::new_readonly(c.pubkey(), true),
        ],
        data,
    };
    send(&mut svm, &payer, &[c], name, ix)
}

#[test]
fn token_calls() {
    let elf = build("Examples.CallsVerify", "relay");
    let c = Keypair::new();
    let (m, src, dst, sink) = (key(4), key(1), key(2), key(6));
    let tok = |amount| token(&m, &c.pubkey(), amount, 1, None, 0);
    let a = (src, TOKEN, 1_000_000_000, tok(500));
    let b = (dst, TOKEN, 1_000_000_000, tok(0));
    let amt = |x: u64| [vec![3u8], x.to_le_bytes().to_vec()].concat();
    relay_case(&elf, "self_transfer_readonly", a.clone(), b.clone(), &c, (true, true), 3, [0, 0, 0, 0, 0, 0, 2, 0, 1], amt(100));
    relay_case(&elf, "self_transfer_writable_control", a.clone(), b.clone(), &c, (true, true), 3, [0, 1, 0, 0, 1, 0, 2, 0, 1], amt(100));
    relay_case(&elf, "zero_transfer_readonly", a.clone(), b.clone(), &c, (true, true), 3, [0, 0, 0, 1, 0, 0, 2, 0, 1], amt(0));
    let mt = (m, TOKEN, 1_000_000_000, mint(&c.pubkey(), 1000));
    relay_case(&elf, "set_authority_trailing_byte", mt.clone(), b.clone(), &c, (true, true), 2, [0, 1, 0, 2, 0, 1, 0, 0, 0], vec![6, 0, 0, 255]);
    relay_case(&elf, "set_authority_exact_control", mt.clone(), b.clone(), &c, (true, true), 2, [0, 1, 0, 2, 0, 1, 0, 0, 0], vec![6, 0, 0]);
    let native: Address = Address::from_str_const("So11111111111111111111111111111111111111112");
    let wsol = |state| (src, TOKEN, 754_475 + 500, token(&native, &c.pubkey(), 500, state, Some(754_475), 0));
    let s = (sink, Address::new_from_array([0; 32]), 10_000_000, vec![]);
    let unwrap = [vec![45u8, 1], 100u64.to_le_bytes().to_vec()].concat();
    for (state, name) in [(3, "unwrap_state3"), (1, "unwrap_state1_control")] {
        relay_case(&elf, name, wsol(state), s.clone(), &c, (true, true), 3, [0, 1, 0, 1, 1, 0, 2, 0, 1], unwrap.clone());
    }
    let zero = Address::new_from_array([0; 32]);
    let init3 = [vec![18u8], c.pubkey().to_bytes().to_vec()].concat();
    for (tail, name) in [(7, "init_account3_dirty_tail"), (0, "init_account3_zero_control")] {
        let fresh = (src, TOKEN, 1_000_000_000, token(&zero, &zero, 0, 0, None, tail));
        relay_case(&elf, name, fresh, mt.clone(), &c, (true, false), 2, [0, 1, 0, 1, 0, 0, 0, 0, 0], init3.clone());
    }
}

/// `Examples.BurnTally`, unchanged: accounts `[tally, source, mint, owner, token]`.
#[test]
fn burn_tally() {
    let elf = build("Examples.BurnTally", "entry");
    let (tally, source, m) = (key(21), key(22), key(23));
    let mallory = Keypair::new();
    let alice = key(24);
    let system = Address::new_from_array([0; 32]);
    for (name, owner) in [
        ("burn_incinerator_owned_by_stranger", INCINERATOR),
        ("burn_system_owned_by_stranger", system),
        ("burn_alices_tokens_control", alice),
        ("burn_own_tokens_control", mallory.pubkey()),
    ] {
        let (mut svm, payer) = new_svm();
        svm.add_program(PROG, &elf).unwrap();
        let mut record = vec![0u8; 48];
        record[0..4].copy_from_slice(b"TALY");
        record[16..48].copy_from_slice(m.as_ref());
        put(&mut svm, tally, PROG, 10_000_000, record);
        put(&mut svm, source, TOKEN, 1_000_000_000, token(&m, &owner, 1000, 1, None, 0));
        put(&mut svm, m, TOKEN, 1_000_000_000, mint(&alice, 1000));
        let ix = Instruction {
            program_id: PROG,
            accounts: vec![
                AccountMeta::new(tally, false),
                AccountMeta::new(source, false),
                AccountMeta::new(m, false),
                AccountMeta::new_readonly(mallory.pubkey(), true),
                AccountMeta::new_readonly(TOKEN, false),
            ],
            data: [vec![1u8], 100u64.to_le_bytes().to_vec()].concat(),
        };
        send(&mut svm, &payer, &[&mallory], name, ix);
        let left = u64::from_le_bytes(svm.get_account(&source).unwrap().data[64..72].try_into().unwrap());
        let counted = u64::from_le_bytes(svm.get_account(&tally).unwrap().data[8..16].try_into().unwrap());
        println!("CHAIN {name}: source balance {left}, tally.burned {counted}");
    }
}

#[test]
fn called_program_cases() {
    let relay = build("Examples.CallsVerify", "relay");
    let ro_restore = build("Examples.CallsVerify", "roRestore");
    let probe = build("Examples.CallsVerify", "infoProbe");
    let in_data = build("Examples.CallsVerify", "infoInData");
    let on_stack = build("Examples.CallsVerify", "infoOnStack");
    let noop = build("Examples.CallsVerify", "noop");

    for (name, target) in [("forward_writable_clock", CLOCK), ("forward_writable_plain_control", key(7))] {
        let (mut svm, payer) = new_svm();
        svm.add_program(PROG, &relay).unwrap();
        svm.add_program(NOOP, &noop).unwrap();
        if target != CLOCK {
            put(&mut svm, target, Address::new_from_array([0; 32]), 1_000_000, vec![]);
        }
        put(&mut svm, key(2), TOKEN, 1_000_000_000, vec![0; 8]);
        let signer = Keypair::new();
        let mut data = vec![1u8, 0, 1, 0, 0, 0, 0, 0, 0, 0];
        data.push(0);
        let ix = Instruction {
            program_id: PROG,
            accounts: vec![
                AccountMeta::new_readonly(NOOP, false),
                AccountMeta::new(target, false),
                AccountMeta::new(key(2), false),
                AccountMeta::new_readonly(signer.pubkey(), true),
            ],
            data,
        };
        send(&mut svm, &payer, &[&signer], name, ix);
    }

    for (name, byte) in [("readonly_write_restore", 1u8), ("readonly_no_write_control", 0)] {
        let (mut svm, payer) = new_svm();
        svm.add_program(PROG, &ro_restore).unwrap();
        svm.add_program(NOOP, &noop).unwrap();
        put(&mut svm, key(7), Address::new_from_array([0; 32]), 1_000_000, vec![0]);
        let ix = Instruction {
            program_id: PROG,
            accounts: vec![AccountMeta::new_readonly(NOOP, false), AccountMeta::new_readonly(key(7), false)],
            data: vec![byte],
        };
        send(&mut svm, &payer, &[], name, ix);
    }

    // `x` is a second program (`EXE`) or an ordinary account
    const EXE: Address = Address::new_from_array([10; 32]);
    for (name, x, mode) in [
        ("exec_info_true_len_control", EXE, 0u8),
        ("exec_info_oversized_len", EXE, 1),
        ("plain_info_oversized_len_control", key(7), 1),
        ("info_on_stack_control", key(7), 0),
        ("info_in_account_data", key(7), 2),
    ] {
        let (mut svm, payer) = new_svm();
        let elf = if mode == 2 { &in_data } else if name == "info_on_stack_control" { &on_stack } else { &probe };
        svm.add_program(PROG, elf).unwrap();
        svm.add_program(NOOP, &noop).unwrap();
        if x == EXE {
            svm.add_program(EXE, &noop).unwrap();
        } else {
            put(&mut svm, x, Address::new_from_array([0; 32]), 1_000_000, vec![]);
        }
        put(&mut svm, key(11), PROG, 10_000_000, vec![0; 64]);
        let ix = Instruction {
            program_id: PROG,
            accounts: vec![
                AccountMeta::new_readonly(NOOP, false),
                AccountMeta::new_readonly(x, false),
                AccountMeta::new(key(11), false),
            ],
            data: vec![mode],
        };
        send(&mut svm, &payer, &[], name, ix);
    }
}
