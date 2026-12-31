//! A system transfer of 0 from an account that the System program does not own: Solana runs it, the model refuses it
//! (`Examples/SystemTransferZero.lean`).
use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, error::InstructionError, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    solana_transaction_error::TransactionError,
    std::{path::PathBuf, process::Command},
};

const SYSTEM: Address = Address::new_from_array([0; 32]);
const PROGRAM: Address = Address::new_from_array([9; 32]);

/// The certified `.so` of an entry point of the Lean file. With `kernel`, Lean's kernel also checks that these bytes are
/// the certified compilation of the program (`certify --kernel-proof`).
fn compile(entry: &str, kernel: bool) -> Vec<u8> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = std::env::temp_dir().join(format!("system_transfer_zero_{}_{entry}.so", std::process::id()));
    let out = out.to_str().unwrap();
    let decl = format!("Examples.SystemTransferZero.{entry}");
    let lean_svm = |args: &[&str]| {
        let status = Command::new("lake")
            .args(["env", ".lake/build/bin/lean-svm"])
            .args(args)
            .current_dir(&root)
            .status()
            .expect("lake");
        assert!(status.success(), "lean-svm {args:?}");
    };
    lean_svm(&["build", "Examples.SystemTransferZero", &decl, "-o", out, "--certify"]);
    if kernel {
        lean_svm(&["certify", "Examples.SystemTransferZero", &decl, "--so", out, "--kernel-proof", "--jobs", "1"]);
    }
    let elf = std::fs::read(out).unwrap();
    let _ = std::fs::remove_file(out);
    elf
}

/// Runs `elf` with a source of 1 SOL that signs, has `data` bytes and is owned by `owner`.
fn run(elf: &[u8], owner: Address, data: usize, ix_data: Vec<u8>, more: usize) -> Result<(), TransactionError> {
    let mut svm = LiteSVM::new();
    svm.add_program(PROGRAM, elf).unwrap();
    let (payer, from) = (Keypair::new(), Keypair::new());
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let to = Address::new_from_array([2; 32]);
    let account = |owner, lamports, data| Account { lamports, data, owner, executable: false, rent_epoch: u64::MAX };
    svm.set_account(from.pubkey(), account(owner, 1_000_000_000, vec![0; data])).unwrap();
    svm.set_account(to, account(SYSTEM, 500_000_000, vec![])).unwrap();
    let mut accounts = vec![
        AccountMeta::new(from.pubkey(), true),
        AccountMeta::new(to, false),
        AccountMeta::new_readonly(SYSTEM, false),
    ];
    for k in 0..more {
        let extra = Address::new_from_array([7 + k as u8; 32]);
        svm.set_account(extra, account(SYSTEM, 100_000_000, vec![])).unwrap();
        accounts.push(AccountMeta::new_readonly(extra, false));
    }
    let ix = Instruction { program_id: PROGRAM, data: ix_data, accounts };
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer, &from], message, svm.latest_blockhash());
    svm.send_transaction(tx).map(|_| ()).map_err(|e| e.err)
}

#[test]
fn solana_runs_a_transfer_of_zero_from_an_account_of_the_program() {
    let proved = compile("sysTransferZeroSdk", true);
    let by_amount = compile("sysTransferAmt", false);
    let amount = |a: u64, owner, data| run(&by_amount, owner, data, a.to_le_bytes().to_vec(), 0);
    let failed = |e| Err(TransactionError::InstructionError(0, e));

    let got = run(&proved, PROGRAM, 0, vec![], 1);
    println!("proved program, 0, source owned by the program: {got:?}");
    assert_eq!(got, Ok(()));

    let cases = [
        ("0, owned by the program", amount(0, PROGRAM, 0), Ok(())),
        ("1, owned by the program", amount(1, PROGRAM, 0), failed(InstructionError::ExternalAccountLamportSpend)),
        ("0, owned by System", amount(0, SYSTEM, 0), Ok(())),
        ("1, owned by System", amount(1, SYSTEM, 0), Ok(())),
        ("0, owned by the program, 1 byte of data", amount(0, PROGRAM, 1), failed(InstructionError::InvalidArgument)),
    ];
    for (name, got, want) in cases {
        println!("{name}: {got:?}");
        assert_eq!(got, want, "{name}");
    }
}
