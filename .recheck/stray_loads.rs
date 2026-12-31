// The programs of `Examples.StrayLoads` on LiteSVM: a load with an unchecked index that lands in the stack.
// `Examples/StrayLoads.lean` states in `#guard`s what the model does with the same transactions.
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

const PROGRAM: Address = Address::new_from_array([9; 32]);
const KEY: Address = Address::new_from_array([1; 32]);
/// The first account's data.
const DATA: u64 = 0x4_0000_0000 + 96;
/// The last word of the stack.
const LAST_WORD: u64 = 0x2_0003_fff8;

/// Compiled with `build --certify`.
fn compile(entry: &str) -> Vec<u8> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = std::env::temp_dir().join(format!("stray_{}_{entry}.so", std::process::id()));
    let status = Command::new(root.join(".lake/build/bin/lean-svm"))
        .args(["build", "Examples.StrayLoads", &format!("Examples.StrayLoads.{entry}"), "--certify", "-o"])
        .arg(&out)
        .env("LEAN_PATH", root.join(".lake/build/lib/lean"))
        .current_dir(&root)
        .status()
        .expect("invoke compiler");
    assert!(status.success(), "{entry} must certify");
    let elf = std::fs::read(&out).unwrap();
    let _ = std::fs::remove_file(out);
    elf
}

struct Vm {
    svm: LiteSVM,
    payer: Keypair,
}

impl Vm {
    fn new(elf: &[u8]) -> Vm {
        let (mut svm, payer) = (LiteSVM::new(), Keypair::new());
        svm.airdrop(&payer.pubkey(), 1_000_000_000_000).unwrap();
        svm.add_program(PROGRAM, elf).unwrap();
        Vm { svm, payer }
    }

    /// Runs the program with one account and the index of `address`. Gives the return data and the account's data.
    fn run(&mut self, data: &[u8], address: u64) -> Result<(Vec<u8>, Vec<u8>), TransactionError> {
        let account = Account {
            lamports: 1_000_000_000,
            data: data.to_vec(),
            owner: PROGRAM,
            executable: false,
            rent_epoch: u64::MAX,
        };
        self.svm.set_account(KEY, account).unwrap();
        self.svm.expire_blockhash();
        let ix = Instruction {
            program_id: PROGRAM,
            data: address.wrapping_sub(DATA).to_le_bytes().to_vec(),
            accounts: vec![AccountMeta::new(KEY, false)],
        };
        let message = Message::new(&[ix], Some(&self.payer.pubkey()));
        let tx = Transaction::new(&[&self.payer], message, self.svm.latest_blockhash());
        let meta = self.svm.send_transaction(tx).map_err(|e| e.err)?;
        Ok((meta.return_data.data, self.svm.get_account(&KEY).unwrap().data))
    }
}

fn custom(code: u32) -> TransactionError {
    TransactionError::InstructionError(0, InstructionError::Custom(code))
}

/// No flag is set. The model refuses with 7.
#[test]
fn a_gate_stays_shut() {
    let mut vm = Vm::new(&compile("gate"));
    let mut one = [0; 16];
    one[0] = 1;
    assert!(vm.run(&one, DATA).is_ok());
    assert_eq!(vm.run(&[0; 16], DATA).unwrap_err(), custom(7));
    assert_eq!(vm.run(&[0; 16], LAST_WORD).map(|_| ()), Err(custom(7)));
}

/// Control: with the check the two agree.
#[test]
fn a_checked_gate_stays_shut() {
    let mut vm = Vm::new(&compile("gateChecked"));
    assert_eq!(vm.run(&[0; 16], LAST_WORD).map(|_| ()), Err(custom(8)));
}

/// Control: the address check refuses too (`Err.invalidAccountData`).
#[test]
fn a_gate_with_an_address_check_stays_shut() {
    let mut vm = Vm::new(&compile("gateInput"));
    let mut one = [0; 16];
    one[0] = 1;
    assert!(vm.run(&one, DATA).is_ok());
    assert!(vm.run(&[0; 16], LAST_WORD).is_err());
}

/// The model returns 0.
#[test]
fn a_syscall_reads_the_last_word() {
    let mut vm = Vm::new(&compile("wordAt"));
    let (mut word, _) = vm.run(&[0; 16], LAST_WORD).unwrap();
    word.resize(8, 0); // the runtime cuts trailing zeros
    assert_eq!(u64::from_le_bytes(word.try_into().unwrap()), 0);
}

/// The model reads 0 in every word of the first frame.
#[test]
fn the_first_frame_reads_as_zero() {
    let mut vm = Vm::new(&compile("tenWords"));
    let mut data = [0u8; 96];
    for k in 0..80 {
        data[k] = k as u8 + 1;
    }
    let mut differ = vec![];
    for k in 0..512 {
        let (_, after) = vm.run(&data, 0x2_0000_0000 + 8 * k).unwrap();
        let word = u64::from_le_bytes(after[80..88].try_into().unwrap());
        if word != 0 {
            differ.push(format!("{:#x}: {word:#018x}", 0x2_0000_0000 + 8 * k));
        }
    }
    assert!(differ.is_empty(), "{} words are not 0: {differ:#?}", differ.len());
}
