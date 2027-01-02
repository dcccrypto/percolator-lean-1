use lean_svm_jit::{JitMode, LiteSVM as Jit};
use litesvm::LiteSVM as Ref;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{Message, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
const PROGRAM: &[u8] = include_bytes!("p1.so");
macro_rules! run {
    ($svm:expr, $data:expr) => {{
        let mut svm = $svm;
        let (prog, list, payer) = (Address::new_from_array([0xAA; 32]), Address::new_from_array([0xBB; 32]), Keypair::new_from_array([7; 32]));
        svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
        svm.add_program(prog, PROGRAM).expect("load");
        let before: Vec<u8> = (1..=8u64).flat_map(|e| e.to_le_bytes()).collect();
        svm.set_account(list, Account { lamports: 10_000_000, data: before, owner: prog, executable: false, rent_epoch: 0 }).unwrap();
        let metas = vec![
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new(list, false),
            AccountMeta::new_readonly(Address::new_from_array([0; 32]), false),
        ];
        let ix = Instruction { program_id: prog, accounts: metas, data: $data.to_vec() };
        let msg = Message::new_with_blockhash(&[ix], Some(&payer.pubkey()), &svm.latest_blockhash());
        let tx = VersionedTransaction::try_new(VersionedMessage::Legacy(msg), &[&payer]).unwrap();
        let cu = match svm.send_transaction(tx) { Ok(m) => m.compute_units_consumed, Err(e) => panic!("{:?}", e.err) };
        let data = svm.get_account(&list).unwrap().data;
        let list: Vec<u64> = data.chunks(8).map(|e| u64::from_le_bytes(e.try_into().unwrap())).collect();
        (list, cu)
    }};
}

fn same(name: &str, data: [u8; 3]) {
    let mainnet = run!(Ref::new(), data);
    for mode in [JitMode::Eager, JitMode::OnTheFly] {
        let here = run!(Jit::new().with_jit_mode(mode), data);
        println!("{name}, {mode:?}: (list, CU) here {here:?}, litesvm {mainnet:?}");
        assert_eq!(here, mainnet, "{name}, {mode:?}: x");
    }
}

#[test]
fn a() {
    same("1", [8, 1, 9]);
}

#[test]
fn b() {
    same("2", [12, 1, 9]);
}
#[test]
fn c() {
    same("3", [8, 0, 9]);
    same("4", [1, 1, 9]);
}
