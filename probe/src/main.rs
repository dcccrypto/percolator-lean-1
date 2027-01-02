// The same instruction through two builds of a program.
use litesvm::LiteSVM;
use solana_address::{address, Address};
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
const MEMO: Address = address!("MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr");
fn run(other: Option<&[u8]>, data: &[u8], signer_meta: Option<bool>) -> String {
    let mut svm = LiteSVM::new();
    if let Some(b) = other { svm.add_program_with_loader(MEMO, b, solana_sdk_ids::bpf_loader::id()).unwrap(); }
    let p = Keypair::new_from_array([7; 32]);
    svm.airdrop(&p.pubkey(), 1_000_000_000).unwrap();
    let metas = match signer_meta { None => vec![], Some(true) => vec![AccountMeta::new_readonly(p.pubkey(), true)], Some(false) => vec![AccountMeta::new_readonly(Address::new_from_array([3; 32]), false)] };
    let ix = Instruction { program_id: MEMO, accounts: metas, data: data.to_vec() };
    let tx = Transaction::new(&[&p], Message::new(&[ix], Some(&p.pubkey())), svm.latest_blockhash());
    match svm.send_transaction(tx) {
        Ok(m) => format!("ok   {:>6} CU {:?}", m.compute_units_consumed, m.logs),
        Err(e) => format!("FAIL {:>6} CU {:?} {:?}", e.meta.compute_units_consumed, e.err, e.meta.logs),
    }
}
fn main() {
    let dir = std::env::args().nth(1).unwrap();
    let m = std::fs::read(format!("{dir}/memo.so")).unwrap();
    for (n, d, s) in [("empty", &b""[..], None), ("invoice-1234", b"invoice-1234", None), ("with signer", b"invoice-1234", Some(true)),
        ("account not signing", b"invoice-1234", Some(false)), ("not utf-8", &[0xff, 0xfe, 1, 2], None), ("500 bytes", &[b'a'; 500], None)] {
        println!("{n}\n  a {}\n  b {}", run(None, d, s), run(Some(&m), d, s));
    }
}
