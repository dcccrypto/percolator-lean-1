// WithdrawExcessLamports through a call, on a token account whose CPI Guard is on. guard SCRIPT.so A.so B.so
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::{address, Address};
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
const T22: Address = address!("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
fn main() {
    let a: Vec<String> = std::env::args().collect(); let rd = |i: usize| std::fs::read(&a[i]).unwrap(); let app = Address::new_from_array([0xA1; 32]);
    for f in [2, 3] { for guard in [0u8, 1] { for call in [false, true] {
        let mut s = LiteSVM::new(); s.add_program(app, &rd(1)).unwrap(); s.add_program(T22, &rd(f)).unwrap();
        let owner = Keypair::new_from_array([7; 32]); s.airdrop(&owner.pubkey(), 1_000_000_000).unwrap();
        let (src, dst, mint) = (Address::new_from_array([1; 32]), Address::new_from_array([2; 32]), Address::new_from_array([3; 32]));
        let mut d = vec![0u8; 165]; d[..32].copy_from_slice(mint.as_ref()); d[32..64].copy_from_slice(owner.pubkey().as_ref()); d[108] = 1; d.push(2); d.extend([11, 0, 1, 0, guard]);
        let r = s.minimum_balance_for_rent_exemption(d.len()); s.set_account(src, Account { lamports: r + 5_000_000_000, data: d, owner: T22, executable: false, rent_epoch: u64::MAX }).unwrap();
        let sys = Address::default(); let m = |k, sg, w| AccountMeta { pubkey: k, is_signer: sg, is_writable: w };
        let ix = if call { // script word: op 14 (call), flag 1 = last account is the program, pass accounts 0..3, one word of data
            let w: u64 = 14 | 1 << 8 | 0xff << 16 | 1 << 32; let mut data = w.to_le_bytes().to_vec(); data.extend(38u64.to_le_bytes());
            Instruction { program_id: app, accounts: vec![m(src, false, true), m(dst, false, true), m(owner.pubkey(), true, false), m(sys, false, false), m(app, false, false), m(T22, false, false)], data }
        } else { Instruction { program_id: T22, accounts: vec![m(src, false, true), m(dst, false, true), m(owner.pubkey(), true, false)], data: vec![38] } };
        let tx = Transaction::new(&[&owner], Message::new(&[ix], Some(&owner.pubkey())), s.latest_blockhash()); let o = s.send_transaction(tx);
        println!("{} guard {} {}: {} | destination has {}", if f == 2 { "a" } else { "b" }, guard, if call { "through a call" } else { "direct" }, match &o { Ok(m) => format!("ok {} units", m.compute_units_consumed), Err(e) => format!("{:?}", e.err) }, s.get_balance(&dst).unwrap_or(0));
        if let Err(e) = &o { println!("    {:?}", e.meta.logs.iter().rev().take(3).collect::<Vec<_>>()); }
    } } }
}
