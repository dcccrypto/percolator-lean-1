use litesvm::LiteSVM;
use solana_message::{Message, VersionedMessage};
use solana_transaction::versioned::VersionedTransaction;
use solana_account::Account;
use solana_address::{address, Address};
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
include!("../../gen.rs");

// lite seed from to elfdir [story]: one line per transaction; writes the sysvars it uses to sysvars.txt
fn main() {
    let a: Vec<String> = std::env::args().collect(); let (seed, from, to): (u64, u64, u64) = (a[1].parse().unwrap(), a[2].parse().unwrap(), a[3].parse().unwrap()); let w = world(); let tell = a.len() > 5; let payer = k(0xEE);
    let script_elf = std::fs::read(format!("{}/acctscript.so", a[4])).unwrap(); let tok = std::fs::read(format!("{}/tok.so", a[4])).unwrap();
    let d = solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false); let cb = solana_compute_budget::compute_budget::ComputeBudget { compute_unit_limit: 1_400_000, ..d };
    let mut base = LiteSVM::new().with_transaction_history(0).with_sigverify(false).with_blockhash_check(false).with_log_bytes_limit(Some(1_000_000)).with_compute_budget(cb);
    for (id, elf) in [(w.keys[14], &script_elf), (w.keys[15], &script_elf), (TOK, &tok)] { for (i, ac) in program(id, elf) { base.set_account(i, ac).unwrap(); } }
    base.set_account(payer, acc(1_000_000_000_000, vec![], SYS)).unwrap();
    for i in [18usize, 19, 20, 22, 29, 16] { if let Some(x) = base.get_account(&w.keys[i]) { eprintln!("{i} {} {} {} {}", x.lamports, x.owner, x.executable as u8, x.data.iter().map(|b| format!("{b:02x}")).collect::<String>()); } else { eprintln!("{i} none"); } }
    for n in from..to {
        let (st, is) = case(&w, seed, n); if is.is_empty() { continue; } if tell { println!("{n} {}", story(&w, &is)); }
        let mut l = base.clone(); for (id, ac) in st { l.set_account(id, ac.unwrap_or_default()).unwrap(); }
        let mut m = Message::new(&is, Some(&payer)); m.recent_blockhash = l.latest_blockhash(); let ns = m.header.num_required_signatures as usize;
        let tx = VersionedTransaction { signatures: (0..ns).map(|i| { let mut s = [0u8; 64]; s[..8].copy_from_slice(&n.to_le_bytes()); s[9] = i as u8 + 1; s.into() }).collect(), message: VersionedMessage::Legacy(m) };
        let x = l.send_transaction(tx); let (e, m) = match x { Ok(m) => ("ok".to_string(), m), Err(f) => (format!("{:?}", f.err), f.meta) };
        let ac = (0..N).filter(|i| *i != 21).map(|i| one(l.get_account(&w.keys[i]).as_ref())).collect::<Vec<_>>().join(" "); println!("{n}\t{e}\t{}\t{:x}\t{ac}", m.compute_units_consumed, h(&m.return_data.data)); if tell { for g in &m.logs { println!("   {g}"); } }
    }
}
