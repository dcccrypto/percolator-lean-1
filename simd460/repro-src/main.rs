// Repro: InsuranceModule Withdraw / RequestWithdraw on a closed (reaped) market under SIMD-0460 + direct mapping.
// Usage: simd460-repro <insurance_module.so>
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::str::FromStr;

const VASA: &str = "7VgiehxNxu53KdxgLspGQY8myE6f7UokaWa4jsGcaSz"; // virtual_address_space_adjustments (SIMD-0460)
const ADDM: &str = "CR3dVN2Yoo95Y96kLSTaziWDAQT2MNEpiWh5cqVq2pNE"; // account_data_direct_mapping

fn put32(d: &mut [u8], o: usize, v: u32) { d[o..o + 4].copy_from_slice(&v.to_le_bytes()); }
fn put64(d: &mut [u8], o: usize, v: u64) { d[o..o + 8].copy_from_slice(&v.to_le_bytes()); }
fn putk(d: &mut [u8], o: usize, k: &Address) { d[o..o + 32].copy_from_slice(k.as_ref()); }
fn get64(d: &[u8], o: usize) -> u64 { u64::from_le_bytes(d[o..o + 8].try_into().unwrap()) }

#[derive(Clone, Copy, Debug)]
enum Mkt { Reaped, EmptySystem, Tombstoned }

struct World { svm: LiteSVM, prog: Address, pool: Address, receipt: Address, owner: Keypair, mkt: Address,
               perc: Address, dex: Address, mint: Address }

// env 0: LiteSVM built-in mainnet list (26 Oct 2026); 1: live mainnet set minus SIMD-0460 and direct mapping; 2: live mainnet set
fn features(env: u8) -> agave_feature_set::FeatureSet {
    if env == 0 { return LiteSVM::mainnet_feature_set(); }
    let path = std::env::var("MAINNET_FEATURES").expect("MAINNET_FEATURES file");
    let mut fs = agave_feature_set::FeatureSet::default();
    for line in std::fs::read_to_string(path).unwrap().lines() {
        let mut it = line.split_whitespace();
        let (k, slot) = (it.next().unwrap(), it.next().unwrap().parse::<u64>().unwrap());
        if env == 1 && (k == VASA || k == ADDM) { continue; }
        fs.activate(&Address::from_str(k).unwrap(), slot);
    }
    fs
}

fn setup(elf: &[u8], env: u8, delay: u64, mkt: Mkt) -> World {
    // Same steps as LiteSVM::new()/into_basic, but the feature set is installed BEFORE with_builtins builds the
    // program runtime environment (with_feature_set alone leaves the old environment in place).
    let mut svm = LiteSVM::default().with_feature_set(features(env)).with_builtins()
        .with_lamports(1_000_000u64 * 1_000_000_000).with_sysvars().with_feature_accounts().with_default_programs()
        .with_sigverify(true).with_blockhash_check(true);
    let prog = Keypair::new().pubkey();
    svm.add_program(prog, elf).unwrap();
    let owner = Keypair::new();
    svm.airdrop(&owner.pubkey(), 10_000_000_000).unwrap();
    let (pool, receipt, mktk, perc, dex, mint) = (Keypair::new().pubkey(), Keypair::new().pubkey(),
        Keypair::new().pubkey(), Keypair::new().pubkey(), Keypair::new().pubkey(), Keypair::new().pubkey());
    let mut p = vec![0u8; 168];
    put32(&mut p, 0, 0x50534E49); p[5] = 0; // INSP, insurance kind
    put64(&mut p, 8, 0); put64(&mut p, 16, 1_000_000);
    putk(&mut p, 24, &perc); putk(&mut p, 56, &dex); putk(&mut p, 88, &mktk); putk(&mut p, 120, &mint);
    put64(&mut p, 152, delay); put64(&mut p, 160, 7);
    svm.set_account(pool, Account { lamports: 10_000_000, data: p, owner: prog, executable: false, rent_epoch: 0 }).unwrap();
    let mut r = vec![0u8; 136];
    put32(&mut r, 0, 0x52534E49); put64(&mut r, 8, 500); putk(&mut r, 16, &pool); putk(&mut r, 48, &owner.pubkey());
    svm.set_account(receipt, Account { lamports: 2_000_000, data: r, owner: prog, executable: false, rent_epoch: 0 }).unwrap();
    match mkt {
        Mkt::Reaped => {} // CloseAccount (op 19) set lamports 0 -> account deleted by the runtime
        Mkt::EmptySystem => svm.set_account(mktk, Account { lamports: 1_000_000, data: vec![], owner: Address::default(),
            executable: false, rent_epoch: 0 }).unwrap(),
        Mkt::Tombstoned => { // what CloseAccount leaves in memory: zeroed, magic DEAD, still allocated (control only)
            let mut m = vec![0u8; 1024]; put32(&mut m, 0, 0x44454144);
            svm.set_account(mktk, Account { lamports: 1_000_000, data: m, owner: perc, executable: false, rent_epoch: 0 }).unwrap() }
    }
    World { svm, prog, pool, receipt, owner, mkt: mktk, perc, dex, mint }
}

fn send(w: &mut World, ix: Instruction) -> Result<Vec<String>, String> {
    w.svm.expire_blockhash();
    let msg = Message::new(&[ix], Some(&w.owner.pubkey()));
    let tx = Transaction::new(&[&w.owner], msg, w.svm.latest_blockhash());
    match w.svm.send_transaction(tx) {
        Ok(r) => Ok(r.logs),
        Err(e) => Err(format!("{:?} | logs: {:?}", e.err, e.meta.logs.iter().filter(|l| !l.contains("consumed")).collect::<Vec<_>>())),
    }
}

fn withdraw(w: &mut World) -> Result<Vec<String>, String> { // op 2, burn 500 (all), delay 0 pool
    let mut d = vec![2u8]; d.extend_from_slice(&500u64.to_le_bytes());
    let metas = vec![AccountMeta::new(w.pool, false), AccountMeta::new(w.receipt, false), AccountMeta::new(w.owner.pubkey(), true),
        AccountMeta::new(w.dex, false), AccountMeta::new(w.mkt, false), AccountMeta::new(Keypair::new().pubkey(), false),
        AccountMeta::new_readonly(w.mint, false), AccountMeta::new(Keypair::new().pubkey(), false),
        AccountMeta::new_readonly(Keypair::new().pubkey(), false), AccountMeta::new_readonly(w.perc, false)];
    send(w, Instruction { program_id: w.prog, accounts: metas, data: d })
}
fn request(w: &mut World) -> Result<Vec<String>, String> { // op 4, queue 500
    let mut d = vec![4u8]; d.extend_from_slice(&500u64.to_le_bytes());
    let metas = vec![AccountMeta::new_readonly(w.pool, false), AccountMeta::new(w.receipt, false),
        AccountMeta::new_readonly(w.owner.pubkey(), true), AccountMeta::new_readonly(w.mkt, false)];
    send(w, Instruction { program_id: w.prog, accounts: metas, data: d })
}
fn close_receipt(w: &mut World) -> Result<Vec<String>, String> {
    let metas = vec![AccountMeta::new(w.receipt, false), AccountMeta::new(w.owner.pubkey(), true)];
    send(w, Instruction { program_id: w.prog, accounts: metas, data: vec![3u8] })
}

fn main() {
    let elf = std::fs::read(std::env::args().nth(1).expect("elf path")).unwrap();
    let mut fails = 0;
    for envn in [0u8, 1, 2] {
        let env = ["litesvm-mainnet-26oct", "live-mainnet-minus-0460-dm", "live-mainnet"][envn as usize];
        let new_features = envn;
        for mkt in [Mkt::Reaped, Mkt::EmptySystem, Mkt::Tombstoned] {
            // Withdraw path (delay 0): burn all shares then CloseReceipt
            let mut w = setup(&elf, new_features, 0, mkt);
            let r = withdraw(&mut w);
            let sh = get64(&w.svm.get_account(&w.receipt).unwrap().data, 8);
            let c = if r.is_ok() { close_receipt(&mut w).map(|_| "ok".to_string()) } else { Err("skipped".into()) };
            println!("[{env}] mkt={mkt:?} Withdraw: {} | receipt.shares={sh} | CloseReceipt: {}",
                match &r { Ok(_) => "OK".to_string(), Err(e) => format!("FAIL {e}") }, match &c { Ok(s) => s.clone(), Err(e) => e.clone() });
            // RequestWithdraw path (delay 100)
            let mut w = setup(&elf, new_features, 100, mkt);
            let r = request(&mut w);
            let pend = get64(&w.svm.get_account(&w.receipt).unwrap().data, 88);
            println!("[{env}] mkt={mkt:?} RequestWithdraw: {} | pending={pend}",
                match &r { Ok(_) => "OK".to_string(), Err(e) => format!("FAIL {e}") });
            if r.is_err() { fails += 1; }
            if envn == 2 { let _ = new_features; }
        }
    }
    println!("request_failures={fails}");
}
