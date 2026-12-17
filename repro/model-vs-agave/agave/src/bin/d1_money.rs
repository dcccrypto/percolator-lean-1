// Independent LiteSVM re-check of D1 (wrapped-SOL quote mint) against the certified percolator.so.
// Mainnet-faithful: real NATIVE_MINT account data (evidence/native_mint_mainnet.json), real spl-token
// (LiteSVM's bundled 3.5.0; compare with mainnet separately), Rent set to mainnet's value.
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_message::Message;
use solana_transaction::Transaction;
use std::env;
use std::fs;

const TOKEN: &str = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
const NATIVE: &str = "So11111111111111111111111111111111111111112";

fn tok() -> Address { Address::from_str_const(TOKEN) }
fn sys() -> Address { Address::from([0u8; 32]) }
fn rd64(d: &[u8], o: usize) -> u64 { u64::from_le_bytes(d[o..o + 8].try_into().unwrap()) }
fn rd32(d: &[u8], o: usize) -> u32 { u32::from_le_bytes(d[o..o + 4].try_into().unwrap()) }

struct Env { svm: LiteSVM, payer: Address, core: Address }

impl Env {
    fn send(&mut self, label: &str, ixs: &[Instruction]) -> Result<(), String> {
        let msg = Message::new(ixs, Some(&self.payer));
        let tx = Transaction::new_unsigned(msg);
        match self.svm.send_transaction(tx) {
            Ok(_) => { println!("  [{label}] OK"); Ok(()) }
            Err(e) => { let s = format!("{:?}", e.err); println!("  [{label}] ERR {s}"); Err(s) }
        }
    }
    fn acct(&self, k: &Address) -> Account { self.svm.get_account(k).unwrap_or_default() }
    fn show_tok(&self, name: &str, k: &Address) {
        let a = self.acct(k);
        if a.data.len() >= 165 {
            let nat = if rd32(&a.data, 109) == 1 { format!("Some({})", rd64(&a.data, 113)) } else { "None".into() };
            println!("    {name}: lamports={} amount={} is_native={}", a.lamports, rd64(&a.data, 64), nat);
        } else { println!("    {name}: lamports={} data_len={}", a.lamports, a.data.len()); }
    }
    fn dex(&self, k: &Address) -> (u64, u64) { let a = self.acct(k); (rd64(&a.data, 88), rd64(&a.data, 96)) }
}

fn create_account(from: &Address, new: &Address, lamports: u64, space: u64, owner: &Address) -> Instruction {
    let mut d = vec![0, 0, 0, 0];
    d.extend_from_slice(&lamports.to_le_bytes());
    d.extend_from_slice(&space.to_le_bytes());
    d.extend_from_slice(owner.as_ref());
    Instruction { program_id: sys(), accounts: vec![AccountMeta::new(*from, true), AccountMeta::new(*new, true)], data: d }
}
fn init_acct3(acc: &Address, mint: &Address, owner: &Address) -> Instruction {
    let mut d = vec![18u8]; d.extend_from_slice(owner.as_ref());
    Instruction { program_id: tok(), accounts: vec![AccountMeta::new(*acc, false), AccountMeta::new_readonly(*mint, false)], data: d }
}
fn sync_native(acc: &Address) -> Instruction {
    Instruction { program_id: tok(), accounts: vec![AccountMeta::new(*acc, false)], data: vec![17] }
}
fn sys_transfer(from: &Address, to: &Address, lamports: u64) -> Instruction {
    let mut d = vec![2, 0, 0, 0]; d.extend_from_slice(&lamports.to_le_bytes());
    Instruction { program_id: sys(), accounts: vec![AccountMeta::new(*from, true), AccountMeta::new(*to, false)], data: d }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let elf = fs::read(&args[1]).expect("percolator.so");
    let mint_json: serde_json::Value = serde_json::from_str(&fs::read_to_string(&args[2]).unwrap()).unwrap();
    let mode = args.get(3).map(|s| s.as_str()).unwrap_or("mainnet-rent");
    use base64::Engine;
    let mint_data = base64::engine::general_purpose::STANDARD
        .decode(mint_json["result"]["value"]["data"][0].as_str().unwrap()).unwrap();
    let mint_lamports = mint_json["result"]["value"]["lamports"].as_u64().unwrap();

    let mut svm = LiteSVM::new().with_sigverify(false).with_blockhash_check(false);
    let core = Address::from([0x11u8; 32]);
    svm.add_program(core, &elf).expect("add_program");
    let payer = Address::from([0xFEu8; 32]);
    svm.set_account(payer, Account { lamports: 1_000_000_000_000, data: vec![], owner: sys(), executable: false, rent_epoch: 0 }).unwrap();
    let native = Address::from_str_const(NATIVE);
    svm.set_account(native, Account { lamports: mint_lamports, data: mint_data.clone(), owner: tok(), executable: false, rent_epoch: 0 }).unwrap();
    if mode.starts_with("mainnet") {
        let mut r = svm.get_sysvar::<solana_rent::Rent>();
        r.lamports_per_byte = 2575; // calibrated so minimum_balance(165) == 754475 (mainnet value measured via RPC)
        svm.set_sysvar(&r);
    }
    let min165 = svm.minimum_balance_for_rent_exemption(165);
    println!("mode={mode}  LiteSVM minimum_balance(165) = {min165}  (mainnet getMinimumBalanceForRentExemption(165) = 754475 measured 2026-12-17)");
    println!("NATIVE_MINT data[0..82] real: supply={} decimals={} init={} freezeOpt={}", rd64(&mint_data, 36), mint_data[44], mint_data[45], rd32(&mint_data, 46));
    if let Some(tp) = args.get(5) {
        let tel = fs::read(tp).expect("token elf");
        svm.add_program(tok(), &tel).expect("override token program");
        println!("token program overridden with {tp} ({} bytes)", tel.len());
    }
    let mut e = Env { svm, payer, core };

    let rent_param: u64 = args.get(4).map(|s| s.parse().unwrap()).unwrap_or(2_039_280);
    let admin = Address::from([0xA1u8; 32]);
    let alice = Address::from([0xB1u8; 32]);
    let dex = Address::from([0xD0u8; 32]);
    for k in [admin, alice] {
        e.svm.set_account(k, Account { lamports: 100_000_000_000, data: vec![], owner: sys(), executable: false, rent_epoch: 0 }).unwrap();
    }
    e.svm.set_account(dex, Account { lamports: 2_000_000, data: vec![0u8; 136], owner: core, executable: false, rent_epoch: 0 }).unwrap();
    let (vault, bump) = Address::find_program_address(&[b"dvlt", dex.as_ref()], &core);
    // optional pre-funding of the vault PDA address by anybody
    if mode == "prefund" {
        e.send("prefund vault PDA with 1_000_000_000 lamports", &[sys_transfer(&admin, &vault, 1_000_000_000)]).unwrap();
    }
    let mut d = vec![0u8, bump, 9, 0]; d.extend_from_slice(&rent_param.to_le_bytes());
    let init = Instruction { program_id: core, accounts: vec![
        AccountMeta::new(dex, true), AccountMeta::new(admin, true), AccountMeta::new_readonly(native, false),
        AccountMeta::new(vault, false), AccountMeta::new_readonly(tok(), false), AccountMeta::new_readonly(sys(), false)], data: d };
    println!("== Tx1 InitDex(quote=NATIVE_MINT, rentLamports={rent_param})");
    let r = e.send("InitDex", &[init]);
    e.show_tok("vault", &vault);
    if r.is_err() { return; }

    println!("== Tx2 Alice creates a real wSOL account (CreateAccount + InitializeAccount3 on NATIVE_MINT)");
    let alice_w = Address::from([0xB2u8; 32]);
    let alice_dst = Address::from([0xB3u8; 32]);
    for w in [alice_w, alice_dst] {
        let extra = if w == alice_w { 5_000_000_000u64 } else { 0 };
        e.send("create wSOL acct", &[create_account(&alice, &w, min165 + extra, 165, &tok()), init_acct3(&w, &native, &alice)]).unwrap();
    }
    e.show_tok("alice_w ", &alice_w);
    e.show_tok("alice_dst", &alice_dst);

    println!("== Tx3 InitPortfolio + DepositCollateral(1_000_000_000) of native wSOL");
    let pfl = Address::from([0xC0u8; 32]);
    e.svm.set_account(pfl, Account { lamports: 2_000_000, data: vec![0u8; 976], owner: core, executable: false, rent_epoch: 0 }).unwrap();
    let ip = Instruction { program_id: core, accounts: vec![
        AccountMeta::new_readonly(dex, false), AccountMeta::new(pfl, false), AccountMeta::new_readonly(alice, true)], data: vec![5] };
    e.send("InitPortfolio", &[ip]).unwrap();
    let dep = |amt: u64| { let mut d = vec![6u8]; d.extend_from_slice(&amt.to_le_bytes());
        Instruction { program_id: core, accounts: vec![
        AccountMeta::new(dex, false), AccountMeta::new(pfl, false), AccountMeta::new_readonly(alice, true),
        AccountMeta::new(alice_w, false), AccountMeta::new_readonly(native, false), AccountMeta::new(vault, false),
        AccountMeta::new_readonly(tok(), false)], data: d } };
    let r = e.send("DepositCollateral", &[dep(1_000_000_000)]);
    e.show_tok("vault", &vault);
    e.show_tok("alice_w ", &alice_w);
    let (vb, tc) = e.dex(&dex);
    println!("    dex.vaultBalance={vb} dex.totalCapital={tc}  vault.amount={}  => excess(vault.amount - vaultBalance)={}", rd64(&e.acct(&vault).data, 64), rd64(&e.acct(&vault).data, 64) as i128 - vb as i128);
    if r.is_err() { return; }

    println!("== Tx4 donation: anybody sends 7_000 lamports to vault PDA + SyncNative");
    e.send("donate+sync", &[sys_transfer(&admin, &vault, 7_000), sync_native(&vault)]).unwrap();
    e.show_tok("vault", &vault);
    let (vb, _) = e.dex(&dex);
    println!("    dex.vaultBalance={vb} vault.amount={} (invariant vaultBal <= splBal)", rd64(&e.acct(&vault).data, 64));

    println!("== Tx5 Withdraw more than ledger credit (1_000_000_001) must fail; then exact 1_000_000_000 to a native wSOL dst");
    let wd = |amt: u64| { let mut d = vec![7u8]; d.extend_from_slice(&amt.to_le_bytes());
        Instruction { program_id: core, accounts: vec![
        AccountMeta::new(dex, false), AccountMeta::new(pfl, false), AccountMeta::new_readonly(alice, true),
        AccountMeta::new(alice_dst, false), AccountMeta::new_readonly(native, false), AccountMeta::new(vault, false),
        AccountMeta::new_readonly(tok(), false)], data: d } };
    let _ = e.send("Withdraw(too much)", &[wd(1_000_000_001)]);
    let r = e.send("Withdraw(exact)", &[wd(1_000_000_000)]);
    e.show_tok("vault", &vault);
    e.show_tok("alice_dst", &alice_dst);
    let (vb, tc) = e.dex(&dex);
    println!("    dex.vaultBalance={vb} dex.totalCapital={tc} vault.amount={}", rd64(&e.acct(&vault).data, 64));
    let _ = r;
}
