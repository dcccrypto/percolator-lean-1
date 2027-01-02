use mollusk_svm::Mollusk;
use solana_account::Account;
use solana_address::{address, Address};
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
include!("../../gen.rs");

fn main() {
    let a: Vec<String> = std::env::args().collect(); let (seed, from, to): (u64, u64, u64) = (a[1].parse().unwrap(), a[2].parse().unwrap(), a[3].parse().unwrap()); let w = world(); let payer = k(0xEE); std::panic::set_hook(Box::new(|_| {}));
    let script_elf = std::fs::read(format!("{}/acctscript.so", a[4])).unwrap(); let tok = std::fs::read(format!("{}/tok.so", a[4])).unwrap();
    let mut mo = Mollusk::default(); for (id, elf) in [(w.keys[14], &script_elf), (w.keys[15], &script_elf), (TOK, &tok)] { mo.add_program_with_loader_and_elf(&id, &V3, elf); } mo.set_compute_unit_limit(1_400_000);
    let mut fixed: Vec<(Address, Account)> = vec![(payer, acc(1_000_000_000_000, vec![], SYS))]; for (id, elf) in [(w.keys[14], &script_elf), (w.keys[15], &script_elf), (TOK, &tok)] { fixed.push(program(id, elf).pop().unwrap()); }
    for l in std::fs::read_to_string(&a[5]).unwrap().lines() { let f: Vec<&str> = l.split(' ').collect(); let Ok(i) = f[0].parse::<usize>() else { continue }; if f[1] == "none" { continue; } let data = f.get(4).unwrap_or(&""); let data = (0..data.len() / 2).map(|x| u8::from_str_radix(&data[2 * x..2 * x + 2], 16).unwrap()).collect(); fixed.push((w.keys[i], Account { lamports: f[1].parse().unwrap(), owner: f[2].parse().unwrap(), executable: f[3] == "1", data, rent_epoch: u64::MAX })); }
    for n in from..to {
        let (st, is) = case(&w, seed, n); if is.is_empty() { continue; } let mut accs: Vec<(Address, Account)> = st.into_iter().map(|(i, a)| (i, a.unwrap_or_default())).collect(); accs.extend(fixed.iter().cloned());
        for i in 0..N { if i != 21 && !accs.iter().any(|(x, _)| *x == w.keys[i]) { accs.push((w.keys[i], Account::default())); } }
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| mo.process_transaction_instructions(&is, &accs, Some(&payer)))) {
            Err(p) => println!("{n}\tpanic {}", p.downcast_ref::<String>().map_or("", |s| s).replace(['\n', '\t'], " ").chars().take(200).collect::<String>()),
            Ok(y) => { let e = match (&y.raw_result, format!("{:?}", y.program_result)) { (Err(e), _) => format!("{e:?}"), (Ok(_), p) if p == "Success" => "ok".into(), (_, p) => p };
                let fin = |i: usize| y.resulting_accounts.iter().find(|(x, _)| *x == w.keys[i]).or_else(|| accs.iter().find(|(x, _)| *x == w.keys[i])).map(|x| x.1.clone());
                let ac = (0..N).filter(|i| *i != 21).map(|i| one(fin(i).as_ref())).collect::<Vec<_>>().join(" "); println!("{n}\t{e}\t{}\t{:x}\t{ac}", y.compute_units_consumed, h(&y.return_data)); }
        }
    }
}
