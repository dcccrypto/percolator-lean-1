// diff LOG CASES DIR: runs DIR/<p>.{cert,plain}.so on the cases in LiteSVM and compares with the lines "R p i ..." of the source's run
use {litesvm::LiteSVM, solana_account::{Account, ReadableAccount}, solana_address::Address, solana_instruction::{account_meta::AccountMeta, Instruction}, solana_keypair::Keypair, solana_message::Message, solana_signer::Signer, solana_transaction::Transaction, std::collections::BTreeMap};
fn unhex(s: &str) -> Vec<u8> { if s == "-" { return vec![]; } (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect() }
fn first(a: &[u8], b: &[u8]) -> String { if a.len() != b.len() { return format!("len {} / {}", a.len(), b.len()); } let i = a.iter().zip(b).position(|(x, y)| x != y).unwrap(); let j = i & !7; format!("at {i}: source {:02x?} chain {:02x?}", &a[j..(j + 8).min(a.len())], &b[j..(j + 8).min(b.len())]) }
fn main() {
    let v: Vec<String> = std::env::args().collect();
    let log = std::fs::read_to_string(&v[1]).unwrap();
    let cases: Vec<(Vec<u8>, Vec<u8>)> = std::fs::read_to_string(&v[2]).unwrap().lines().map(|l| { let (a, b) = l.split_once(' ').unwrap(); (unhex(a), unhex(b)) }).collect();
    let mut want: BTreeMap<&str, Vec<Vec<&str>>> = BTreeMap::new();
    for l in log.lines().filter(|l| l.starts_with("R ")) { let w: Vec<&str> = l.split(' ').collect(); want.entry(w[1]).or_default().push(w); }
    let (program, a, b) = (Address::new_from_array([9; 32]), Address::new_from_array([1; 32]), Address::new_from_array([2; 32]));
    let payer = Keypair::new();
    let mut kinds: BTreeMap<String, (u64, String)> = BTreeMap::new();
    let (mut runs, mut oks, mut progs) = ([0u64; 2], [0u64; 2], [0u64; 2]);
    for (p, rows) in &want {
        for (t, tag) in ["cert", "plain"].iter().enumerate() {
            let Ok(elf) = std::fs::read(format!("{}/{p}.{tag}.so", v[3])) else { continue };
            progs[t] += 1;
            let mut svm = LiteSVM::new().with_sigverify(false).with_blockhash_check(false);
            svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
            let mut note = |k: String, d: String| { let e = kinds.entry(format!("{tag} {k}")).or_insert((0, d)); e.0 += 1; };
            if let Err(e) = svm.add_program(program, &elf) { note("LOAD".into(), format!("{p} {e:?}")); continue; }
            for (i, w) in rows.iter().enumerate() {
                let (da, db) = &cases[i];
                for (k, d) in [(a, da), (b, db)] { svm.set_account(k, Account { lamports: 10_000_000_000, data: d.clone(), owner: program, executable: false, rent_epoch: u64::MAX }).unwrap(); }
                let ix = Instruction { program_id: program, data: vec![], accounts: vec![AccountMeta::new(a, false), AccountMeta::new(b, false)] };
                let tx = Transaction::new_unsigned(Message::new(&[ix], Some(&payer.pubkey())));
                runs[t] += 1;
                let at = format!("{p} case {i}");
                match (svm.simulate_transaction(tx), w[3]) {
                    (Ok(r), "ok") => {
                        oks[t] += 1;
                        for (k, n, m) in [(a, "A", w[4]), (b, "B", w[5])] {
                            let got = r.post_accounts.iter().find(|x| x.0 == k).map(|x| x.1.data().to_vec()).unwrap_or_default();
                            let m = unhex(m);
                            if got != m { note(format!("MEMORY {n}"), format!("{at} {}", first(&m, &got))); }
                        }
                        let mut ret = r.meta.return_data.data.clone(); let m = unhex(w[6]);
                        ret.resize(m.len().max(ret.len()), 0);
                        if ret != m { note("RETURN".into(), format!("{at} {}", first(&m, &ret))); }
                        let logs: Vec<String> = r.meta.logs.iter().filter_map(|l| l.strip_prefix("Program log: 0x")).map(|l| l.split(", ").map(|x| u64::from_str_radix(x.trim_start_matches("0x"), 16).unwrap().to_string()).collect::<Vec<_>>().join("/")).collect();
                        if logs.join(",") != w.get(7).copied().unwrap_or("") { note("LOG".into(), format!("{at} source {:?} chain {logs:?}", w.get(7))); }
                    }
                    (Ok(_), _) => note("CHAIN OK, SOURCE REFUSES".into(), format!("{at} {}", w[4])),
                    (Err(e), "ok") => { let s = format!("{:?}", e.err); let why = e.meta.logs.iter().rev().take(2).cloned().collect::<Vec<_>>().join(" | "); note(format!("CHAIN REFUSES, SOURCE OK {s}"), format!("{at} {why}")); }
                    (Err(e), _) => {
                        let s = format!("{:?}", e.err); let c: u64 = w[4].parse().unwrap();
                        let same = if c < 1000 { s.contains(&format!("Custom({c})")) } else { !s.contains("Custom(") };
                        if !same { note(format!("CODE {}", s.chars().filter(|c| !c.is_ascii_digit()).collect::<String>()), format!("{at} source {c} chain {s} {:?}", e.meta.logs.iter().rev().take(2).collect::<Vec<_>>())); }
                    }
                }
            }
        }
    }
    println!("SUM programs cert {} plain {} runs cert {} plain {} both ok cert {} plain {}", progs[0], progs[1], runs[0], runs[1], oks[0], oks[1]);
    for (k, (n, d)) in kinds { println!("DIFF {k} x{n}: {d}"); }
}
