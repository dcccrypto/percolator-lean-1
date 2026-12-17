use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_message::Message;
use solana_transaction::Transaction;
use std::collections::{HashMap, HashSet};
use std::env;
use std::fs;
use std::io::{self, BufRead, BufWriter, Write};

fn decode_hex(s: &str) -> Result<Vec<u8>, String> {
    if s == "-" || s.is_empty() {
        return Ok(Vec::new());
    }
    if s.len() % 2 != 0 {
        return Err(format!("odd hex len: {}", s.len()));
    }
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(s.len() / 2);
    for i in (0..bytes.len()).step_by(2) {
        let hi = hex_nibble(bytes[i])?;
        let lo = hex_nibble(bytes[i + 1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8, String> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(10 + b - b'a'),
        b'A'..=b'F' => Ok(10 + b - b'A'),
        _ => Err(format!("bad hex byte: {}", b)),
    }
}

fn encode_hex(data: &[u8]) -> String {
    if data.is_empty() {
        return "-".to_string();
    }
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(data.len() * 2);
    for &b in data {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0xf) as usize] as char);
    }
    s
}

fn parse_addr(s: &str) -> Result<Address, String> {
    let raw = decode_hex(s)?;
    if raw.len() != 32 {
        return Err(format!("addr len {} != 32", raw.len()));
    }
    let mut arr = [0u8; 32];
    arr.copy_from_slice(&raw);
    Ok(Address::from(arr))
}

fn normalize_err(err_dbg: &str) -> String {
    // Typical format: "InstructionError(0, Custom(103))" or "InstructionError(0, InvalidInstructionData)"
    if let Some(rest) = err_dbg.strip_prefix("InstructionError(0, ") {
        if let Some(inner) = rest.strip_suffix(')') {
            return format!("ERR:{}", inner.replace(' ', ""));
        }
    }
    format!("TXERR:{}", err_dbg.replace(' ', "_"))
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut svm = LiteSVM::new()
        .with_sigverify(false)
        .with_blockhash_check(false)
        .with_transaction_history(0);

    let mut prog_ids: HashMap<String, Address> = HashMap::new();
    let mut loaded_progs: HashSet<Address> = HashSet::new();

    // Built-in / system / token programs should never be overwritten by set_account
    loaded_progs.insert(Address::from([0u8; 32]));
    loaded_progs.insert(Address::from_str_const(
        "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA",
    ));
    loaded_progs.insert(Address::from_str_const(
        "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb",
    ));
    loaded_progs.insert(Address::from_str_const(
        "Sysvar1nstructions1111111111111111111111111",
    ));

    let mut i = 1;
    while i < args.len() {
        if args[i] == "--prog" && i + 1 < args.len() {
            // Format: name=hex32=path
            let parts: Vec<&str> = args[i + 1].splitn(3, '=').collect();
            if parts.len() != 3 {
                eprintln!("bad --prog spec: {}", args[i + 1]);
                std::process::exit(2);
            }
            let name = parts[0].to_string();
            let pid = parse_addr(parts[1]).expect("bad prog_id hex");
            let elf = fs::read(parts[2]).unwrap_or_else(|e| panic!("read {}: {}", parts[2], e));
            svm.add_program(pid, &elf)
                .unwrap_or_else(|e| panic!("add_program {}: {:?}", name, e));
            prog_ids.insert(name, pid);
            loaded_progs.insert(pid);
            i += 2;
        } else {
            eprintln!("unknown arg: {}", args[i]);
            std::process::exit(2);
        }
    }

    let payer = Address::from([0xFEu8; 32]);
    let sys_prog = Address::from([0u8; 32]);
    let mut prev_touched: Vec<Address> = Vec::new();

    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = BufWriter::new(stdout.lock());

    for line_res in stdin.lock().lines() {
        let line = match line_res {
            Ok(l) => l,
            Err(_) => break,
        };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let toks: Vec<&str> = trimmed.split_whitespace().collect();
        if toks.len() < 6 {
            writeln!(out, "HARNESS_ERR:too_few_tokens").unwrap();
            out.flush().unwrap();
            continue;
        }

        // Clean up accounts touched by previous test
        for k in prev_touched.drain(..) {
            if !loaded_progs.contains(&k) {
                let _ = svm.set_account(k, Account::default());
            }
        }
        let _ = svm.set_account(
            payer,
            Account {
                lamports: 100_000_000_000,
                data: Vec::new(),
                owner: sys_prog,
                executable: false,
                rent_epoch: 0,
            },
        );

        let prog_name = toks[0];
        let prog_id = match parse_addr(toks[1]) {
            Ok(p) => p,
            Err(e) => {
                writeln!(out, "HARNESS_ERR:prog_id:{}", e).unwrap();
                out.flush().unwrap();
                continue;
            }
        };
        let slot: u64 = toks[2].parse().unwrap_or(0);
        let unix_ts: i64 = toks[3].parse().unwrap_or(0);
        let ix_data = decode_hex(toks[4]).expect("bad ix_hex");
        let n_accts: usize = toks[5].parse().expect("bad n_accts");

        if toks.len() != 6 + n_accts * 7 {
            writeln!(
                out,
                "HARNESS_ERR:token_count_mismatch:{}_vs_{}",
                toks.len(),
                6 + n_accts * 7
            )
            .unwrap();
            out.flush().unwrap();
            continue;
        }

        // Verify program is loaded (either by name or direct prog_id)
        if !loaded_progs.contains(&prog_id) {
            if let Some(&pid) = prog_ids.get(prog_name) {
                let _ = pid;
            }
            writeln!(out, "HARNESS_ERR:unloaded_prog:{}", prog_name).unwrap();
            out.flush().unwrap();
            continue;
        }

        svm.set_sysvar(&Clock {
            slot,
            epoch_start_timestamp: 0,
            epoch: 0,
            leader_schedule_epoch: 0,
            unix_timestamp: unix_ts,
        });

        let mut metas = Vec::with_capacity(n_accts);
        let mut keys_in_order = Vec::with_capacity(n_accts);
        let mut seen_set = HashSet::new();

        for idx in 0..n_accts {
            let base = 6 + idx * 7;
            let key = parse_addr(toks[base]).expect("bad key");
            let owner = parse_addr(toks[base + 1]).expect("bad owner");
            let lamports: u64 = toks[base + 2].parse().expect("bad lamports");
            let is_signer = toks[base + 3] == "1";
            let is_writable = toks[base + 4] == "1";
            let is_exec = toks[base + 5] == "1";
            let data = decode_hex(toks[base + 6]).expect("bad data");

            keys_in_order.push(key);
            if seen_set.insert(key) {
                if !loaded_progs.contains(&key) {
                    svm.set_account(
                        key,
                        Account {
                            lamports,
                            data,
                            owner,
                            executable: is_exec,
                            rent_epoch: 0,
                        },
                    )
                    .expect("set_account failed");
                    prev_touched.push(key);
                }
            }

            if is_writable {
                metas.push(AccountMeta::new(key, is_signer));
            } else {
                metas.push(AccountMeta::new_readonly(key, is_signer));
            }
        }

        let ix = Instruction {
            program_id: prog_id,
            accounts: metas,
            data: ix_data,
        };
        let msg = Message::new(&[ix], Some(&payer));
        let tx = Transaction::new_unsigned(msg);

        match svm.send_transaction(tx) {
            Ok(_meta) => {
                write!(out, "OK {}", keys_in_order.len()).unwrap();
                for k in &keys_in_order {
                    if let Some(acc) = svm.get_account(k) {
                        write!(out, " {} {}", acc.lamports, encode_hex(&acc.data)).unwrap();
                    } else {
                        write!(out, " 0 -").unwrap();
                    }
                }
                writeln!(out).unwrap();
            }
            Err(e) => {
                let tag = normalize_err(&format!("{:?}", e.err));
                writeln!(out, "{} 0", tag).unwrap();
            }
        }
        out.flush().unwrap();
    }
}
