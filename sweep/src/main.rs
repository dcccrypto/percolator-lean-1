//! SIMD-0460 / direct-mapping differential sweep.
//!
//! Replays a corpus recorded by `svm-runner` (SWEEP_CORPUS) on the pinned certified ELFs in three environments
//! and compares outcome + post-state, for the recorded transaction and for generated account-state mutants.
//!   E0: LiteSVM's built-in mainnet list (what `LiteSVM::new()` / svm-runner use)
//!   E1: the live mainnet feature set (slot 483171455) WITHOUT virtual_address_space_adjustments / direct mapping
//!   E2: the live mainnet feature set
//! usage: sweep <corpus.bin> <elf-dir> <features.txt> [--shard i/n] [--list]
use litesvm::LiteSVM;
use sha2::{Digest, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_hash::Hash;
use solana_message::{compiled_instruction::CompiledInstruction, Message, MessageHeader};
use solana_signature::Signature;
use solana_transaction::Transaction;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::str::FromStr;

const VASA: &str = "7VgiehxNxu53KdxgLspGQY8myE6f7UokaWa4jsGcaSz";
const ADDM: &str = "CR3dVN2Yoo95Y96kLSTaziWDAQT2MNEpiWh5cqVq2pNE";

#[derive(Clone)]
struct Acct { exists: bool, lamports: u64, owner: Address, exec: bool, rent_epoch: u64, data: Vec<u8> }
#[derive(Clone)]
struct Ix { prog: u8, accts: Vec<u8>, data: Vec<u8> }
#[derive(Clone)]
struct Rec { slot: u64, ts: i64, keys: Vec<Address>, accts: Vec<Acct>, header: [u8; 3], ixs: Vec<Ix>, outcome: String }

struct Rd<'a> { b: &'a [u8], p: usize }
impl<'a> Rd<'a> {
    fn u8(&mut self) -> u8 { let v = self.b[self.p]; self.p += 1; v }
    fn u32(&mut self) -> u32 { let v = u32::from_le_bytes(self.b[self.p..self.p + 4].try_into().unwrap()); self.p += 4; v }
    fn u64(&mut self) -> u64 { let v = u64::from_le_bytes(self.b[self.p..self.p + 8].try_into().unwrap()); self.p += 8; v }
    fn bytes(&mut self, n: usize) -> Vec<u8> { let v = self.b[self.p..self.p + n].to_vec(); self.p += n; v }
    fn addr(&mut self) -> Address { let v: [u8; 32] = self.b[self.p..self.p + 32].try_into().unwrap(); self.p += 32; Address::from(v) }
}

fn parse(corpus: &[u8]) -> Vec<Rec> {
    let mut out = vec![];
    let mut p = 0;
    while p + 4 <= corpus.len() {
        let n = u32::from_le_bytes(corpus[p..p + 4].try_into().unwrap()) as usize;
        p += 4;
        let mut r = Rd { b: &corpus[p..p + n], p: 0 };
        p += n;
        let slot = r.u64();
        let ts = r.u64() as i64;
        let nk = r.u32() as usize;
        let (mut keys, mut accts) = (vec![], vec![]);
        for _ in 0..nk {
            keys.push(r.addr());
            if r.u8() == 0 { accts.push(Acct { exists: false, lamports: 0, owner: Address::default(), exec: false, rent_epoch: 0, data: vec![] }); continue; }
            let lamports = r.u64();
            let owner = r.addr();
            let exec = r.u8() != 0;
            let rent_epoch = r.u64();
            let dl = r.u32() as usize;
            let data = r.bytes(dl);
            accts.push(Acct { exists: true, lamports, owner, exec, rent_epoch, data });
        }
        let header = [r.u8(), r.u8(), r.u8()];
        let ni = r.u32() as usize;
        let mut ixs = vec![];
        for _ in 0..ni {
            let prog = r.u8();
            let na = r.u32() as usize;
            let accs = r.bytes(na);
            let dl = r.u32() as usize;
            let data = r.bytes(dl);
            ixs.push(Ix { prog, accts: accs, data });
        }
        let ol = r.u32() as usize;
        let outcome = String::from_utf8(r.bytes(ol)).unwrap();
        assert!(r.p == r.b.len(), "corpus frame not fully consumed (truncated/misaligned record)");
        out.push(Rec { slot, ts, keys, accts, header, ixs, outcome });
    }
    assert!(p == corpus.len(), "corpus has a truncated trailing frame");
    out
}

fn features(path: &str, drop_gates: bool) -> agave_feature_set::FeatureSet {
    let mut fs = agave_feature_set::FeatureSet::default();
    for line in std::fs::read_to_string(path).unwrap().lines() {
        let mut it = line.split_whitespace();
        let (Some(k), Some(slot)) = (it.next(), it.next()) else { continue };
        if drop_gates && (k == VASA || k == ADDM) { continue; }
        fs.activate(&Address::from_str(k).unwrap(), slot.parse().unwrap());
    }
    fs
}

fn new_svm(env: usize, feat: &str) -> LiteSVM {
    if env == 0 { return LiteSVM::new().with_sigverify(false).with_blockhash_check(false); }
    // install the feature set BEFORE with_builtins (with_feature_set alone keeps the old runtime environment)
    LiteSVM::default().with_feature_set(features(feat, env == 1)).with_builtins()
        .with_lamports(1_000_000u64 * 1_000_000_000).with_sysvars().with_feature_accounts().with_default_programs()
        .with_sigverify(false).with_blockhash_check(false)
}

struct Env { svm: LiteSVM, progs: HashMap<Address, u64>, ctr: u64 }
thread_local! { static LAST_LOGS: std::cell::RefCell<Vec<String>> = std::cell::RefCell::new(vec![]); }

#[derive(Clone, PartialEq, Eq, Debug)]
struct Fp { outcome: String, post: Vec<(u64, Address, bool, usize, [u8; 8])> }

fn h8(d: &[u8]) -> [u8; 8] { let h = Sha256::digest(d); h[..8].try_into().unwrap() }

fn run(env: &mut Env, rec: &Rec, accts: &[Acct], ixs: &[Ix], elfs: &HashMap<[u8; 32], Vec<u8>>) -> Fp {
    // install accounts
    for (i, k) in rec.keys.iter().enumerate() {
        let a = &accts[i];
        if a.exec {
            // (re)deploy when the same program id carries a different ELF in another record
            let sha: Option<[u8; 32]> = if a.data.len() == 32 { a.data[..].try_into().ok() } else { None };
            if let Some(elf) = sha.and_then(|h| elfs.get(&h)) {
                let id = { let h = Sha256::digest(elf); u64::from_le_bytes(h[..8].try_into().unwrap()) };
                if env.progs.insert(*k, id) != Some(id) { env.svm.add_program(*k, elf).unwrap(); }
            }
            continue; // default programs are already present
        }
        let acc = if a.exists { Account { lamports: a.lamports, data: a.data.clone(), owner: a.owner, executable: false, rent_epoch: a.rent_epoch } }
                  else { Account { lamports: 0, data: vec![], owner: Address::default(), executable: false, rent_epoch: 0 } };
        env.svm.set_account(*k, acc).unwrap();
    }
    let mut clock = env.svm.get_sysvar::<solana_clock::Clock>();
    clock.slot = rec.slot; clock.unix_timestamp = rec.ts;
    env.svm.set_sysvar(&clock);
    let msg = Message {
        header: MessageHeader { num_required_signatures: rec.header[0], num_readonly_signed_accounts: rec.header[1], num_readonly_unsigned_accounts: rec.header[2] },
        account_keys: rec.keys.clone(),
        recent_blockhash: Hash::default(),
        instructions: ixs.iter().map(|x| CompiledInstruction { program_id_index: x.prog, accounts: x.accts.clone(), data: x.data.clone() }).collect(),
    };
    env.ctr += 1;
    let mut sig = [0u8; 64];
    sig[..8].copy_from_slice(&env.ctr.to_le_bytes());
    let tx = Transaction { signatures: vec![Signature::from(sig); rec.header[0] as usize], message: msg };
    let res = env.svm.send_transaction(tx);
    let outcome = match &res { Ok(_) => "ok".to_string(), Err(e) => format!("{:?}", e.err) };
    LAST_LOGS.with(|l| *l.borrow_mut() = match &res { Ok(m) => m.logs.clone(), Err(e) => e.meta.logs.clone() });
    let mut post = vec![];
    for (i, k) in rec.keys.iter().enumerate() {
        if accts[i].exec { continue; }
        match env.svm.get_account(k) {
            Some(a) => post.push((a.lamports, a.owner, a.executable, a.data.len(), h8(&a.data))),
            None => post.push((0, Address::default(), false, 0, [0; 8])),
        }
    }
    Fp { outcome, post: post.into_iter().map(|t| (t.0, t.1, t.2, t.3, t.4)).collect() }
}

#[derive(Clone, Debug)]
struct Mut { kind: &'static str, slot_in_ix: String }

fn acct_mutants(rec: &Rec, ixs: &[Ix], prefix: &str, base_slot: &str, only: Option<&[&str]>) -> Vec<(Mut, Vec<Acct>, Vec<Ix>)> {
    let mut out = vec![];
    // target accounts: referenced by an instruction, non-signer, non-exec, not a sysvar
    let nsig = rec.header[0] as usize;
    let mut targets: BTreeMap<usize, String> = BTreeMap::new();
    for (xi, ix) in ixs.iter().enumerate() {
        for (ai, &k) in ix.accts.iter().enumerate() {
            let k = k as usize;
            if k < nsig || rec.accts[k].exec { continue; }
            if rec.keys[k].to_string().starts_with("Sysvar") { continue; }
            targets.entry(k).or_insert(format!("ix{}.acct{}", xi, ai));
        }
    }
    let sys = Address::default();
    let kinds_all: [&'static str; 9] = ["reaped", "empty-system", "empty-owned", "shrink-1", "shrink-to-4", "shrink-half", "zeroed", "tombstone-DEAD", "grow+1"];
    for (&k, slot) in &targets {
        let a = &rec.accts[k];
        let n = a.data.len();
        for kind in kinds_all {
            if let Some(o) = only { if !o.contains(&kind) { continue; } }
            let na = if a.exists { match kind {
                "reaped" => Some(Acct { exists: false, ..a.clone() }),
                "empty-system" => Some(Acct { lamports: a.lamports.max(1_000_000), owner: sys, data: vec![], ..a.clone() }),
                "empty-owned" => if n > 0 { Some(Acct { data: vec![], ..a.clone() }) } else { None },
                "shrink-1" => if n > 1 { Some(Acct { data: a.data[..n - 1].to_vec(), ..a.clone() }) } else { None },
                "shrink-to-4" => if n > 4 { Some(Acct { data: a.data[..4].to_vec(), ..a.clone() }) } else { None },
                "shrink-half" => if n > 8 { Some(Acct { data: a.data[..n / 2].to_vec(), ..a.clone() }) } else { None },
                "zeroed" => if a.data.iter().any(|&b| b != 0) { Some(Acct { data: vec![0; n], ..a.clone() }) } else { None },
                "tombstone-DEAD" => if n >= 4 && a.owner != sys { let mut d = vec![0; n]; d[..4].copy_from_slice(&0x44454144u32.to_le_bytes()); Some(Acct { data: d, ..a.clone() }) } else { None },
                "grow+1" => { let mut g = a.data.clone(); g.push(0); Some(Acct { data: g, ..a.clone() }) }
                _ => None } }
            else if kind == "empty-system" { Some(Acct { exists: true, lamports: 1_000_000, owner: sys, data: vec![], exec: false, rent_epoch: 0 }) } else { None };
            if let Some(na) = na {
                let mut v = rec.accts.clone();
                v[k] = na;
                let kn: &'static str = Box::leak(format!("{prefix}{kind}").into_boxed_str());
                out.push((Mut { kind: kn, slot_in_ix: format!("{base_slot}{slot}") }, v, ixs.to_vec()));
            }
        }
    }
    out
}

fn mutants(rec: &Rec, swap_ops: &HashMap<Address, Vec<u8>>) -> Vec<(Mut, Vec<Acct>, Vec<Ix>)> {
    let mut out = acct_mutants(rec, &rec.ixs, "", "", None);
    // instruction data truncation
    for (xi, ix) in rec.ixs.iter().enumerate() {
        if ix.data.len() > 1 { let mut v = rec.ixs.clone(); v[xi].data.truncate(ix.data.len() - 1); out.push((Mut { kind: "ixdata-1", slot_in_ix: format!("ix{}", xi) }, rec.accts.clone(), v)); }
    }
    // opcode swap: same accounts, other opcodes of the same program (exposes handlers the corpus never reaches),
    // each also combined with the load-relevant account mutations.
    for (xi, ix) in rec.ixs.iter().enumerate() {
        let pk = rec.keys[ix.prog as usize];
        let Some(ops) = swap_ops.get(&pk) else { continue };
        let cur = ix.data.first().copied().unwrap_or(255);
        for &op in ops {
            if op == cur { continue; }
            let mut d = ix.data.clone();
            if d.is_empty() { d.push(op); } else { d[0] = op; }
            if d.len() < 40 { d.resize(40, 0); }
            let mut v = rec.ixs.clone();
            v[xi].data = d;
            let tag = format!("ix{}->op{}", xi, op);
            out.push((Mut { kind: "opswap", slot_in_ix: tag.clone() }, rec.accts.clone(), v.clone()));
            out.extend(acct_mutants(rec, &v, "opswap+", &format!("{tag}@"), Some(&["reaped", "empty-owned", "shrink-to-4", "zeroed"])));
        }
    }
    out
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let corpus = std::fs::read(&a[1]).unwrap();
    let elf_dir = &a[2];
    let feat = &a[3];
    let (mut shard, mut nshard) = (0usize, 1usize);
    let mut list = false;
    let mut i = 4;
    while i < a.len() {
        if a[i] == "--shard" { let (x, y) = a[i + 1].split_once('/').unwrap(); shard = x.parse().unwrap(); nshard = y.parse().unwrap(); i += 1; }
        if a[i] == "--list" { list = true; }
        i += 1;
    }
    // ELF identification: sha256 of the recorded executable account data vs sha256 of each ELF file (and its name)
    let mut by_sha: HashMap<[u8; 32], String> = HashMap::new();
    let mut elf_bytes: HashMap<String, Vec<u8>> = HashMap::new();
    for e in std::fs::read_dir(elf_dir).unwrap() {
        let p = e.unwrap().path();
        if p.extension().map(|x| x == "so").unwrap_or(false) {
            let d = std::fs::read(&p).unwrap();
            by_sha.insert(Sha256::digest(&d).into(), p.file_stem().unwrap().to_string_lossy().into_owned());
            elf_bytes.insert(p.file_stem().unwrap().to_string_lossy().into_owned(), d);
        }
    }
    let recs = parse(&corpus);
    let mut prog_name: HashMap<Address, String> = HashMap::new();
    let elfs: HashMap<[u8; 32], Vec<u8>> = by_sha.iter().map(|(h, n)| (*h, elf_bytes[n].clone())).collect();
    // per-record name of the program at key index i (the same program id can carry different ELFs in different records)
    let rec_name = |r: &Rec, i: usize| -> String {
        let a = &r.accts[i];
        if a.exec && a.data.len() == 32 { let h: [u8; 32] = a.data[..].try_into().unwrap(); if let Some(n) = by_sha.get(&h) { return n.clone(); } }
        "builtin".to_string()
    };
    let mut unknown_exec: HashSet<Address> = HashSet::new();
    let mut multi_elf_keys: HashSet<Address> = HashSet::new();
    for r in &recs {
        for (i, k) in r.keys.iter().enumerate() {
            let ac = &r.accts[i];
            if ac.exec && ac.data.len() == 32 {
                let sha: [u8; 32] = ac.data[..].try_into().unwrap();
                if let Some(n) = by_sha.get(&sha) {
                    if let Some(prev) = prog_name.insert(*k, n.clone()) { if &prev != n { multi_elf_keys.insert(*k); } }
                } else { unknown_exec.insert(*k); }
            }
        }
    }
    eprintln!("program ids carrying more than one ELF across records: {}", multi_elf_keys.len());
    eprintln!("records={} programs identified={} unidentified executable keys={}", recs.len(), prog_name.len(), unknown_exec.len());
    if list {
        for k in &unknown_exec { println!("unidentified exec {k}"); }
        let mut c: BTreeMap<String, usize> = BTreeMap::new();
        for r in &recs { for ix in &r.ixs { let n = prog_name.get(&r.keys[ix.prog as usize]).cloned().unwrap_or(format!("other:{}", r.keys[ix.prog as usize])); *c.entry(format!("{n} op{:02x}", ix.data.first().copied().unwrap_or(255))).or_default() += 1; } }
        for (k, v) in c { println!("{k}: {v}"); }
        return;
    }
    let opmap: HashMap<&str, Vec<u8>> = [
        ("percolator", vec![0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 22, 23, 24, 25]),
        ("percolator_vault", (0..=9).collect()), ("insurance_module", (0..=5).collect()), ("reward_module", (0..=4).collect()),
        ("governance_module", (0..=10).collect()), ("incentives_module", (0..=8).collect()), ("oracle_adapter", vec![0, 1]),
        ("oracle_amm_matcher", vec![0, 2, 3, 4]), ("ewma_oracle", vec![0, 1, 2]), ("limit_matcher", (0..=5).collect()),
        ("matcher", vec![0, 1, 2]), ("evil_matcher", vec![0, 1, 2]),
    ].into_iter().collect();
    let opswap_on = std::env::var("SWEEP_OPSWAP").is_ok();
    let swap_for = |r: &Rec| -> HashMap<Address, Vec<u8>> {
        let mut m = HashMap::new();
        if opswap_on { for i in 0..r.keys.len() { if let Some(o) = opmap.get(rec_name(r, i).as_str()) { m.insert(r.keys[i], o.clone()); } } }
        m
    };
    let mut case: Option<(usize, String, String)> = None;
    if let Some(p) = a.iter().position(|x| x == "--case") { case = Some((a[p + 1].parse().unwrap(), a[p + 2].clone(), a[p + 3].clone())); }
    let mut envs: Vec<Env> = (0..3).map(|e| Env { svm: new_svm(e, feat), progs: HashMap::new(), ctr: 0 }).collect();
    // executable accounts that LiteSVM already provides (System, Token, Token-2022, ATA, ...) are not "unknown"
    unknown_exec.retain(|k| !envs[0].svm.get_account(k).map(|a| a.executable).unwrap_or(false));
    eprintln!("truly unidentified executable keys={}", unknown_exec.len());
    if let Some((ri, kind, slot)) = case {
        let rec = &recs[ri];
        println!("record#{ri} outcome(recorded)={} slot={}", rec.outcome, rec.slot);
        for (xi, ix) in rec.ixs.iter().enumerate() {
            println!(" ix{xi} prog={} data[..16]={:02x?} len={}", rec_name(rec, ix.prog as usize), &ix.data[..ix.data.len().min(16)], ix.data.len());
            for (ai, &k) in ix.accts.iter().enumerate() {
                let ac = &rec.accts[k as usize];
                println!("   acct{ai}: {} exists={} owner={} len={} lamports={} exec={}", rec.keys[k as usize], ac.exists, rec.keys.iter().position(|x| *x == ac.owner).map(|j| rec_name(rec, j)).filter(|n| n != "builtin").unwrap_or(ac.owner.to_string()), ac.data.len(), ac.lamports, ac.exec);
            }
        }
        let all = { let mut c = vec![(Mut { kind: "baseline", slot_in_ix: "-".into() }, rec.accts.clone(), rec.ixs.clone())]; c.extend(mutants(rec, &swap_for(rec))); c };
        for (m, accts, ixs) in all {
            if m.kind != kind || (slot != "*" && m.slot_in_ix != slot) { continue; }
            for e in [0usize, 1, 2] {
                let f = run(&mut envs[e], rec, &accts, &ixs, &elfs);
                println!("[{}@{}] E{e}: {}", m.kind, m.slot_in_ix, f.outcome);
                LAST_LOGS.with(|l| for x in l.borrow().iter().filter(|x| !x.contains("consumed")) { println!("      {x}"); });
            }
        }
        return;
    }
    // divergence groups: key -> (count, first witness description)
    let mut groups: BTreeMap<String, (usize, String)> = BTreeMap::new();
    let (mut n_runs, mut n_base_div, mut n_skip, mut n_baseline_recorded_mismatch) = (0usize, 0usize, 0usize, 0usize);
    let mut per_prog_runs: BTreeMap<String, usize> = BTreeMap::new();
    for (ri, rec) in recs.iter().enumerate() {
        if ri % nshard != shard { continue; }
        if rec.keys.iter().enumerate().any(|(i, k)| rec.accts[i].exec && unknown_exec.contains(k)) { n_skip += 1; continue; }
        let names: Vec<String> = rec.ixs.iter().map(|ix| {
            let n = rec_name(rec, ix.prog as usize);
            format!("{n}:op{}", ix.data.first().copied().unwrap_or(255))
        }).collect();
        let label = names.join("+");
        let mut cases: Vec<(Mut, Vec<Acct>, Vec<Ix>)> = vec![(Mut { kind: "baseline", slot_in_ix: "-".into() }, rec.accts.clone(), rec.ixs.clone())];
        cases.extend(mutants(rec, &swap_for(rec)));
        for (m, accts, ixs) in cases {
            n_runs += 1;
            for n in &names { *per_prog_runs.entry(n.split(':').next().unwrap().to_string()).or_default() += 1; }
            let f0 = run(&mut envs[0], rec, &accts, &ixs, &elfs);
            if m.kind == "baseline" && f0.outcome != rec.outcome { n_baseline_recorded_mismatch += 1; println!("BASEMISMATCH\trecord#{ri}\t{label}\trecorded={}\treplayE0={}", rec.outcome, f0.outcome); }
            let f2 = run(&mut envs[2], rec, &accts, &ixs, &elfs);
            if f0 == f2 { continue; }
            let f1 = run(&mut envs[1], rec, &accts, &ixs, &elfs);
            let class = if f0.outcome != f2.outcome { "OUTCOME" } else { "STATE" };
            let attrib = if f1 == f0 { "gates" } else if f1 == f2 { "other-features" } else { "mixed" };
            if m.kind == "baseline" { n_base_div += 1; }
            // attribute to the instruction that actually fails in E2 (or E0 when E2 succeeds)
            let failing = |o: &str| -> Option<usize> { o.strip_prefix("InstructionError(").and_then(|r| r.split(',').next()).and_then(|n| n.parse().ok()) };
            let at = failing(&f2.outcome).or_else(|| failing(&f0.outcome)).map(|i| {
                let ix = &ixs[i.min(ixs.len() - 1)];
                format!("{}:op{}", rec_name(rec, ix.prog as usize), ix.data.first().copied().unwrap_or(255))
            }).unwrap_or_else(|| "?".to_string());
            let key = format!("{at} | {} @{} | {class} | {attrib} | E0={} -> E2={}", m.kind, m.slot_in_ix, f0.outcome, f2.outcome);
            let e = groups.entry(key).or_insert((0, format!("record#{ri}")));
            e.0 += 1;
        }
    }
    println!("# shard {shard}/{nshard}: records={} runs={} skipped(unknown exec)={} baseline-replay-vs-recorded-outcome mismatches={} baseline divergences E0 vs E2={}", recs.len(), n_runs, n_skip, n_baseline_recorded_mismatch, n_base_div);
    for (k, v) in &per_prog_runs { println!("# runs[{k}]={v}"); }
    for (k, (n, w)) in &groups { println!("DIV\t{n}\t{w}\t{k}"); }
}
