//! `LiteSVM` wrapper used by the svm-runner suites.
//!
//! * `SIMD460_FEATURES=<file>`: build the SVM with the feature set listed in <file> (`<pubkey> <slot>` per line,
//!   e.g. `mainnet-features-slot483171455.txt`, which includes SIMD-0460 `virtual_address_space_adjustments` and
//!   account-data direct mapping). The feature set is installed BEFORE `with_builtins`, which is what rebuilds
//!   the program runtime environment (`with_feature_set` alone leaves the old one in place).
//!   Unset: unchanged behaviour (`LiteSVM::new()`, LiteSVM's built-in mainnet list).
//! * `SWEEP_CORPUS=<file>`: append every distinct transaction (pre-state of all referenced accounts, message,
//!   recorded outcome) to <file> for the mutation differential in `sweep/`.
use litesvm::LiteSVM as RawSvm;
use solana_account::Account;
use solana_address::Address;
use solana_transaction::versioned::VersionedTransaction;
use std::collections::HashMap;
use std::io::Write;
use std::ops::{Deref, DerefMut};
use std::sync::{Mutex, OnceLock};

#[derive(Clone)]
pub struct LiteSVM {
    inner: RawSvm,
}
impl Deref for LiteSVM {
    type Target = RawSvm;
    fn deref(&self) -> &RawSvm { &self.inner }
}
impl DerefMut for LiteSVM {
    fn deref_mut(&mut self) -> &mut RawSvm { &mut self.inner }
}

pub fn feature_set_from_file(path: &str) -> agave_feature_set::FeatureSet {
    use std::str::FromStr;
    let mut fs = agave_feature_set::FeatureSet::default();
    for line in std::fs::read_to_string(path).expect("SIMD460_FEATURES file").lines() {
        let mut it = line.split_whitespace();
        let (Some(k), Some(slot)) = (it.next(), it.next()) else { continue };
        fs.activate(&Address::from_str(k).unwrap(), slot.parse::<u64>().unwrap());
    }
    fs
}

pub fn new_raw() -> RawSvm {
    match std::env::var("SIMD460_FEATURES") {
        Ok(p) if !p.is_empty() => { let svm = RawSvm::default()
            .with_feature_set(feature_set_from_file(&p))
            .with_builtins()
            .with_lamports(1_000_000u64.wrapping_mul(1_000_000_000))
            .with_sysvars()
            .with_feature_accounts()
            .with_default_programs()
            .with_sigverify(true)
            .with_blockhash_check(true);
            if std::env::var("SIMD460_QUIET").is_err() {
                use std::str::FromStr;
                for (n, k) in [("virtual_address_space_adjustments", "7VgiehxNxu53KdxgLspGQY8myE6f7UokaWa4jsGcaSz"), ("account_data_direct_mapping", "CR3dVN2Yoo95Y96kLSTaziWDAQT2MNEpiWh5cqVq2pNE")] {
                    let on = svm.get_account(&Address::from_str(k).unwrap()).is_some();
                    eprintln!("[livesvm] live feature set from {p}: {n} account present = {on}");
                }
            }
            svm }
        _ => RawSvm::new(),
    }
}

struct Corpus {
    out: std::io::BufWriter<std::fs::File>,
    seen: HashMap<String, u32>,
    cap: u32,
}
static CORPUS: OnceLock<Option<Mutex<Corpus>>> = OnceLock::new();

fn corpus() -> &'static Option<Mutex<Corpus>> {
    CORPUS.get_or_init(|| {
        let p = std::env::var("SWEEP_CORPUS").ok().filter(|s| !s.is_empty())?;
        let f = std::fs::OpenOptions::new().create(true).append(true).open(p).expect("SWEEP_CORPUS");
        let cap = std::env::var("SWEEP_CAP").ok().and_then(|s| s.parse().ok()).unwrap_or(3);
        Some(Mutex::new(Corpus { out: std::io::BufWriter::new(f), seen: HashMap::new(), cap }))
    })
}

fn w32(o: &mut Vec<u8>, v: u32) { o.extend_from_slice(&v.to_le_bytes()); }
fn w64(o: &mut Vec<u8>, v: u64) { o.extend_from_slice(&v.to_le_bytes()); }

impl LiteSVM {
    pub fn new() -> Self { LiteSVM { inner: new_raw() } }

    pub fn send_transaction(&mut self, tx: impl Into<VersionedTransaction>) -> litesvm::types::TransactionResult {
        let vt: VersionedTransaction = tx.into();
        let pre = corpus().as_ref().map(|_| self.snapshot(&vt));
        let res = self.inner.send_transaction(vt);
        if let (Some(c), Some(mut rec)) = (corpus().as_ref(), pre) {
            let outcome = match &res { Ok(_) => "ok".to_string(), Err(e) => format!("{:?}", e.err) };
            let key = format!("{}|{}", rec.1, outcome);
            let mut g = c.lock().unwrap();
            let n = g.seen.entry(key).or_insert(0);
            *n += 1;
            if *n <= g.cap {
                let o = outcome.as_bytes();
                w32(&mut rec.0, o.len() as u32);
                rec.0.extend_from_slice(o);
                let mut framed = Vec::new();
                w32(&mut framed, rec.0.len() as u32);
                framed.extend_from_slice(&rec.0);
                g.out.write_all(&framed).unwrap();
                g.out.flush().unwrap(); // statics are not dropped at exit: flush per record so appended runs stay frame-aligned
            }
        }
        res
    }

    /// Returns (record bytes without outcome, dedup shape key).
    fn snapshot(&self, vt: &VersionedTransaction) -> (Vec<u8>, String) {
        use solana_message::VersionedMessage;
        let VersionedMessage::Legacy(m) = &vt.message else { panic!("sweep corpus: legacy messages only") };
        let mut o = Vec::new();
        let clock = self.inner.get_sysvar::<solana_clock::Clock>();
        w64(&mut o, clock.slot);
        w64(&mut o, clock.unix_timestamp as u64);
        w32(&mut o, m.account_keys.len() as u32);
        let mut shape = String::new();
        for k in &m.account_keys {
            o.extend_from_slice(k.as_ref());
            match self.inner.get_account(k) {
                None => { o.push(0); }
                Some(a) => {
                    o.push(1);
                    w64(&mut o, a.lamports);
                    o.extend_from_slice(a.owner.as_ref());
                    o.push(a.executable as u8);
                    w64(&mut o, a.rent_epoch);
                    if a.executable {
                        use sha2::{Digest, Sha256};
                        // LiteSVM stores programs as a loader-v3 program account pointing at a programdata account
                        // (45-byte header + ELF); identify the program by the sha256 of its ELF.
                        let elf: Vec<u8> = if a.data.len() == 36 && a.data[..4] == [2, 0, 0, 0] {
                            let pd = Address::try_from(&a.data[4..36]).unwrap();
                            self.inner.get_account(&pd).map(|p| p.data[45.min(p.data.len())..].to_vec()).unwrap_or_default()
                        } else { a.data.clone() };
                        let h = Sha256::digest(&elf);
                        w32(&mut o, 32);
                        o.extend_from_slice(&h);
                        shape.push_str(&format!("x{:02x}{:02x},", h[0], h[1]));
                    } else {
                        w32(&mut o, a.data.len() as u32);
                        o.extend_from_slice(&a.data);
                        shape.push_str(&format!("{},", a.data.len()));
                    }
                }
            }
        }
        o.extend_from_slice(&[m.header.num_required_signatures, m.header.num_readonly_signed_accounts, m.header.num_readonly_unsigned_accounts]);
        w32(&mut o, m.instructions.len() as u32);
        for ix in &m.instructions {
            o.push(ix.program_id_index);
            w32(&mut o, ix.accounts.len() as u32);
            o.extend_from_slice(&ix.accounts);
            w32(&mut o, ix.data.len() as u32);
            o.extend_from_slice(&ix.data);
            shape.push_str(&format!("|p{}op{:02x}n{}", ix.program_id_index, ix.data.first().copied().unwrap_or(255), ix.accounts.len()));
        }
        (o, shape)
    }
}
#[allow(dead_code)]
fn _unused(_: Account) {}
