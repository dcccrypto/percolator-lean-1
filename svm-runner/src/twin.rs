//! Every call that a test sends also runs on two other machines, from the same accounts and in the same slot: one with
//! the programs of `elfs/old`, one with those of `elfs/new`. Result, logs without the unit lines, return data, inner
//! calls and all accounts afterwards must agree. Around each call `TWIN` changed ones run in the same way: other data,
//! other words in the accounts, other accounts, flags and slots. Nothing of it touches the test itself.
use super::*;
use solana_transaction::versioned::VersionedTransaction;
use std::cell::RefCell;
use std::collections::BTreeMap;

#[derive(Default, Clone)]
struct Seen { calls: u64, worked: u64, old_units: u64, new_units: u64, crashed: u64, out_of_units: u64 }

struct Twin {
    old: LiteSVM,
    new: LiteSVM,
    programs: BTreeMap<Address, String>,
    seen: BTreeMap<String, Seen>,
    rng: u64,
    changed: u64,
    limit: u64,
}

thread_local! { static TWIN: RefCell<Option<Twin>> = const { RefCell::new(None) }; }

fn dir(which: &str) -> std::path::PathBuf {
    let name = if which == "old" { "OLD_ELFS" } else { "NEW_ELFS" };
    std::env::var(name).map(Into::into).unwrap_or(repo_root().join("elfs").join(which))
}

/// The ELF of a program account.
fn code(svm: &LiteSVM, key: &Address) -> Option<Vec<u8>> {
    let a = svm.get_account(key)?;
    if !a.executable || a.data.len() != 36 { return None; }
    let at = Address::new_from_array(a.data[4..36].try_into().unwrap());
    Some(svm.get_account(&at)?.data[45..].to_vec())
}

impl Drop for Twin {
    fn drop(&mut self) {
        let mut text = String::new();
        for (what, s) in &self.seen {
            text += &format!("{what} {} {} {} {} {} {}\n", s.calls, s.worked, s.old_units, s.new_units, s.crashed, s.out_of_units);
        }
        if let Ok(at) = std::env::var("TWIN_OUT") {
            use std::io::Write;
            let mut f = std::fs::OpenOptions::new().create(true).append(true).open(at).unwrap();
            f.write_all(text.as_bytes()).unwrap();
        }
    }
}

impl Twin {
    fn start() -> Twin {
        let quiet = || mainnet_svm().with_sigverify(false).with_blockhash_check(false).with_transaction_history(0);
        let seed: u64 = std::env::var("SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
        let changed = std::env::var("TWIN").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
        Twin { old: quiet(), new: quiet(), programs: BTreeMap::new(), seen: BTreeMap::new(),
            rng: (seed + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15), changed, limit: 200_000 }
    }

    fn any(&mut self, n: usize) -> usize {
        self.rng ^= self.rng << 13;
        self.rng ^= self.rng >> 7;
        self.rng ^= self.rng << 17;
        (self.rng >> 11) as usize % n.max(1)
    }

    /// The programs of this message, by the file they came from.
    fn install(&mut self, svm: &LiteSVM, msg: &Message) {
        for key in &msg.account_keys {
            if self.programs.contains_key(key) { continue; }
            let Some(elf) = code(svm, key) else { continue };
            for file in std::fs::read_dir(dir("old")).unwrap() {
                let file = file.unwrap();
                if std::fs::read(file.path()).unwrap() == elf {
                    let name = file.file_name().into_string().unwrap();
                    self.old.add_program(*key, &elf).unwrap();
                    self.new.add_program(*key, &std::fs::read(dir("new").join(&name)).unwrap()).unwrap();
                    self.programs.insert(*key, name.trim_end_matches(".so").to_string());
                }
            }
        }
    }

    /// Both machines run `msg` from these accounts.
    fn compare(&mut self, accounts: &[(Address, Account)], clock: &Clock, msg: &Message, plain: bool) {
        let mut all = [&mut self.old, &mut self.new].map(|svm| {
            svm.set_sysvar(clock);
            for (key, a) in accounts { svm.set_account(*key, a.clone()).unwrap(); }
            let tx = Transaction { signatures: vec![Default::default(); msg.header.num_required_signatures as usize],
                message: msg.clone() };
            match svm.simulate_transaction(VersionedTransaction::from(tx)) {
                Ok(done) => (None, done.meta, done.post_accounts),
                Err(no) => (Some(no.err), no.meta, vec![]),
            }
        });
        let [old, new] = &mut all;
        let Some(first) = msg.instructions.last() else { return };
        let program = self.programs.get(&msg.account_keys[first.program_id_index as usize]);
        let what = format!("{}{} {}", if plain { "" } else { "changed/" }, program.map_or("?", |p| p),
            first.data.first().copied().unwrap_or(255));
        let entry = self.seen.entry(if first.data.first().is_some_and(|op| *op > 30) { format!("{}other", if plain { "" } else { "changed/" }) + " 0" } else { what }).or_default();
        entry.calls += 1;
        entry.worked += old.0.is_none() as u64;
        entry.old_units += old.1.compute_units_consumed;
        entry.new_units += new.1.compute_units_consumed;
        // A crash costs all units too, so the units do not tell. Only a call for which the old program had too few
        // units is left out.
        let full = old.1.compute_units_consumed >= self.limit;
        if full && old.1.logs.iter().any(|l| l.contains("exceeded CUs meter") || l.contains("udget exceeded")) {
            entry.out_of_units += 1;
            return;
        }
        if full {
            entry.crashed += 1;
            if entry.crashed == 1 { eprintln!("CRASH of the old program: {:?}", old.1.logs.last()); }
        }
        for x in [&mut *old, &mut *new] {
            x.1.logs.retain(|l| !l.contains(" compute units"));
            x.2.sort_by_key(|a| a.0);
        }
        let same = old.0 == new.0 && old.1.logs == new.1.logs && old.1.return_data == new.1.return_data
            && old.1.inner_instructions == new.1.inner_instructions && old.2 == new.2;
        if !same {
            for x in [&old, &new] {
                eprintln!("{:?} {:?} {:?}", x.0, x.1.logs, x.1.return_data);
            }
            panic!("TWIN DIFFERS: {:?}", msg.instructions);
        }
    }

    fn word(&mut self, was: u64) -> u64 {
        match self.any(12) {
            0 => 0,
            1 => 1,
            2 => u64::MAX,
            3 => was.wrapping_add(1),
            4 => was.wrapping_sub(1),
            5 => was.wrapping_neg(),
            6 => was ^ (1 << self.any(64)),
            7 => was.wrapping_mul(2),
            8 => was / 2,
            9 => self.rng >> self.any(64),
            10 => was.wrapping_add(self.any(1_000_000) as u64),
            _ => was.wrapping_sub(self.any(1_000_000) as u64),
        }
    }

    fn change(&mut self, bytes: &mut Vec<u8>, from: usize) {
        if bytes.len() < from + 8 {
            if !bytes.is_empty() { let at = self.any(bytes.len()); bytes[at] = self.any(256) as u8; }
            return;
        }
        // a used word rather than an empty one
        let mut at = 0;
        for _ in 0..6 {
            at = from + self.any((bytes.len() - from) / 8) * 8;
            if bytes[at..at + 8] != [0; 8] { break; }
        }
        let was = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
        let new = if self.any(6) == 0 { was ^ (self.any(256) as u64) << (8 * self.any(8)) } else { self.word(was) };
        bytes[at..at + 8].copy_from_slice(&new.to_le_bytes());
    }

    fn all(&mut self, svm: &LiteSVM, msg: &Message) {
        self.install(svm, msg);
        let clock: Clock = svm.get_sysvar();
        let accounts: Vec<(Address, Account)> = msg.account_keys.iter()
            .filter(|k| !self.programs.contains_key(k))
            .filter_map(|k| match svm.get_account(k) {
                Some(a) if a.executable || a.owner.to_string().starts_with("Sysvar") => None,
                Some(a) => Some((*k, a)),
                None => Some((*k, Account::default())),
            }).collect();
        self.compare(&accounts, &clock, msg, true);
        let ours: Vec<usize> = (1..accounts.len()).filter(|i| self.programs.contains_key(&accounts[*i].1.owner)).collect();
        for _ in 0..self.changed {
            let (mut accounts, mut clock, mut msg) = (accounts.clone(), clock.clone(), msg.clone());
            for _ in 0..1 + self.any(2) {
                match self.any(10) {
                    0..=5 if !ours.is_empty() => {
                        let i = ours[self.any(ours.len())];
                        self.change(&mut accounts[i].1.data, 0);
                    }
                    6 | 7 => {
                        let last = msg.instructions.len() - 1;
                        let data = &mut msg.instructions[last].data;
                        let odd = data.len() % 8;
                        self.change(data, odd);
                    }
                    8 => {
                        clock.slot = clock.slot.wrapping_add(self.any(200) as u64);
                    }
                    _ => {
                        let last = msg.instructions.len() - 1;
                        let n = msg.instructions[last].accounts.len();
                        if n > 1 {
                            let (a, b) = (self.any(n), self.any(n));
                            let list = &mut msg.instructions[last].accounts;
                            match self.any(3) {
                                0 => list[a] = list[b],
                                1 => list.swap(a, b),
                                _ => { list.truncate(a); }
                            }
                        }
                    }
                }
            }
            self.compare(&accounts, &clock, &msg, false);
        }
        // what a changed call left there is gone before the next one
        for (key, _) in &accounts {
            for svm in [&mut self.old, &mut self.new] { svm.set_account(*key, Account::default()).unwrap(); }
        }
    }
}

/// `tx` is about to run on `svm`.
pub(crate) fn twin(svm: &LiteSVM, tx: &Transaction) {
    if std::env::var_os("TWIN").is_none() { return; }
    TWIN.with(|t| t.borrow_mut().get_or_insert_with(Twin::start).all(svm, &tx.message));
}
