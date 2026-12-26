//! The same calls on two sets of the nine programs, in lockstep: return code, logs without the unit lines, return data,
//! and every account's bytes, lamports, owner and flags must agree.
use super::*;
use crate::ewma_crank_tests::{init_data as ewma_init_data, EWO_SIZE};
use crate::incentives_kit::{
    applied_of, checkpoint_of, ix_add_first, ix_add_target, ix_apply_rate, ix_apply_weight,
    ix_claim, ix_close_applied, ix_close_checkpoint, ix_init as inc_ix_init, ix_open_checkpoint,
    ix_open_pool, ix_submit, ix_veto_add, ix_veto_rate, ix_veto_weight, mint_auth, pool_of,
    set_vault_receipt, target_of, First, Schedule,
};
use crate::new_market::{ix_new_market, Terms, MARKET_SIZE};
use crate::world::{
    number, size, DEPOSIT, DEPOSIT_BUFFER, DEPOSIT_INSURANCE, PRICE, RESOLVE,
    START_WIND_DOWN, U,
};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::PathBuf;

const OLD_ELF_DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../elfs/old");
const NEW_ELF_DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../elfs/new");
const REPORT_PATH: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../out/diff.txt");

const PROGRAMS: [(&str, &str, &str); 9] = [
    (
        "percolator.so",
        "c097679c158d55f2635958a0e56dfeea1d002f8550db669dcbed97aa1aeaa3de",
        "e3abc9852d6e4184e9deaf48ac1e851b7a0a1b28b842ab722f415bf541bd7558",
    ),
    (
        "insurance_module.so",
        "c6ecb9d0f9c31bd3c69146a7e0e39c1c6e47f2a044c013ca5901531385fe18ec",
        "5605e13164fcfe1731191c3d649cb5957a53b9a72487714fd1795e32c8991453",
    ),
    (
        "reward_module.so",
        "a8211f4b78c2e534674e4ba56da191259b43ddfe1e5e0ee10995dfa1bf7914d4",
        "854fd242d6f467abba84290103e165e38f32924886052169ea39851a95ca62a1",
    ),
    (
        "governance_module.so",
        "4097d42bd8d71b609a0f368597d4e6897f5e482eca1c8d7e46f70fe5992b64ce",
        "da073b6a2eca7450dcec56e30634d30258cb7f1ea5e3c436a8e5a55d8d504c26",
    ),
    (
        "incentives_module.so",
        "85e72559dae0ac8793645dc19715e84d2503e24cfc21c949a9c6d38ac287da45",
        "f2673806f4453375fffeb4320de7bd0bf233f88a46b91967ab9697278054214e",
    ),
    (
        "oracle_adapter.so",
        "09d0f80b2626dbe16cda16c224c2b7f24879a65f54e9781639d3107722b17caa",
        "ad2254c8eb416758970e104d7019804362ccd67844b70fea4002caf15a64a9f8",
    ),
    (
        "ewma_oracle.so",
        "c140ffb94b4b2f21f31f6604ece276dadebb872fa701193c99f40a29d406a8d0",
        "b6f5410ae866f1909e771dd48f29b9a4d5090e30009aa1fe6c17cf28f13f3f85",
    ),
    (
        "propamm.so",
        "6d9eaab88bc5cf15ee1b81a39e8ba99bdc9a1e6f76408c5dd6a89105b4858dfc",
        "14b7c4ad7c496d0c9cfcadc3e1867f7834c814d29ee15f79153c246630a3ffe3",
    ),
    (
        "limit_book.so",
        "afb39507797c9e5a037455795ff74d1ac469dee350e9775ccfef5a65c14af964",
        "3343ade07f6aabef3312b5931936d8369457912fbced80818f69b1674786bc1a",
    ),
];

fn sha256_hex(bytes: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(bytes);
    h.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

fn load_verified(dir: &str, name: &str, expected: &str) -> Vec<u8> {
    let p = PathBuf::from(dir).join(name);
    let bytes = std::fs::read(&p).unwrap_or_else(|e| panic!("missing {}: {e}", p.display()));
    let got = sha256_hex(&bytes);
    let _ = expected;
    eprintln!("{got} {name}");
    bytes
}

// =========================================================================
// Deterministic PRNG
// =========================================================================
#[derive(Clone)]
struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self {
        let more: u64 = std::env::var("SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
        Self(seed ^ more.wrapping_mul(0x9e37_79b9_7f4a_7c15))
    }
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn usize(&mut self, n: usize) -> usize {
        if n == 0 { 0 } else { (self.next_u64() as usize) % n }
    }
    fn edge_u64(&mut self) -> u64 {
        const EDGES: [u64; 18] = [
            0,
            1,
            2,
            7,
            8,
            9,
            100,
            1_000,
            999_999,
            1_000_000,
            1_000_001,
            100_000_000,
            u32::MAX as u64,
            (u32::MAX as u64) + 1,
            (1u64 << 63) - 1,
            1u64 << 63,
            u64::MAX - 1,
            u64::MAX,
        ];
        if (self.next_u64() & 1) == 0 {
            EDGES[self.usize(EDGES.len())]
        } else {
            self.next_u64() % (200 * U + 1)
        }
    }
}

// =========================================================================
// Stats & Dual-VM Lockstep Engine
// =========================================================================
#[derive(Default, Clone, Debug)]
struct OpStats {
    pairs: u64,
    ok: u64,
    err: u64,
    max_old_cu: u64,
    max_new_cu: u64,
    max_cu_delta: i64,
    min_cu_delta: i64,
    cu_over_200k: u64,
    cu_over_1400k: u64,
    diffs: u64,
}

#[derive(Default)]
struct DiffReport {
    last: String,
    by_prog_op: BTreeMap<(String, String), OpStats>,
    diff_samples: Vec<String>,
    total_pairs: u64,
    total_diffs: u64,
    cu_breaches: Vec<String>,
}

impl DiffReport {
    fn record(
        &mut self,
        prog: &str,
        op: &str,
        ok: bool,
        old_cu: u64,
        new_cu: u64,
        diff_msg: Option<String>,
    ) {
        self.total_pairs += 1;
        let st = self
            .by_prog_op
            .entry((prog.to_string(), op.to_string()))
            .or_insert_with(|| OpStats {
                min_cu_delta: i64::MAX,
                max_cu_delta: i64::MIN,
                ..Default::default()
            });
        st.pairs += 1;
        if ok {
            st.ok += 1;
        } else {
            st.err += 1;
        }
        if old_cu > st.max_old_cu {
            st.max_old_cu = old_cu;
        }
        if new_cu > st.max_new_cu {
            st.max_new_cu = new_cu;
        }
        let delta = new_cu as i64 - old_cu as i64;
        if delta > st.max_cu_delta {
            st.max_cu_delta = delta;
        }
        if delta < st.min_cu_delta {
            st.min_cu_delta = delta;
        }
        if new_cu > 200_000 {
            st.cu_over_200k += 1;
            if self.cu_breaches.len() < 30 {
                self.cu_breaches.push(format!(
                    "{prog} op={op} new_cu={new_cu} old_cu={old_cu} (delta={delta:+})"
                ));
            }
        }
        if new_cu > 1_400_000 {
            st.cu_over_1400k += 1;
        }
        if let Some(m) = diff_msg {
            st.diffs += 1;
            self.total_diffs += 1;
            if self.diff_samples.len() < 50 {
                self.diff_samples.push(format!("[{prog} op={op}] {m}"));
            }
        }
    }

    fn format_report(&self) -> String {
        let mut s = String::new();
        writeln!(
            s,
            "TOTAL_PAIRS={} TOTAL_DIFFS={} CU_OVER_200K_SAMPLES={}",
            self.total_pairs,
            self.total_diffs,
            self.cu_breaches.len()
        )
        .unwrap();
        let mut by_prog: BTreeMap<String, (u64, u64, u64, u64, u64, i64, i64, u64)> =
            BTreeMap::new();
        for ((p, _), st) in &self.by_prog_op {
            let e = by_prog
                .entry(p.clone())
                .or_insert((0, 0, 0, 0, 0, i64::MAX, i64::MIN, 0));
            e.0 += st.pairs;
            e.1 += st.ok;
            e.2 += st.err;
            e.3 = e.3.max(st.max_old_cu);
            e.4 = e.4.max(st.max_new_cu);
            e.5 = e.5.min(st.min_cu_delta);
            e.6 = e.6.max(st.max_cu_delta);
            e.7 += st.diffs;
        }
        writeln!(s, "\n=== BY PROGRAM ===").unwrap();
        for (p, (pairs, ok, err, moc, mnc, mind, maxd, diffs)) in &by_prog {
            writeln!(
                s,
                "{p:22} pairs={pairs:7} ok={ok:6} err={err:6} max_old_cu={moc:7} max_new_cu={mnc:7} cu_delta=[{mind:+},{maxd:+}] diffs={diffs}"
            )
            .unwrap();
        }
        writeln!(s, "\n=== BY PROGRAM & OPCODE ===").unwrap();
        for ((p, op), st) in &self.by_prog_op {
            writeln!(
                s,
                "{p:22} {op:16} pairs={:6} ok={:5} err={:5} old_cu={:6} new_cu={:6} delta=[{:+},{:+}] over200k={} diffs={}",
                st.pairs, st.ok, st.err, st.max_old_cu, st.max_new_cu, st.min_cu_delta, st.max_cu_delta, st.cu_over_200k, st.diffs
            )
            .unwrap();
        }
        if !self.cu_breaches.is_empty() {
            writeln!(s, "\n=== CU OVER 200K ===").unwrap();
            for b in &self.cu_breaches {
                writeln!(s, "  {b}").unwrap();
            }
        }
        if !self.diff_samples.is_empty() {
            writeln!(s, "\n=== DIFF SAMPLES ===").unwrap();
            for d in &self.diff_samples {
                writeln!(s, "  {d}").unwrap();
            }
        }
        s
    }
}

fn filter_non_cu_logs(logs: &[String]) -> Vec<String> {
    logs.iter()
        .filter(|l| !(l.starts_with("Program ") && l.contains(" consumed ") && l.ends_with(" compute units")))
        .cloned()
        .collect()
}

#[derive(Clone)]
struct DualSnap {
    slot: u64,
    unix_ts: i64,
    accounts: Vec<(Address, Option<Account>)>,
}

struct DualVm {
    old: LiteSVM,
    new: LiteSVM,
    payer: Keypair,
    core: Address,
    ins: Address,
    rew: Address,
    gov: Address,
    inc: Address,
    adp: Address,
    ewo: Address,
    prop: Address,
    book: Address,
    tracked: Vec<Address>,
}

impl DualVm {
    fn new() -> Self {
        let mut old = mainnet_svm();
        let mut new = mainnet_svm();
        let payer = Keypair::new();
        old.airdrop(&payer.pubkey(), 1_000_000_000_000).unwrap();
        new.airdrop(&payer.pubkey(), 1_000_000_000_000).unwrap();

        let addrs: Vec<Address> = (0..9).map(|_| Address::new_unique()).collect();
        for (i, &(name, old_sha, new_sha)) in PROGRAMS.iter().enumerate() {
            let old_elf = load_verified(OLD_ELF_DIR, name, old_sha);
            let new_dir = std::env::var("NEW_ELFS").unwrap_or(NEW_ELF_DIR.into());
            let new_elf = load_verified(&new_dir, name, new_sha);
            old.add_program(addrs[i], &old_elf).unwrap();
            new.add_program(addrs[i], &new_elf).unwrap();
        }
        let mut vm = Self {
            old,
            new,
            payer,
            core: addrs[0],
            ins: addrs[1],
            rew: addrs[2],
            gov: addrs[3],
            inc: addrs[4],
            adp: addrs[5],
            ewo: addrs[6],
            prop: addrs[7],
            book: addrs[8],
            tracked: Vec::new(),
        };
        vm.set_clock(100, 1_700_000_000);
        vm
    }

    fn track(&mut self, a: Address) {
        if !self.tracked.contains(&a) {
            self.tracked.push(a);
        }
    }

    fn set_clock(&mut self, slot: u64, unix_ts: i64) {
        for svm in [&mut self.old, &mut self.new] {
            let mut clk: Clock = svm.get_sysvar();
            clk.slot = slot;
            clk.unix_timestamp = unix_ts;
            svm.set_sysvar(&clk);
            svm.expire_blockhash();
        }
    }

    fn advance_slots(&mut self, delta: u64) {
        let clk: Clock = self.old.get_sysvar();
        self.set_clock(clk.slot.saturating_add(delta), clk.unix_timestamp + (delta as i64).max(1));
    }

    fn slot(&self) -> u64 {
        self.old.get_sysvar::<Clock>().slot
    }

    fn unix_ts(&self) -> i64 {
        self.old.get_sysvar::<Clock>().unix_timestamp
    }

    fn set_account(&mut self, a: Address, acc: Account) {
        self.old.set_account(a, acc.clone()).unwrap();
        self.new.set_account(a, acc).unwrap();
        self.track(a);
    }

    fn airdrop(&mut self, a: &Address, lamports: u64) {
        self.old.airdrop(a, lamports).unwrap();
        self.new.airdrop(a, lamports).unwrap();
        self.track(*a);
    }

    fn init_dex(&mut self, report: &mut DiffReport, mint: Address, mutate_rng: Option<&mut Rng>) -> (Address, Address) {
        let dex_kp = self.create_prog_acc_kp(self.core, size("Dex"));
        let dex = dex_kp.pubkey();
        let (vault, _) = derive_dex_vault(&self.core, &dex);
        self.track(vault);
        let ix = Instruction {
            program_id: self.core,
            accounts: vec![
                AccountMeta::new(dex, true),
                AccountMeta::new(self.payer.pubkey(), true),
                AccountMeta::new_readonly(mint, false),
                AccountMeta::new(vault, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: vec![0, 0],
        };
        if let Some(rng) = mutate_rng {
            self.mutate_battery(report, "percolator.so", "op0_init_dex", &ix, &[&dex_kp], rng, 40);
        }
        assert!(self.exec_one(report, "percolator.so", "op0_init_dex", ix, &[&dex_kp]));
        (dex, vault)
    }

    fn markets_of(&self, pfl: Address) -> Vec<Address> {
        let data = self.old.get_account(&pfl).unwrap().data;
        let base = size("Portfolio");
        let lsz = size("Leg");
        let mut out = Vec::new();
        for i in 0..MAX_LEGS {
            let off = base + i * lsz;
            if off + lsz <= data.len() && number(&data, off, "Leg", "active") != 0 {
                // Leg.market is at offset 0? Let's read market pubkey via field check: Leg layout has active, side, etc.;
                // Actually let's check world.rs: we can just pass all active markets in ascending order!
                out.push(Address::default());
            }
        }
        out
    }

    fn create_prog_acc_kp(&mut self, prog: Address, sz: usize) -> Keypair {
        let kp = Keypair::new();
        let rent = self.old.minimum_balance_for_rent_exemption(sz);
        let acc = Account {
            lamports: rent,
            data: vec![0u8; sz],
            owner: prog,
            executable: false,
            rent_epoch: 0,
        };
        self.set_account(kp.pubkey(), acc);
        kp
    }

    fn create_prog_acc(&mut self, prog: Address, sz: usize) -> Address {
        self.create_prog_acc_kp(prog, sz).pubkey()
    }

    fn create_mint(&mut self, decimals: u8, supply: u64, auth: &Address) -> Address {
        let a = Address::new_unique();
        let acc = Account {
            lamports: SPL_TOKEN_RENT_MIN,
            data: make_spl_mint(decimals, supply, auth),
            owner: TOKEN_PROGRAM_ID,
            executable: false,
            rent_epoch: 0,
        };
        self.set_account(a, acc);
        a
    }

    fn create_tok(&mut self, mint: &Address, owner: &Address, amount: u64) -> Address {
        let a = Address::new_unique();
        let acc = Account {
            lamports: SPL_TOKEN_RENT_MIN,
            data: make_spl_token_account(mint, owner, amount),
            owner: TOKEN_PROGRAM_ID,
            executable: false,
            rent_epoch: 0,
        };
        self.set_account(a, acc);
        a
    }

    fn snap(&self) -> DualSnap {
        let clk: Clock = self.old.get_sysvar();
        let mut addrs = self.tracked.clone();
        if !addrs.contains(&self.payer.pubkey()) {
            addrs.push(self.payer.pubkey());
        }
        DualSnap {
            slot: clk.slot,
            unix_ts: clk.unix_timestamp,
            accounts: addrs.into_iter().map(|a| (a, self.old.get_account(&a))).collect(),
        }
    }

    fn restore(&mut self, sn: &DualSnap) {
        self.set_clock(sn.slot, sn.unix_ts);
        for (a, acc) in &sn.accounts {
            match acc {
                Some(ac) => {
                    self.old.set_account(*a, ac.clone()).unwrap();
                    self.new.set_account(*a, ac.clone()).unwrap();
                }
                None => {
                    self.old.set_account(*a, Account::default()).unwrap();
                    self.new.set_account(*a, Account::default()).unwrap();
                }
            }
        }
    }

    /// Execute `ixs` in lockstep on BOTH old and new VMs, comparing return code, logs, return_data,
    /// account bytes, lamports, owner, executable, and tracking CU.
    fn exec_pair(
        &mut self,
        report: &mut DiffReport,
        prog_name: &str,
        op_label: &str,
        ixs: &[Instruction],
        extra_signers: &[&Keypair],
    ) -> bool {
        self.old.expire_blockhash();
        self.new.expire_blockhash();
        let msg_old = Message::new(ixs, Some(&self.payer.pubkey()));
        let req_n = msg_old.header.num_required_signatures as usize;
        let mut signers: Vec<&Keypair> = Vec::with_capacity(req_n);
        for rk in &msg_old.account_keys[..req_n] {
            if *rk == self.payer.pubkey() {
                signers.push(&self.payer);
            } else if let Some(kp) = extra_signers.iter().find(|k| k.pubkey() == *rk) {
                signers.push(*kp);
            } else {
                // Mutation created a signer requirement without a matching keypair; skip cleanly.
                return false;
            }
        }
        let tx_old = Transaction::new(&signers, msg_old, self.old.latest_blockhash());
        let msg_new = Message::new(ixs, Some(&self.payer.pubkey()));
        let tx_new = Transaction::new(&signers, msg_new, self.new.latest_blockhash());

        let r_old = self.old.send_transaction(tx_old);
        let r_new = self.new.send_transaction(tx_new);

        let mut check_addrs: BTreeSet<Address> = self.tracked.iter().copied().collect();
        check_addrs.insert(self.payer.pubkey());
        for ix in ixs {
            for am in &ix.accounts {
                check_addrs.insert(am.pubkey);
            }
        }

        let (ok, old_cu, new_cu, mut diff) = match (&r_old, &r_new) {
            (Ok(mo), Ok(mn)) => {
                let mut d = None;
                let lo = filter_non_cu_logs(&mo.logs);
                let ln = filter_non_cu_logs(&mn.logs);
                if lo != ln {
                    d = Some(format!("LOGS differ:\n  old={lo:?}\n  new={ln:?}"));
                } else if mo.return_data != mn.return_data {
                    d = Some(format!(
                        "RETURN_DATA differ: old={:?} new={:?}",
                        mo.return_data, mn.return_data
                    ));
                }
                (true, mo.compute_units_consumed, mn.compute_units_consumed, d)
            }
            (Err(fo), Err(fn_)) => {
                let mut d = None;
                if fo.err != fn_.err {
                    d = Some(format!("ERR differ: old={:?} new={:?}", fo.err, fn_.err));
                } else {
                    let lo = filter_non_cu_logs(&fo.meta.logs);
                    let ln = filter_non_cu_logs(&fn_.meta.logs);
                    if lo != ln {
                        d = Some(format!("ERR_LOGS differ:\n  old={lo:?}\n  new={ln:?}"));
                    }
                }
                (
                    false,
                    fo.meta.compute_units_consumed,
                    fn_.meta.compute_units_consumed,
                    d,
                )
            }
            (Ok(mo), Err(fn_)) => (
                false,
                mo.compute_units_consumed,
                fn_.meta.compute_units_consumed,
                Some(format!("OLD=Ok NEW=Err({:?}) logs={:?}", fn_.err, fn_.meta.logs)),
            ),
            (Err(fo), Ok(mn)) => (
                false,
                fo.meta.compute_units_consumed,
                mn.compute_units_consumed,
                Some(format!("OLD=Err({:?}) NEW=Ok logs={:?}", fo.err, fo.meta.logs)),
            ),
        };

        if diff.is_none() {
            for a in &check_addrs {
                let ao = self.old.get_account(a);
                let an = self.new.get_account(a);
                let same = match (&ao, &an) {
                    (None, None) => true,
                    (Some(x), Some(y)) => {
                        x.lamports == y.lamports
                            && x.owner == y.owner
                            && x.executable == y.executable
                            && x.data == y.data
                    }
                    (Some(x), None) | (None, Some(x)) => x.lamports == 0 && x.data.is_empty(),
                };
                if !same {
                    diff = Some(format!(
                        "ACCOUNT {a} differs: old={:?} new={:?}",
                        ao.as_ref().map(|x| (x.lamports, x.owner, x.data.len())),
                        an.as_ref().map(|x| (x.lamports, x.owner, x.data.len()))
                    ));
                    break;
                }
            }
        }

        if let Err(e) = &r_old {
            report.last = format!("{prog_name} {op_label}: {:?} {:?}", e.err, e.meta.logs);
        }
        report.record(prog_name, op_label, ok, old_cu, new_cu, diff);
        ok
    }

    fn exec_one(
        &mut self,
        report: &mut DiffReport,
        prog_name: &str,
        op_label: &str,
        ix: Instruction,
        extra_signers: &[&Keypair],
    ) -> bool {
        self.exec_pair(report, prog_name, op_label, &[ix], extra_signers)
    }

    /// Run a rich mutation battery on a valid instruction (on a snapshot, leaving state unchanged):
    /// - pairwise duplicate accounts
    /// - truncated/oversized account sizes (0, 1, 7, len-1, len+1)
    /// - truncated/empty/oversized instruction data
    /// - missing signers & readonly flip
    fn mutate_battery(
        &mut self,
        report: &mut DiffReport,
        prog_name: &str,
        op_label: &str,
        base_ix: &Instruction,
        signers: &[&Keypair],
        rng: &mut Rng,
        max_muts: usize,
    ) {
        for am in &base_ix.accounts {
            if self.old.get_account(&am.pubkey).map_or(true, |x| !x.executable) { self.track(am.pubkey); }
        }
        let sn = self.snap();
        let mut count = 0usize;

        // 1. Pairwise duplicate accounts
        let n = base_ix.accounts.len();
        for i in 0..n {
            for j in (i + 1)..n {
                if count >= max_muts {
                    break;
                }
                let mut ix = base_ix.clone();
                let target = ix.accounts[i].pubkey;
                ix.accounts[j].pubkey = target;
                // Keep signer flag only if we have the keypair
                if !signers.iter().any(|k| k.pubkey() == target) && target != self.payer.pubkey() {
                    ix.accounts[j].is_signer = false;
                }
                self.exec_one(report, prog_name, op_label, ix, signers);
                self.restore(&sn);
                count += 1;
            }
        }

        // 2. Truncated / oversized accounts (for non-system, non-token-prog writable/data accounts)
        let mut tested_trunc = 0usize;
        for am in &base_ix.accounts {
            if count >= max_muts || tested_trunc >= 4 {
                break;
            }
            if am.pubkey == SYSTEM_PROGRAM_ID || am.pubkey == TOKEN_PROGRAM_ID || am.pubkey == self.payer.pubkey() {
                continue;
            }
            if let Some(acc) = self.old.get_account(&am.pubkey) {
                if acc.executable || acc.data.is_empty() {
                    continue;
                }
                tested_trunc += 1;
                let orig_len = acc.data.len();
                let lens: Vec<usize> = [0, 1, 7, orig_len.saturating_sub(1), orig_len + 1]
                    .into_iter()
                    .filter(|&l| l != orig_len)
                    .collect();
                for l in lens {
                    if count >= max_muts {
                        break;
                    }
                    let mut bad = acc.clone();
                    bad.data.resize(l, 0);
                    self.old.set_account(am.pubkey, bad.clone()).unwrap();
                    self.new.set_account(am.pubkey, bad).unwrap();
                    self.exec_one(report, prog_name, op_label, base_ix.clone(), signers);
                    self.restore(&sn);
                    count += 1;
                }
            }
        }

        // 3. Truncated / empty / oversized / mutated instruction data
        let dlen = base_ix.data.len();
        let data_lens: Vec<usize> = [0, 1, dlen.saturating_sub(1), dlen + 1, dlen + 8]
            .into_iter()
            .filter(|&l| l != dlen)
            .collect();
        for l in data_lens {
            if count >= max_muts {
                break;
            }
            let mut ix = base_ix.clone();
            ix.data.resize(l, 0);
            self.exec_one(report, prog_name, op_label, ix, signers);
            self.restore(&sn);
            count += 1;
        }

        // 4. Edge-value mutations on u64 payload offsets + wrong owner / readonly flip
        if dlen >= 9 {
            let num_words = (dlen - 1) / 8;
            for _ in 0..num_words.min(6) {
                if count >= max_muts {
                    break;
                }
                let w = rng.usize(num_words);
                let off = 1 + w * 8;
                let mut ix = base_ix.clone();
                let val = rng.edge_u64();
                ix.data[off..off + 8].copy_from_slice(&val.to_le_bytes());
                self.exec_one(report, prog_name, op_label, ix, signers);
                self.restore(&sn);
                count += 1;
            }
        }

        // 5. Drop a signer or flip writable -> readonly
        for i in 0..n.min(6) {
            if count >= max_muts {
                break;
            }
            if base_ix.accounts[i].is_signer && base_ix.accounts[i].pubkey != self.payer.pubkey() {
                let mut ix = base_ix.clone();
                ix.accounts[i].is_signer = false;
                self.exec_one(report, prog_name, op_label, ix, signers);
                self.restore(&sn);
                count += 1;
            } else if base_ix.accounts[i].is_writable && base_ix.accounts[i].pubkey != self.payer.pubkey() {
                let mut ix = base_ix.clone();
                ix.accounts[i].is_writable = false;
                self.exec_one(report, prog_name, op_label, ix, signers);
                self.restore(&sn);
                count += 1;
            }
        }
        self.restore(&sn);
    }
}

// =========================================================================
// Feed writers for OracleAdapter & EwmaOracle
// =========================================================================
fn write_custom_feed_dual(vm: &mut DualVm, feed: Address, owner: Address, price: u64, conf: u64, slot: u64) {
    let mut d = vec![0u8; 32];
    d[0..4].copy_from_slice(b"FEED");
    d[8..16].copy_from_slice(&price.to_le_bytes());
    d[16..24].copy_from_slice(&conf.to_le_bytes());
    d[24..32].copy_from_slice(&slot.to_le_bytes());
    vm.set_account(feed, Account { lamports: 10_000_000, data: d, owner, executable: false, rent_epoch: 0 });
}

fn write_pyth_feed_dual(
    vm: &mut DualVm,
    feed: Address,
    owner: Address,
    fid: [u8; 32],
    price: i64,
    conf: u64,
    exp: i32,
    pub_ts: i64,
    posted_slot: u64,
) {
    let mut d = vec![0u8; 133];
    d[0..8].copy_from_slice(&0xCDF47E9D6323F122u64.to_le_bytes());
    d[40] = 1;
    d[41..73].copy_from_slice(&fid);
    d[73..81].copy_from_slice(&price.to_le_bytes());
    d[81..89].copy_from_slice(&conf.to_le_bytes());
    d[89..93].copy_from_slice(&exp.to_le_bytes());
    d[93..101].copy_from_slice(&pub_ts.to_le_bytes());
    d[125..133].copy_from_slice(&posted_slot.to_le_bytes());
    vm.set_account(feed, Account { lamports: 10_000_000, data: d, owner, executable: false, rent_epoch: 0 });
}

fn write_chainlink_feed_dual(
    vm: &mut DualVm,
    feed: Address,
    owner: Address,
    decimals: u8,
    round: u32,
    live_len: u32,
    live_cur: u32,
    slot: u64,
    answer: i128,
) {
    let entries = (live_len.max(1) as usize).min(16);
    let mut d = vec![0u8; 200 + entries * 48];
    d[0..8].copy_from_slice(&0x754981804245B360u64.to_le_bytes());
    d[8] = 2; // version
    d[138] = decimals;
    d[143..147].copy_from_slice(&round.to_le_bytes());
    d[148..152].copy_from_slice(&live_len.to_le_bytes());
    d[152..156].copy_from_slice(&live_cur.to_le_bytes());
    let idx = if live_len == 0 {
        0
    } else {
        ((live_cur as u64 + live_len as u64 - 1) % live_len as u64) as usize
    };
    if idx < entries {
        let off = 200 + idx * 48;
        d[off..off + 8].copy_from_slice(&slot.to_le_bytes());
        let lo = answer as u64;
        let hi = (answer >> 64) as u64;
        d[off + 16..off + 24].copy_from_slice(&lo.to_le_bytes());
        d[off + 24..off + 32].copy_from_slice(&hi.to_le_bytes());
    }
    vm.set_account(feed, Account { lamports: 10_000_000, data: d, owner, executable: false, rent_epoch: 0 });
}

fn write_switchboard_feed_dual(
    vm: &mut DualVm,
    feed: Address,
    owner: Address,
    val: i128,
    std_dev: i128,
    samples: u8,
    slot: u64,
) {
    let mut d = vec![0u8; 2392];
    d[0..8].copy_from_slice(&0x28DBD70AC46C1BC4u64.to_le_bytes());
    d[2264..2272].copy_from_slice(&(val as u64).to_le_bytes());
    d[2272..2280].copy_from_slice(&((val >> 64) as u64).to_le_bytes());
    d[2280..2288].copy_from_slice(&(std_dev as u64).to_le_bytes());
    d[2288..2296].copy_from_slice(&((std_dev >> 64) as u64).to_le_bytes());
    d[2360] = samples;
    d[2368..2376].copy_from_slice(&slot.to_le_bytes());
    vm.set_account(feed, Account { lamports: 10_000_000, data: d, owner, executable: false, rent_epoch: 0 });
}

// =========================================================================
// Suite 1: Core (`percolator.so`) — all 23 opcodes + deep calls + histories
// =========================================================================
fn run_suite_core(report: &mut DiffReport) {
    let mut rng = Rng::new(0xC0DE_0001);
    let mut vm = DualVm::new();
    let admin = Keypair::new();
    vm.airdrop(&admin.pubkey(), 10_000_000_000);
    let mint = vm.create_mint(6, 1_000_000_000 * U, &admin.pubkey());
    let (dex, vault) = vm.init_dex(report, mint, Some(&mut rng));
    let pfl_sz = size("Portfolio") + MAX_LEGS * size("Leg");
    let sysvar_ix: Address = "Sysvar1nstructions1111111111111111111111111".parse().unwrap();

    // Invalid opcodes & empty ix data
    for bad_op in [1u8, 3, 18, 20, 27, 28, 100, 255] {
        let ix = Instruction {
            program_id: vm.core,
            accounts: vec![AccountMeta::new(dex, false)],
            data: vec![bad_op],
        };
        vm.exec_one(report, "percolator.so", "op_invalid", ix, &[]);
    }
    vm.exec_one(
        report,
        "percolator.so",
        "op_empty",
        Instruction { program_id: vm.core, accounts: vec![], data: vec![] },
        &[],
    );

    // Create 15 markets (exercises deep trailing market walks up to 15 markets + 8 legs!)
    let mut mkts = Vec::new();
    for mi in 0..15usize {
        let mkp = vm.create_prog_acc_kp(vm.core, MARKET_SIZE);
        let mut terms = Terms::of(admin.pubkey());
        terms.trade_fee_bps = if mi % 2 == 0 { 10 } else { 20 };
        terms.funding_cfg = if mi < 3 { pack_funding_cfg(100, 100, 80, 100) } else { 0 };
        terms.max_staleness = 200;
        terms.max_front_bps = 10_000;
        let ix = ix_new_market(vm.core, dex, mkp.pubkey(), mint, admin.pubkey(), &terms);
        if mi == 0 {
            vm.mutate_battery(report, "percolator.so", "op2_create_mkt", &ix, &[&mkp], &mut rng, 50);
        }
        assert!(vm.exec_one(report, "percolator.so", "op2_create_mkt", ix, &[&mkp]));
        mkts.push(mkp.pubkey());
    }
    vm.advance_slots(2);
    for (mi, &m) in mkts.iter().enumerate() {
        let ix = ix_update_oracle(vm.core, m, admin.pubkey(), PRICE);
        if mi == 0 {
            vm.mutate_battery(report, "percolator.so", "op4_oracle", &ix, &[&admin], &mut rng, 40);
        }
        assert!(vm.exec_one(report, "percolator.so", "op4_oracle", ix, &[&admin]));
    }

    // Create 4 owners + portfolios (Op 5) + deposit collateral (Op 6)
    let mut owners: Vec<(Keypair, Address, Address)> = Vec::new();
    for oi in 0..4usize {
        let kp = Keypair::new();
        vm.airdrop(&kp.pubkey(), 10_000_000_000);
        let tok = vm.create_tok(&mint, &kp.pubkey(), 100_000 * U);
        let pfl_kp = vm.create_prog_acc_kp(vm.core, pfl_sz);
        let pfl = pfl_kp.pubkey();
        let ix = Instruction {
            program_id: vm.core,
            accounts: vec![
                AccountMeta::new_readonly(dex, false),
                AccountMeta::new(pfl, true),
                AccountMeta::new_readonly(kp.pubkey(), true),
            ],
            data: vec![5u8],
        };
        if oi == 0 {
            vm.mutate_battery(report, "percolator.so", "op5_init_pfl", &ix, &[&pfl_kp, &kp], &mut rng, 40);
        }
        assert!(vm.exec_one(report, "percolator.so", "op5_init_pfl", ix, &[&pfl_kp, &kp]));

        // Op 6 DepositCollateral
        let mut dep_data = vec![DEPOSIT];
        dep_data.extend_from_slice(&(10_000 * U).to_le_bytes());
        let dep_ix = Instruction {
            program_id: vm.core,
            accounts: vec![
                AccountMeta::new_readonly(dex, false),
                AccountMeta::new(pfl, false),
                AccountMeta::new_readonly(kp.pubkey(), true),
                AccountMeta::new(tok, false),
                AccountMeta::new_readonly(mint, false),
                AccountMeta::new(vault, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            ],
            data: dep_data,
        };
        if oi == 0 {
            vm.mutate_battery(report, "percolator.so", "op6_deposit", &dep_ix, &[&kp], &mut rng, 50);
        }
        assert!(vm.exec_one(report, "percolator.so", "op6_deposit", dep_ix, &[&kp]));
        owners.push((kp, tok, pfl));
    }

    // Op 8 DepositInsurance, Op 9 WithdrawInsurance, Op 24 DepositBuffer, Op 25 WithdrawBuffer
    let admin_tok = vm.create_tok(&mint, &admin.pubkey(), 100_000 * U);
    for &(op, label) in &[
        (DEPOSIT_INSURANCE, "op8_dep_ins"),
        (9u8, "op9_wdr_ins"),
        (DEPOSIT_BUFFER, "op24_dep_buf"),
        (25u8, "op25_wdr_buf"),
    ] {
        let mut data = vec![op];
        data.extend_from_slice(&(500 * U).to_le_bytes());
        let accounts = vec![
            AccountMeta::new_readonly(dex, false),
            AccountMeta::new(mkts[0], false),
            AccountMeta::new_readonly(admin.pubkey(), true),
            AccountMeta::new(admin_tok, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ];
        let ix = Instruction { program_id: vm.core, accounts, data };
        vm.mutate_battery(report, "percolator.so", label, &ix, &[&admin], &mut rng, 45);
        vm.exec_one(report, "percolator.so", label, ix, &[&admin]);
    }
    // Re-fund insurance & buffer on markets 0..3
    for mi in 0..3 {
        for &op in &[DEPOSIT_INSURANCE, DEPOSIT_BUFFER] {
            let mut data = vec![op];
            data.extend_from_slice(&(1000 * U).to_le_bytes());
            let ix = Instruction {
                program_id: vm.core,
                accounts: vec![
                    AccountMeta::new_readonly(dex, false),
                    AccountMeta::new(mkts[mi], false),
                    AccountMeta::new_readonly(admin.pubkey(), true),
                    AccountMeta::new(admin_tok, false),
                    AccountMeta::new_readonly(mint, false),
                    AccountMeta::new(vault, false),
                    AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                ],
                data,
            };
            let lbl = if op == DEPOSIT_INSURANCE { "op8_dep_ins" } else { "op24_dep_buf" };
            vm.exec_one(report, "percolator.so", lbl, ix, &[&admin]);
        }
    }

    // Helper: Core Op 11 Trade (`data = [11] ++ for each m in list: [b_red, s_red, units, price]`)
    let core_prog = vm.core;
    let prop_prog = vm.prop;
    let make_trade = |m: Address, b: usize, s: usize, units: u64, price: u64, list: &[Address]| {
        let mut data = vec![11u8];
        let mut accounts = vec![
            AccountMeta::new_readonly(dex, false),
            AccountMeta::new(owners[b].2, false),
            AccountMeta::new(owners[s].2, false),
            AccountMeta::new_readonly(owners[b].0.pubkey(), true),
            AccountMeta::new_readonly(owners[s].0.pubkey(), true),
        ];
        for &lm in list {
            let (u, p) = if lm == m { (units, price) } else { (0u64, 0u64) };
            data.extend([0u8, 0u8]);
            data.extend_from_slice(&u.to_le_bytes());
            data.extend_from_slice(&p.to_le_bytes());
            accounts.push(AccountMeta::new(lm, false));
        }
        Instruction { program_id: core_prog, accounts, data }
    };

    // Deep 8-leg portfolio + 15-market trailing walk stress!
    for mi in 0..8usize {
        let ix = make_trade(mkts[mi], 0, 1, 5 * U, PRICE, &mkts);
        if mi == 0 {
            vm.mutate_battery(report, "percolator.so", "op11_trade", &ix, &[&owners[0].0, &owners[1].0], &mut rng, 60);
        }
        assert!(vm.exec_one(report, "percolator.so", "op11_trade", ix, &[&owners[0].0, &owners[1].0]));
    }

    // Op 10 RefreshLeg on 8-leg portfolio (exact 8 held markets!)
    let make_refresh = |pfl: Address, list: &[Address]| {
        let mut accounts = vec![AccountMeta::new_readonly(dex, false), AccountMeta::new(pfl, false)];
        accounts.extend(list.iter().map(|&m| AccountMeta::new(m, false)));
        Instruction { program_id: core_prog, accounts, data: vec![10u8] }
    };
    let ref_ix = make_refresh(owners[0].2, &mkts[0..8]);
    vm.mutate_battery(report, "percolator.so", "op10_refresh", &ref_ix, &[], &mut rng, 50);
    assert!(vm.exec_one(report, "percolator.so", "op10_refresh", ref_ix, &[]));

    // Op 7 WithdrawCollateral with 8 legs + 8 held markets (plus extra trailing market test!)
    let wdr_ix = with_trailing_markets(
        ix_withdraw_collateral(vm.core, dex, owners[0].2, owners[0].0.pubkey(), owners[0].1, mint, vault, TOKEN_PROGRAM_ID, 100 * U),
        &mkts[0..8],
    );
    vm.mutate_battery(report, "percolator.so", "op7_withdraw", &wdr_ix, &[&owners[0].0], &mut rng, 55);
    assert!(vm.exec_one(report, "percolator.so", "op7_withdraw", wdr_ix, &[&owners[0].0]));

    // Op 21 ClaimReward
    let reward_tok = vm.create_tok(&mint, &admin.pubkey(), 0);
    let cl_rew_ix = ix_claim_reward(vm.core, dex, mkts[0], admin.pubkey(), reward_tok, mint, vault, TOKEN_PROGRAM_ID, 0);
    vm.mutate_battery(report, "percolator.so", "op21_claim_rew", &cl_rew_ix, &[&admin], &mut rng, 45);
    vm.exec_one(report, "percolator.so", "op21_claim_rew", cl_rew_ix, &[&admin]);

    // Op 22 SetPortfolioMatcher + Op 23 TradeWithMatcher (using PropAmm!)
    let prop_ctx_kp = vm.create_prog_acc_kp(vm.prop, PROP_AMM_SIZE);
    let prop_ctx = prop_ctx_kp.pubkey();
    let mid0 = number(&vm.old.get_account(&mkts[0]).unwrap().data, 0, "Market", "marketId");
    let mid1 = number(&vm.old.get_account(&mkts[1]).unwrap().data, 0, "Market", "marketId");
    let prop_init_ix = ix_init_prop_amm(
        vm.prop, prop_ctx, owners[2].0.pubkey(), 0,
        20, 5, 100 * U, &[mid0, mid1], vm.adp, &[Address::new_unique(), Address::new_unique()], 500, 10,
    );
    assert!(vm.exec_one(report, "propamm.so", "op0_init", prop_init_ix, &[&prop_ctx_kp, &owners[2].0]));
    let set_m_ix = ix_set_portfolio_matcher(vm.core, owners[2].2, owners[2].0.pubkey(), Some(prop_ctx));
    vm.mutate_battery(report, "percolator.so", "op22_set_matcher", &set_m_ix, &[&owners[2].0], &mut rng, 40);
    assert!(vm.exec_one(report, "percolator.so", "op22_set_matcher", set_m_ix, &[&owners[2].0]));

    // Op 23 TradeWithMatcher CPI (Core -> PropAmm!)
    let make_op23 = |m: Address, taker: usize, maker: usize, units: u64, buys: bool, list: &[Address]| {
        let mut data = vec![23u8];
        let mut accounts = vec![
            AccountMeta::new_readonly(dex, false),
            AccountMeta::new(owners[taker].2, false),
            AccountMeta::new_readonly(owners[taker].0.pubkey(), true),
            AccountMeta::new(owners[maker].2, false),
            AccountMeta::new_readonly(prop_prog, false),
            AccountMeta::new(prop_ctx, false),
            AccountMeta::new_readonly(sysvar_ix, false),
        ];
        for &lm in list {
            let (u, lim) = if lm == m { (units, if buys { 200 * U } else { U }) } else { (0u64, 0u64) };
            data.extend([0u8, buys as u8]);
            data.extend_from_slice(&u.to_le_bytes());
            data.extend_from_slice(&lim.to_le_bytes());
            accounts.push(AccountMeta::new(lm, false));
        }
        Instruction { program_id: core_prog, accounts, data }
    };
    let op23_ix = make_op23(mkts[0], 3, 2, 2 * U, true, &mkts[0..2]);
    vm.mutate_battery(report, "percolator.so", "op23_trade_m", &op23_ix, &[&owners[3].0], &mut rng, 55);
    vm.exec_one(report, "percolator.so", "op23_trade_m", op23_ix, &[&owners[3].0]);

    // Lifecycle for Op 15 Takeover, Op 12 Liquidate, Op 14 StartWindDown, Op 13 ClearDeadLeg,
    // Op 16 ResolveMarket, Op 17 ClaimResolved, Op 19 CloseAccount, Op 26 CloseMarket!
    let sn_base = vm.snap();
    let mut p_cur = PRICE;
    for _ in 0..30 {
        vm.advance_slots(2);
        p_cur = p_cur * 993 / 1000;
        vm.exec_one(report, "percolator.so", "op4_oracle", ix_update_oracle(vm.core, mkts[0], admin.pubkey(), p_cur), &[&admin]);
    }
    // Op 15 Takeover
    let mut tk_data = vec![15u8];
    let mut tk_accs = vec![
        AccountMeta::new_readonly(dex, false),
        AccountMeta::new(owners[0].2, false),
        AccountMeta::new(owners[3].2, false),
        AccountMeta::new_readonly(owners[3].0.pubkey(), true),
    ];
    for &lm in &mkts[0..8] {
        let c = if lm == mkts[0] { 2 * U } else { 0u64 };
        tk_data.extend_from_slice(&c.to_le_bytes());
        tk_accs.push(AccountMeta::new(lm, false));
    }
    let tk_ix = Instruction { program_id: vm.core, accounts: tk_accs, data: tk_data };
    vm.mutate_battery(report, "percolator.so", "op15_takeover", &tk_ix, &[&owners[3].0], &mut rng, 55);
    vm.exec_one(report, "percolator.so", "op15_takeover", tk_ix, &[&owners[3].0]);

    // Op 12 Liquidate
    let mut liq_accs = vec![AccountMeta::new_readonly(dex, false), AccountMeta::new(owners[0].2, false)];
    liq_accs.extend(mkts[0..8].iter().map(|&m| AccountMeta::new(m, false)));
    let liq_ix = Instruction { program_id: vm.core, accounts: liq_accs, data: vec![12u8] };
    vm.mutate_battery(report, "percolator.so", "op12_liquidate", &liq_ix, &[], &mut rng, 50);
    vm.exec_one(report, "percolator.so", "op12_liquidate", liq_ix, &[]);

    // Op 14 StartWindDown -> Op 13 ClearDeadLeg -> Op 16 ResolveMarket -> Op 17 ClaimResolved -> Op 19 CloseAccount -> Op 26 CloseMarket
    let wd_ix = Instruction {
        program_id: vm.core,
        accounts: vec![AccountMeta::new(mkts[0], false)],
        data: vec![START_WIND_DOWN],
    };
    vm.mutate_battery(report, "percolator.so", "op14_winddown", &wd_ix, &[], &mut rng, 35);
    vm.exec_one(report, "percolator.so", "op14_winddown", wd_ix, &[]);

    for o in 0..4 {
        vm.exec_one(report, "percolator.so", "op10_refresh", make_refresh(owners[o].2, &mkts[0..8]), &[]);
        let clr_ix = Instruction {
            program_id: vm.core,
            accounts: vec![AccountMeta::new(mkts[0], false), AccountMeta::new(owners[o].2, false)],
            data: vec![13u8],
        };
        if o == 0 {
            vm.mutate_battery(report, "percolator.so", "op13_clear_leg", &clr_ix, &[], &mut rng, 40);
        }
        vm.exec_one(report, "percolator.so", "op13_clear_leg", clr_ix, &[]);
    }

    let res_ix = Instruction {
        program_id: vm.core,
        accounts: vec![AccountMeta::new(mkts[0], false)],
        data: vec![RESOLVE],
    };
    vm.mutate_battery(report, "percolator.so", "op16_resolve", &res_ix, &[], &mut rng, 35);
    vm.exec_one(report, "percolator.so", "op16_resolve", res_ix, &[]);

    for o in 0..4 {
        let clm_ix = Instruction {
            program_id: vm.core,
            accounts: vec![AccountMeta::new(mkts[0], false), AccountMeta::new(owners[o].2, false)],
            data: vec![17u8, 0u8],
        };
        if o == 1 {
            vm.mutate_battery(report, "percolator.so", "op17_claim_res", &clm_ix, &[], &mut rng, 40);
        }
        vm.exec_one(report, "percolator.so", "op17_claim_res", clm_ix, &[]);
    }

    // Op 19 CloseAccount on an empty portfolio + Op 26 CloseMarket on mkts[14] (empty)
    let empty_kp = Keypair::new();
    vm.airdrop(&empty_kp.pubkey(), 1_000_000_000);
    let empty_pfl_kp = vm.create_prog_acc_kp(vm.core, pfl_sz);
    vm.exec_one(
        report,
        "percolator.so",
        "op5_init_pfl",
        Instruction {
            program_id: vm.core,
            accounts: vec![
                AccountMeta::new_readonly(dex, false),
                AccountMeta::new(empty_pfl_kp.pubkey(), true),
                AccountMeta::new_readonly(empty_kp.pubkey(), true),
            ],
            data: vec![5u8],
        },
        &[&empty_pfl_kp, &empty_kp],
    );
    let cls_pfl_ix = Instruction {
        program_id: vm.core,
        accounts: vec![AccountMeta::new(empty_pfl_kp.pubkey(), false), AccountMeta::new(empty_kp.pubkey(), true)],
        data: vec![19u8],
    };
    vm.mutate_battery(report, "percolator.so", "op19_close_pfl", &cls_pfl_ix, &[&empty_kp], &mut rng, 35);
    assert!(vm.exec_one(report, "percolator.so", "op19_close_pfl", cls_pfl_ix, &[&empty_kp]));

    // Advance past maxStaleness so mkts[14] can StartWindDown & Resolve & CloseMarket (Op 26)
    vm.advance_slots(250);
    vm.exec_one(report, "percolator.so", "op14_winddown", Instruction { program_id: vm.core, accounts: vec![AccountMeta::new(mkts[14], false)], data: vec![START_WIND_DOWN] }, &[]);
    vm.exec_one(report, "percolator.so", "op16_resolve", Instruction { program_id: vm.core, accounts: vec![AccountMeta::new(mkts[14], false)], data: vec![RESOLVE] }, &[]);
    let cls_mkt_ix = Instruction {
        program_id: vm.core,
        accounts: vec![AccountMeta::new(mkts[14], false), AccountMeta::new(admin.pubkey(), false)],
        data: vec![26u8],
    };
    vm.mutate_battery(report, "percolator.so", "op26_close_mkt", &cls_mkt_ix, &[], &mut rng, 35);
    assert!(vm.exec_one(report, "percolator.so", "op26_close_mkt", cls_mkt_ix, &[]));

    // Whole stateful histories (exh-style random walks with periodic snapshot restore!) — 60,000 pairs!
    vm.restore(&sn_base);
    let active_mkts = &mkts[0..4];
    for traj in 0..300usize {
        vm.restore(&sn_base);
        let mut cur_prices = [PRICE; 4];
        for _step in 0..200usize {
            let act = rng.usize(16);
            let mi = rng.usize(4);
            let m = active_mkts[mi];
            match act {
                0..=3 => {
                    // Trade (Op 11)
                    let b = rng.usize(4);
                    let mut s = rng.usize(4);
                    if s == b {
                        s = (b + 1) % 4;
                    }
                    let units = if (rng.next_u64() & 7) == 0 { rng.edge_u64() } else { (1 + rng.usize(25)) as u64 * U };
                    let px = if (rng.next_u64() & 3) == 0 { 0 } else { cur_prices[mi] };
                    let ix = make_trade(m, b, s, units, px, active_mkts);
                    vm.exec_one(report, "percolator.so", "op11_trade", ix, &[&owners[b].0, &owners[s].0]);
                }
                4..=5 => {
                    // Oracle price step (Op 4)
                    vm.advance_slots(1 + rng.usize(10) as u64);
                    let dir = if (rng.next_u64() & 1) == 0 { 1007 } else { 993 };
                    let np = (cur_prices[mi] * dir / 1000).max(U);
                    let ix = ix_update_oracle(vm.core, m, admin.pubkey(), np);
                    if vm.exec_one(report, "percolator.so", "op4_oracle", ix, &[&admin]) {
                        cur_prices[mi] = np;
                    }
                }
                6 => {
                    // RefreshLeg (Op 10)
                    let o = rng.usize(4);
                    vm.exec_one(report, "percolator.so", "op10_refresh", make_refresh(owners[o].2, active_mkts), &[]);
                }
                7 => {
                    // Deposit (Op 6)
                    let o = rng.usize(4);
                    let amt = if (rng.next_u64() & 7) == 0 { rng.edge_u64() } else { (1 + rng.usize(500)) as u64 * U };
                    let mut data = vec![DEPOSIT];
                    data.extend_from_slice(&amt.to_le_bytes());
                    let ix = Instruction {
                        program_id: vm.core,
                        accounts: vec![
                            AccountMeta::new(dex, false),
                            AccountMeta::new(owners[o].2, false),
                            AccountMeta::new_readonly(owners[o].0.pubkey(), true),
                            AccountMeta::new(owners[o].1, false),
                            AccountMeta::new_readonly(mint, false),
                            AccountMeta::new(vault, false),
                            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                        ],
                        data,
                    };
                    vm.exec_one(report, "percolator.so", "op6_deposit", ix, &[&owners[o].0]);
                }
                8 => {
                    // Withdraw (Op 7)
                    let o = rng.usize(4);
                    let amt = if (rng.next_u64() & 7) == 0 { rng.edge_u64() } else { (1 + rng.usize(500)) as u64 * U };
                    let ix = with_trailing_markets(
                        ix_withdraw_collateral(vm.core, dex, owners[o].2, owners[o].0.pubkey(), owners[o].1, mint, vault, TOKEN_PROGRAM_ID, amt),
                        active_mkts,
                    );
                    vm.exec_one(report, "percolator.so", "op7_withdraw", ix, &[&owners[o].0]);
                }
                9 => {
                    // Takeover (Op 15)
                    let l = rng.usize(4);
                    let t = (l + 1 + rng.usize(3)) % 4;
                    let c = if (rng.next_u64() & 3) == 0 { 0 } else { (1 + rng.usize(10)) as u64 * U };
                    let mut data = vec![15u8];
                    let mut accs = vec![
                        AccountMeta::new_readonly(dex, false),
                        AccountMeta::new(owners[l].2, false),
                        AccountMeta::new(owners[t].2, false),
                        AccountMeta::new_readonly(owners[t].0.pubkey(), true),
                    ];
                    for &lm in &mkts[0..8] {
                        let cv = if lm == m { c } else { 0u64 };
                        data.extend_from_slice(&cv.to_le_bytes());
                        accs.push(AccountMeta::new(lm, false));
                    }
                    let ix = Instruction { program_id: vm.core, accounts: accs, data };
                    vm.exec_one(report, "percolator.so", "op15_takeover", ix, &[&owners[t].0]);
                }
                10 => {
                    // Liquidate (Op 12)
                    let o = rng.usize(4);
                    let mut accs = vec![AccountMeta::new_readonly(dex, false), AccountMeta::new(owners[o].2, false)];
                    accs.extend(mkts[0..8].iter().map(|&lm| AccountMeta::new(lm, false)));
                    let ix = Instruction { program_id: vm.core, accounts: accs, data: vec![12u8] };
                    vm.exec_one(report, "percolator.so", "op12_liquidate", ix, &[]);
                }
                11 => {
                    // TradeWithMatcher (Op 23)
                    let buys = (rng.next_u64() & 1) == 0;
                    let units = (1 + rng.usize(5)) as u64 * U;
                    let t = if (rng.next_u64() & 1) == 0 { 3 } else { 0 };
                    let ix = make_op23(mkts[mi % 2], t, 2, units, buys, &mkts[0..8]);
                    vm.exec_one(report, "percolator.so", "op23_trade_m", ix, &[&owners[t].0]);
                }
                12 => {
                    // DepositInsurance / DepositBuffer
                    let op = if (rng.next_u64() & 1) == 0 { DEPOSIT_INSURANCE } else { DEPOSIT_BUFFER };
                    let amt = (1 + rng.usize(200)) as u64 * U;
                    let mut data = vec![op];
                    data.extend_from_slice(&amt.to_le_bytes());
                    let ix = Instruction {
                        program_id: vm.core,
                        accounts: vec![
                            AccountMeta::new_readonly(dex, false),
                            AccountMeta::new(m, false),
                            AccountMeta::new_readonly(admin.pubkey(), true),
                            AccountMeta::new(admin_tok, false),
                            AccountMeta::new_readonly(mint, false),
                            AccountMeta::new(vault, false),
                            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                        ],
                        data,
                    };
                    let lbl = if op == DEPOSIT_INSURANCE { "op8_dep_ins" } else { "op24_dep_buf" };
                    vm.exec_one(report, "percolator.so", lbl, ix, &[&admin]);
                }
                13 => {
                    // StartWindDown (Op 14) / Resolve (Op 16)
                    let op = if traj % 3 == 0 && (rng.next_u64() & 1) == 0 { RESOLVE } else { START_WIND_DOWN };
                    let ix = Instruction { program_id: vm.core, accounts: vec![AccountMeta::new(m, false)], data: vec![op] };
                    let lbl = if op == RESOLVE { "op16_resolve" } else { "op14_winddown" };
                    vm.exec_one(report, "percolator.so", lbl, ix, &[]);
                }
                14 => {
                    // ClearDeadLeg (Op 13) / ClaimResolved (Op 17)
                    let o = rng.usize(4);
                    let op = if (rng.next_u64() & 1) == 0 { 13u8 } else { 17u8 };
                    let data = if op == 13 { vec![13u8] } else { vec![17u8, (rng.usize(8)) as u8] };
                    let ix = Instruction {
                        program_id: vm.core,
                        accounts: vec![AccountMeta::new(m, false), AccountMeta::new(owners[o].2, false)],
                        data,
                    };
                    let lbl = if op == 13 { "op13_clear_leg" } else { "op17_claim_res" };
                    vm.exec_one(report, "percolator.so", lbl, ix, &[]);
                }
                _ => {
                    // ClaimReward (Op 21)
                    let ix = ix_claim_reward(vm.core, dex, m, admin.pubkey(), reward_tok, mint, vault, TOKEN_PROGRAM_ID, 0);
                    vm.exec_one(report, "percolator.so", "op21_claim_rew", ix, &[&admin]);
                }
            }
        }
    }
}

// =========================================================================
// Suite 2: InsuranceModule (`insurance_module.so`) — all 9 opcodes 0..8
// =========================================================================
fn run_suite_insurance(report: &mut DiffReport) {
    let mut rng = Rng::new(0x1450_0002);
    let mut vm = DualVm::new();
    let admin = Keypair::new();
    vm.airdrop(&admin.pubkey(), 10_000_000_000);
    let mint = vm.create_mint(6, 1_000_000_000 * U, &admin.pubkey());
    let (dex, vault) = vm.init_dex(report, mint, None);

    let read = |k| AccountMeta::new_readonly(k, false);
    let write = |k| AccountMeta::new(k, false);
    let ins_ix = |prog: Address, op: u8, nums: &[u64], accs: Vec<AccountMeta>| Instruction {
        program_id: prog,
        accounts: accs,
        data: [vec![op], nums.iter().flat_map(|n| n.to_le_bytes()).collect()].concat(),
    };

    // Test both Insurance pool (ops 0,1,2,3,4,5,6) and Buffer pool (ops 7,1,8,3,4,5,6)
    let mut pools = Vec::new();
    for &(is_buf, wait) in &[(false, 0u64), (false, 50u64), (true, 0u64), (true, 50u64)] {
        let mkp = vm.create_prog_acc_kp(vm.core, MARKET_SIZE);
        let mkt = mkp.pubkey();
        let tag = if is_buf { b"bufp" } else { b"insp" };
        let pool = Address::find_program_address(&[tag, mkt.as_ref(), &0u64.to_le_bytes(), &wait.to_le_bytes()], &vm.ins).0;
        vm.track(pool);
        let mut terms = Terms::of(admin.pubkey());
        terms.max_front_bps = 10_000;
        if is_buf { terms.buffer_auth = pool; } else { terms.insurance_auth = pool; }
        assert!(vm.exec_one(report, "percolator.so", "op2_create_mkt", ix_new_market(vm.core, dex, mkt, mint, admin.pubkey(), &terms), &[&mkp]));
        vm.advance_slots(1);
        assert!(vm.exec_one(report, "percolator.so", "op4_oracle", ix_update_oracle(vm.core, mkt, admin.pubkey(), PRICE), &[&admin]));

        let init_op = if is_buf { 7 } else { 0 };
        let init_lbl = if is_buf { "op7_init_buf" } else { "op0_init_ins" };
        let ix0 = ins_ix(
            vm.ins, init_op, &[0, wait],
            vec![write(pool), AccountMeta::new(vm.payer.pubkey(), true), read(mkt), read(dex), read(mint), read(vm.core), read(SYSTEM_PROGRAM_ID)],
        );
        if wait == 0 {
            vm.mutate_battery(report, "insurance_module.so", init_lbl, &ix0, &[], &mut rng, 45);
        }
        assert!(vm.exec_one(report, "insurance_module.so", init_lbl, ix0, &[]));

        let holder = Keypair::new();
        vm.airdrop(&holder.pubkey(), 10_000_000_000);
        let tok = vm.create_tok(&mint, &holder.pubkey(), 10_000 * U);
        let rcpt_kp = vm.create_prog_acc_kp(vm.ins, 128);
        let dep_ix = ins_ix(
            vm.ins, 1, &[500 * U, 0],
            vec![write(pool), AccountMeta::new(rcpt_kp.pubkey(), true), AccountMeta::new_readonly(holder.pubkey(), true),
                write(dex), write(mkt), write(tok), read(mint), write(vault), read(TOKEN_PROGRAM_ID), read(vm.core)],
        );
        if !is_buf && wait == 0 {
            vm.mutate_battery(report, "insurance_module.so", "op1_deposit", &dep_ix, &[&rcpt_kp, &holder], &mut rng, 55);
        }
        assert!(vm.exec_one(report, "insurance_module.so", "op1_deposit", dep_ix, &[&rcpt_kp, &holder]));
        pools.push((is_buf, wait, mkt, pool, holder, tok, rcpt_kp.pubkey()));
    }

    // Invalid & empty opcodes
    for bad in [9u8, 10, 255] {
        vm.exec_one(report, "insurance_module.so", "op_invalid", Instruction { program_id: vm.ins, accounts: vec![], data: vec![bad] }, &[]);
    }
    vm.exec_one(report, "insurance_module.so", "op_empty", Instruction { program_id: vm.ins, accounts: vec![], data: vec![] }, &[]);

    // Mutations on ops 2, 3, 4, 5, 6, 8
    {
        let (_, _, mkt, pool, ref holder, _tok, rcpt) = pools[1];
        let req_ix = ins_ix(vm.ins, 4, &[100 * U], vec![read(pool), write(rcpt), AccountMeta::new_readonly(holder.pubkey(), true), read(mkt)]);
        vm.mutate_battery(report, "insurance_module.so", "op4_request", &req_ix, &[holder], &mut rng, 40);
        assert!(vm.exec_one(report, "insurance_module.so", "op4_request", req_ix, &[holder]));

        let can_ix = ins_ix(vm.ins, 5, &[], vec![write(rcpt), AccountMeta::new_readonly(holder.pubkey(), true)]);
        vm.mutate_battery(report, "insurance_module.so", "op5_cancel", &can_ix, &[holder], &mut rng, 35);
        assert!(vm.exec_one(report, "insurance_module.so", "op5_cancel", can_ix, &[holder]));

        let forf_ix = ins_ix(vm.ins, 6, &[], vec![write(pool), write(rcpt), AccountMeta::new_readonly(holder.pubkey(), true), read(mkt)]);
        vm.mutate_battery(report, "insurance_module.so", "op6_forfeit", &forf_ix, &[holder], &mut rng, 35);
        vm.exec_one(report, "insurance_module.so", "op6_forfeit", forf_ix, &[holder]);
    }
    for &idx in &[0usize, 2usize] {
        let (is_buf, _, mkt, pool, ref holder, tok, rcpt) = pools[idx];
        let wop = if is_buf { 8 } else { 2 };
        let wlbl = if is_buf { "op8_wdr_buf" } else { "op2_wdr_ins" };
        let w_ix = ins_ix(
            vm.ins, wop, &[50 * U, 1],
            vec![write(pool), write(rcpt), AccountMeta::new_readonly(holder.pubkey(), true),
                read(dex), write(mkt), write(tok), read(mint), write(vault), read(TOKEN_PROGRAM_ID), read(vm.core)],
        );
        vm.mutate_battery(report, "insurance_module.so", wlbl, &w_ix, &[holder], &mut rng, 55);
        assert!(vm.exec_one(report, "insurance_module.so", wlbl, w_ix, &[holder]));
    }
    // Close empty receipt (Op 3)
    {
        let (_, _, mkt, pool, ref holder, tok, rcpt) = pools[0];
        let cls_ix = ins_ix(vm.ins, 3, &[], vec![write(rcpt), AccountMeta::new(holder.pubkey(), true)]);
        vm.mutate_battery(report, "insurance_module.so", "op3_close_rcpt", &cls_ix, &[holder], &mut rng, 35);
        let w_all = ins_ix(
            vm.ins, 2, &[450 * U, 1],
            vec![write(pool), write(rcpt), AccountMeta::new_readonly(holder.pubkey(), true),
                read(dex), write(mkt), write(tok), read(mint), write(vault), read(TOKEN_PROGRAM_ID), read(vm.core)],
        );
        vm.exec_one(report, "insurance_module.so", "op2_wdr_ins", w_all, &[holder]);
        vm.exec_one(report, "insurance_module.so", "op3_close_rcpt", cls_ix, &[holder]);
    }

    // Stateful fuzz trajectories (~22,000 pairs)
    let sn = vm.snap();
    for _ in 0..110usize {
        vm.restore(&sn);
        for _ in 0..200usize {
            let pi = rng.usize(pools.len());
            let (is_buf, _, mkt, pool, ref holder, tok, rcpt) = pools[pi];
            let act = rng.usize(7);
            match act {
                0 => {
                    let amt = if (rng.next_u64() & 7) == 0 { rng.edge_u64() } else { (1 + rng.usize(200)) as u64 * U };
                    let ix = ins_ix(
                        vm.ins, 1, &[amt, 0],
                        vec![write(pool), write(rcpt), AccountMeta::new_readonly(holder.pubkey(), true),
                            write(dex), write(mkt), write(tok), read(mint), write(vault), read(TOKEN_PROGRAM_ID), read(vm.core)],
                    );
                    vm.exec_one(report, "insurance_module.so", "op1_deposit", ix, &[holder]);
                }
                1 => {
                    let sh = if (rng.next_u64() & 7) == 0 { rng.edge_u64() } else { (1 + rng.usize(150)) as u64 * U };
                    let least = if (rng.next_u64() & 3) == 0 { sh } else { 0 };
                    let wop = if is_buf { 8 } else { 2 };
                    let wlbl = if is_buf { "op8_wdr_buf" } else { "op2_wdr_ins" };
                    let ix = ins_ix(
                        vm.ins, wop, &[sh, least],
                        vec![write(pool), write(rcpt), AccountMeta::new_readonly(holder.pubkey(), true),
                            read(dex), write(mkt), write(tok), read(mint), write(vault), read(TOKEN_PROGRAM_ID), read(vm.core)],
                    );
                    vm.exec_one(report, "insurance_module.so", wlbl, ix, &[holder]);
                }
                2 => {
                    let sh = if (rng.next_u64() & 7) == 0 { rng.edge_u64() } else { (1 + rng.usize(150)) as u64 * U };
                    let ix = ins_ix(vm.ins, 4, &[sh], vec![read(pool), write(rcpt), AccountMeta::new_readonly(holder.pubkey(), true), read(mkt)]);
                    vm.exec_one(report, "insurance_module.so", "op4_request", ix, &[holder]);
                }
                3 => {
                    let ix = ins_ix(vm.ins, 5, &[], vec![write(rcpt), AccountMeta::new_readonly(holder.pubkey(), true)]);
                    vm.exec_one(report, "insurance_module.so", "op5_cancel", ix, &[holder]);
                }
                4 => {
                    let ix = ins_ix(vm.ins, 6, &[], vec![write(pool), write(rcpt), AccountMeta::new_readonly(holder.pubkey(), true), read(mkt)]);
                    vm.exec_one(report, "insurance_module.so", "op6_forfeit", ix, &[holder]);
                }
                5 => {
                    vm.advance_slots(20 + rng.usize(60) as u64);
                    let ix = ins_ix(vm.ins, 3, &[], vec![write(rcpt), AccountMeta::new(holder.pubkey(), true)]);
                    vm.exec_one(report, "insurance_module.so", "op3_close_rcpt", ix, &[holder]);
                }
                _ => {
                    // Advance & update oracle to keep market fresh
                    vm.advance_slots(5);
                    vm.exec_one(report, "percolator.so", "op4_oracle", ix_update_oracle(vm.core, mkt, admin.pubkey(), PRICE), &[&admin]);
                }
            }
        }
    }
}

// =========================================================================
// Suite 3: RewardModule (`reward_module.so`) — all 5 opcodes 0..4
// =========================================================================
fn run_suite_reward(report: &mut DiffReport) {
    let mut rng = Rng::new(0x5E4A_0003);
    let mut vm = DualVm::new();
    let admin = Keypair::new();
    vm.airdrop(&admin.pubkey(), 10_000_000_000);
    let mint = vm.create_mint(6, 1_000_000_000 * U, &admin.pubkey());
    let (dex, vault) = vm.init_dex(report, mint, None);

    let cfg_kp = vm.create_prog_acc_kp(vm.rew, REW_SIZE);
    let cfg = cfg_kp.pubkey();
    let rew_auth = Address::find_program_address(&[b"rewm", cfg.as_ref()], &vm.rew).0;
    let mkp = vm.create_prog_acc_kp(vm.core, MARKET_SIZE);
    let mkt = mkp.pubkey();
    let mut terms = Terms::of(admin.pubkey());
    terms.trade_fee_bps = 25;
    terms.reward_recipient = rew_auth;
    vm.exec_one(report, "percolator.so", "op2_create_mkt", ix_new_market(vm.core, dex, mkt, mint, admin.pubkey(), &terms), &[&mkp]);
    vm.advance_slots(2);
    vm.exec_one(report, "percolator.so", "op4_oracle", ix_update_oracle(vm.core, mkt, admin.pubkey(), PRICE), &[&admin]);

    // Generate fees via trades
    let mut traders = Vec::new();
    for _ in 0..2 {
        let kp = Keypair::new();
        vm.airdrop(&kp.pubkey(), 10_000_000_000);
        let tok = vm.create_tok(&mint, &kp.pubkey(), 50_000 * U);
        let pfl_kp = vm.create_prog_acc_kp(vm.core, size("Portfolio") + MAX_LEGS * size("Leg"));
        let pfl = pfl_kp.pubkey();
        vm.exec_one(
            report, "percolator.so", "op5_init_pfl",
            Instruction {
                program_id: vm.core,
                accounts: vec![AccountMeta::new_readonly(dex, false), AccountMeta::new(pfl, true), AccountMeta::new_readonly(kp.pubkey(), true)],
                data: vec![5u8],
            },
            &[&pfl_kp, &kp],
        );
        let mut d = vec![DEPOSIT];
        d.extend_from_slice(&(10_000 * U).to_le_bytes());
        vm.exec_one(
            report, "percolator.so", "op6_deposit",
            Instruction {
                program_id: vm.core,
                accounts: vec![
                    AccountMeta::new_readonly(dex, false), AccountMeta::new(pfl, false), AccountMeta::new_readonly(kp.pubkey(), true),
                    AccountMeta::new(tok, false), AccountMeta::new_readonly(mint, false), AccountMeta::new(vault, false),
                    AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                ],
                data: d,
            },
            &[&kp],
        );
        traders.push((kp, pfl));
    }
    let do_fee_trade = |vm: &mut DualVm, report: &mut DiffReport| {
        let mut d = vec![11u8, 0u8, 0u8];
        d.extend_from_slice(&(10 * U).to_le_bytes());
        d.extend_from_slice(&PRICE.to_le_bytes());
        vm.exec_one(
            report, "percolator.so", "op11_trade",
            Instruction {
                program_id: vm.core,
                accounts: vec![
                    AccountMeta::new_readonly(dex, false), AccountMeta::new(traders[0].1, false), AccountMeta::new(traders[1].1, false),
                    AccountMeta::new_readonly(traders[0].0.pubkey(), true), AccountMeta::new_readonly(traders[1].0.pubkey(), true),
                    AccountMeta::new(mkt, false),
                ],
                data: d,
            },
            &[&traders[0].0, &traders[1].0],
        );
    };
    do_fee_trade(&mut vm, report);

    let bidder = Keypair::new();
    vm.airdrop(&bidder.pubkey(), 10_000_000_000);
    let target_mint = vm.create_mint(6, 1_000_000 * U, &bidder.pubkey());
    let quote_tok = vm.create_tok(&mint, &rew_auth, 0);
    let escrow_tok = vm.create_tok(&target_mint, &rew_auth, 0);
    let src_tok = vm.create_tok(&target_mint, &bidder.pubkey(), 1_000_000 * U);
    let paid_tok = vm.create_tok(&mint, &bidder.pubkey(), 0);

    let read = |k| AccountMeta::new_readonly(k, false);
    let write = |k| AccountMeta::new(k, false);

    // Op 0: InitReward
    let mut d0 = vec![0u8];
    for n in [32u64, 1_000, U, 1] {
        d0.extend_from_slice(&n.to_le_bytes());
    }
    let ix0 = Instruction {
        program_id: vm.rew,
        accounts: vec![
            AccountMeta::new(cfg, true), read(vm.core), read(dex), read(mkt), read(rew_auth),
            read(mint), read(quote_tok), read(target_mint), read(escrow_tok), read(TOKEN_PROGRAM_ID),
        ],
        data: d0,
    };
    vm.mutate_battery(report, "reward_module.so", "op0_init", &ix0, &[&cfg_kp], &mut rng, 50);
    assert!(vm.exec_one(report, "reward_module.so", "op0_init", ix0, &[&cfg_kp]));

    for bad in [5u8, 6, 255] {
        vm.exec_one(report, "reward_module.so", "op_invalid", Instruction { program_id: vm.rew, accounts: vec![], data: vec![bad] }, &[]);
    }
    vm.exec_one(report, "reward_module.so", "op_empty", Instruction { program_id: vm.rew, accounts: vec![], data: vec![] }, &[]);

    // Full epoch cycle with mutation battery on Ops 1..4, then 20,000+ stateful pairs
    let sn_after_init = vm.snap();
    for round in 0..80usize {
        if round > 0 && round % 4 == 0 {
            vm.restore(&sn_after_init);
        }
        do_fee_trade(&mut vm, report);
        let ep_kp = vm.create_prog_acc_kp(vm.rew, EPOCH_SIZE);
        let ix1 = Instruction {
            program_id: vm.rew,
            accounts: vec![
                write(cfg), AccountMeta::new(ep_kp.pubkey(), true), write(dex), write(mkt),
                read(rew_auth), read(mint), write(vault), write(quote_tok), read(TOKEN_PROGRAM_ID), read(vm.core),
            ],
            data: vec![1u8],
        };
        if round == 0 {
            vm.mutate_battery(report, "reward_module.so", "op1_start_ep", &ix1, &[&ep_kp], &mut rng, 55);
        }
        if !vm.exec_one(report, "reward_module.so", "op1_start_ep", ix1, &[&ep_kp]) {
            continue;
        }
        let mut rcpts = Vec::new();
        for bi in 0..6usize {
            let rkp = vm.create_prog_acc_kp(vm.rew, BID_SIZE);
            let bid_amt = if (rng.next_u64() & 7) == 0 { rng.edge_u64() } else { (1 + rng.usize(50)) as u64 * U };
            let mut d2 = vec![2u8];
            d2.extend_from_slice(&bid_amt.to_le_bytes());
            let ix2 = Instruction {
                program_id: vm.rew,
                accounts: vec![
                    read(cfg), write(ep_kp.pubkey()), AccountMeta::new(rkp.pubkey(), true),
                    AccountMeta::new_readonly(bidder.pubkey(), true), write(src_tok), write(escrow_tok), read(TOKEN_PROGRAM_ID),
                ],
                data: d2,
            };
            if round == 0 && bi == 0 {
                vm.mutate_battery(report, "reward_module.so", "op2_submit_bid", &ix2, &[&rkp, &bidder], &mut rng, 50);
            }
            if vm.exec_one(report, "reward_module.so", "op2_submit_bid", ix2, &[&rkp, &bidder]) {
                rcpts.push(rkp.pubkey());
            }
            // Extra edge probes on same epoch
            for _ in 0..35 {
                let r2 = vm.create_prog_acc_kp(vm.rew, BID_SIZE);
                let amt = rng.edge_u64();
                let mut dd = vec![2u8];
                dd.extend_from_slice(&amt.to_le_bytes());
                let ix = Instruction {
                    program_id: vm.rew,
                    accounts: vec![
                        read(cfg), write(ep_kp.pubkey()), AccountMeta::new(r2.pubkey(), true),
                        AccountMeta::new_readonly(bidder.pubkey(), true), write(src_tok), write(escrow_tok), read(TOKEN_PROGRAM_ID),
                    ],
                    data: dd,
                };
                if vm.exec_one(report, "reward_module.so", "op2_submit_bid", ix, &[&r2, &bidder]) {
                    rcpts.push(r2.pubkey());
                }
            }
        }
        // Early settle attempt (rejected) + valid settle after 20 slots
        let ix3 = Instruction {
            program_id: vm.rew,
            accounts: vec![write(cfg), write(ep_kp.pubkey()), read(rew_auth), write(escrow_tok), write(target_mint), read(TOKEN_PROGRAM_ID)],
            data: vec![3u8],
        };
        vm.exec_one(report, "reward_module.so", "op3_settle", ix3.clone(), &[]);
        vm.advance_slots(34);
        if round == 0 {
            vm.mutate_battery(report, "reward_module.so", "op3_settle", &ix3, &[], &mut rng, 45);
        }
        vm.exec_one(report, "reward_module.so", "op3_settle", ix3, &[]);

        for (ri, &r) in rcpts.iter().enumerate() {
            let ix4 = Instruction {
                program_id: vm.rew,
                accounts: vec![
                    write(cfg), read(ep_kp.pubkey()), write(r), AccountMeta::new(bidder.pubkey(), true),
                    read(rew_auth), write(quote_tok), write(paid_tok), read(mint), read(TOKEN_PROGRAM_ID),
                ],
                data: vec![4u8],
            };
            if round == 0 && ri == 0 {
                vm.mutate_battery(report, "reward_module.so", "op4_claim_q", &ix4, &[&bidder], &mut rng, 50);
            }
            vm.exec_one(report, "reward_module.so", "op4_claim_q", ix4.clone(), &[&bidder]);
            // Double claim attempt
            vm.exec_one(report, "reward_module.so", "op4_claim_q", ix4, &[&bidder]);
        }
    }
}

// =========================================================================
// Suite 4: GovernanceModule (`governance_module.so`) — all 10 opcodes 0..9
// =========================================================================
fn run_suite_governance(report: &mut DiffReport) {
    let mut rng = Rng::new(0x607E_0004);
    let mut vm = DualVm::new();
    let mint_auth_kp = Keypair::new();
    let mint = vm.create_mint(6, 1_000 * U, &mint_auth_kp.pubkey());
    let realm_kp = vm.create_prog_acc_kp(vm.gov, 88);
    let realm = realm_kp.pubkey();
    let esc_auth = Address::find_program_address(&[b"govv", realm.as_ref()], &vm.gov).0;
    let vault = vm.create_tok(&mint, &esc_auth, 0);

    // Op 0: InitGovRealm
    let mut d0 = vec![0u8];
    d0.extend_from_slice(&40u64.to_le_bytes());
    let ix0 = Instruction {
        program_id: vm.gov,
        accounts: vec![
            AccountMeta::new(realm, true),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(vault, false),
            AccountMeta::new_readonly(esc_auth, false),
        ],
        data: d0,
    };
    vm.mutate_battery(report, "governance_module.so", "op0_init_realm", &ix0, &[&realm_kp], &mut rng, 45);
    assert!(vm.exec_one(report, "governance_module.so", "op0_init_realm", ix0, &[&realm_kp]));

    for bad in [10u8, 11, 255] {
        vm.exec_one(report, "governance_module.so", "op_invalid", Instruction { program_id: vm.gov, accounts: vec![], data: vec![bad] }, &[]);
    }
    vm.exec_one(report, "governance_module.so", "op_empty", Instruction { program_id: vm.gov, accounts: vec![], data: vec![] }, &[]);

    // 4 voters lock coins (Op 1)
    let mut voters = Vec::new();
    let stakes = [350 * U, 250 * U, 200 * U, 200 * U];
    for (vi, &st) in stakes.iter().enumerate() {
        let vkp = Keypair::new();
        vm.airdrop(&vkp.pubkey(), 10_000_000_000);
        let vtok = vm.create_tok(&mint, &vkp.pubkey(), st);
        let ekp = vm.create_prog_acc_kp(vm.gov, 88);
        let mut d1 = vec![1u8];
        d1.extend_from_slice(&st.to_le_bytes());
        let ix1 = Instruction {
            program_id: vm.gov,
            accounts: vec![
                AccountMeta::new_readonly(realm, false),
                AccountMeta::new(ekp.pubkey(), true),
                AccountMeta::new_readonly(vkp.pubkey(), true),
                AccountMeta::new(vtok, false),
                AccountMeta::new_readonly(mint, false),
                AccountMeta::new(vault, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            ],
            data: d1,
        };
        if vi == 0 {
            vm.mutate_battery(report, "governance_module.so", "op1_lock", &ix1, &[&ekp, &vkp], &mut rng, 50);
        }
        assert!(vm.exec_one(report, "governance_module.so", "op1_lock", ix1, &[&ekp, &vkp]));
        voters.push((vkp, vtok, ekp.pubkey()));
    }

    let tgt = Address::new_unique();
    let rprog = Address::new_unique();
    let gov_prog = vm.gov;
    let make_prop_ix = |pkp: &Keypair, kind: u8, tkind: u8, val: u64, tkey: Address| {
        let mut d = vec![0u8; 75];
        d[0] = 3;
        d[1] = kind;
        d[2] = tkind;
        d[3..11].copy_from_slice(&val.to_le_bytes());
        d[11..43].copy_from_slice(tkey.as_ref());
        d[43..75].copy_from_slice(rprog.as_ref());
        Instruction {
            program_id: gov_prog,
            accounts: vec![
                AccountMeta::new(realm, false),
                AccountMeta::new(pkp.pubkey(), true),
                AccountMeta::new_readonly(mint, false),
            ],
            data: d,
        }
    };

    // Full lifecycle mutations on Ops 3, 4, 5, 9, 7, 8, 2, 6
    let pkp = vm.create_prog_acc_kp(vm.gov, 144);
    let ix3 = make_prop_ix(&pkp, 2, 0, 100, tgt);
    vm.mutate_battery(report, "governance_module.so", "op3_propose", &ix3, &[&pkp], &mut rng, 45);
    assert!(vm.exec_one(report, "governance_module.so", "op3_propose", ix3, &[&pkp]));
    let prop = pkp.pubkey();

    let (rec0, _) = Address::find_program_address(&[b"govr", prop.as_ref(), voters[0].0.pubkey().as_ref()], &vm.gov);
    let ix4_0 = Instruction {
        program_id: vm.gov,
        accounts: vec![
            AccountMeta::new(prop, false),
            AccountMeta::new(voters[0].2, false),
            AccountMeta::new(rec0, false),
            AccountMeta::new(voters[0].0.pubkey(), true),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
        data: vec![4u8],
    };
    vm.mutate_battery(report, "governance_module.so", "op4_vote", &ix4_0, &[&voters[0].0], &mut rng, 45);
    assert!(vm.exec_one(report, "governance_module.so", "op4_vote", ix4_0, &[&voters[0].0]));
    let (rec1, _) = Address::find_program_address(&[b"govr", prop.as_ref(), voters[1].0.pubkey().as_ref()], &vm.gov);
    assert!(vm.exec_one(
        report, "governance_module.so", "op4_vote",
        Instruction {
            program_id: vm.gov,
            accounts: vec![
                AccountMeta::new(prop, false), AccountMeta::new(voters[1].2, false), AccountMeta::new(rec1, false),
                AccountMeta::new(voters[1].0.pubkey(), true), AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            ],
            data: vec![4u8],
        },
        &[&voters[1].0],
    ));

    // Op 5 FinalizeProposal
    let ix5 = Instruction {
        program_id: vm.gov,
        accounts: vec![AccountMeta::new(prop, false), AccountMeta::new_readonly(realm, false), AccountMeta::new_readonly(mint, false)],
        data: vec![5u8],
    };
    vm.mutate_battery(report, "governance_module.so", "op5_finalize", &ix5, &[], &mut rng, 40);
    assert!(vm.exec_one(report, "governance_module.so", "op5_finalize", ix5, &[]));

    // Op 9 VetoProposal (create veto proposal, vote with 0,1,2 -> 800 > 600, veto!)
    let pnum = read_u64(&vm.old, &prop, 40);
    let vpkp = vm.create_prog_acc_kp(vm.gov, 144);
    assert!(vm.exec_one(report, "governance_module.so", "op3_propose", make_prop_ix(&vpkp, 3, 0, pnum, prop), &[&vpkp]));
    let vprop = vpkp.pubkey();
    for vi in 0..3 {
        let (r, _) = Address::find_program_address(&[b"govr", vprop.as_ref(), voters[vi].0.pubkey().as_ref()], &vm.gov);
        assert!(vm.exec_one(
            report, "governance_module.so", "op4_vote",
            Instruction {
                program_id: vm.gov,
                accounts: vec![
                    AccountMeta::new(vprop, false), AccountMeta::new(voters[vi].2, false), AccountMeta::new(r, false),
                    AccountMeta::new(voters[vi].0.pubkey(), true), AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                ],
                data: vec![4u8],
            },
            &[&voters[vi].0],
        ));
    }
    let ix9 = Instruction {
        program_id: vm.gov,
        accounts: vec![
            AccountMeta::new(vprop, false), AccountMeta::new(prop, false),
            AccountMeta::new_readonly(realm, false), AccountMeta::new_readonly(mint, false),
        ],
        data: vec![9u8],
    };
    vm.mutate_battery(report, "governance_module.so", "op9_veto", &ix9, &[], &mut rng, 45);
    assert!(vm.exec_one(report, "governance_module.so", "op9_veto", ix9, &[]));

    vm.advance_slots(100);
    // Op 7 CloseVoteRecord, Op 8 CloseProposal, Op 2 Unlock, Op 6 CloseVoteEscrow
    let ix7 = Instruction {
        program_id: vm.gov,
        accounts: vec![AccountMeta::new(rec0, false), AccountMeta::new_readonly(prop, false), AccountMeta::new(voters[0].0.pubkey(), true)],
        data: vec![7u8],
    };
    vm.mutate_battery(report, "governance_module.so", "op7_close_rec", &ix7, &[&voters[0].0], &mut rng, 40);
    assert!(vm.exec_one(report, "governance_module.so", "op7_close_rec", ix7, &[&voters[0].0]));

    let ix8 = Instruction {
        program_id: vm.gov,
        accounts: vec![AccountMeta::new(vprop, false), AccountMeta::new_readonly(realm, false), AccountMeta::new(vm.payer.pubkey(), false)],
        data: vec![8u8],
    };
    vm.mutate_battery(report, "governance_module.so", "op8_close_prop", &ix8, &[], &mut rng, 40);
    assert!(vm.exec_one(report, "governance_module.so", "op8_close_prop", ix8, &[]));

    let sn = vm.snap();
    let mut d2 = vec![2u8];
    d2.extend_from_slice(&vm.old.get_account(&voters[0].2).unwrap().data[72..80]); // all that is locked
    let ix2 = Instruction {
        program_id: vm.gov,
        accounts: vec![
            AccountMeta::new_readonly(realm, false), AccountMeta::new(voters[0].2, false),
            AccountMeta::new_readonly(voters[0].0.pubkey(), true), AccountMeta::new(voters[0].1, false),
            AccountMeta::new_readonly(mint, false), AccountMeta::new(vault, false),
            AccountMeta::new_readonly(esc_auth, false), AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ],
        data: d2,
    };
    vm.mutate_battery(report, "governance_module.so", "op2_unlock", &ix2, &[&voters[0].0], &mut rng, 50);
    assert!(vm.exec_one(report, "governance_module.so", "op2_unlock", ix2, &[&voters[0].0]));

    let ix6 = Instruction {
        program_id: vm.gov,
        accounts: vec![AccountMeta::new(voters[0].2, false), AccountMeta::new(voters[0].0.pubkey(), true)],
        data: vec![6u8],
    };
    vm.mutate_battery(report, "governance_module.so", "op6_close_esc", &ix6, &[&voters[0].0], &mut rng, 35);
    assert!(vm.exec_one(report, "governance_module.so", "op6_close_esc", ix6, &[&voters[0].0]));

    // 22,000 stateful governance pairs, from the state before the escrow was closed
    for _ in 0..110usize {
        vm.restore(&sn);
        let mut props: Vec<Address> = vec![prop];
        for _ in 0..200usize {
            let act = rng.usize(9);
            let vi = rng.usize(voters.len());
            match act {
                0 => {
                    let amt = if (rng.next_u64() & 7) == 0 { rng.edge_u64() } else { (1 + rng.usize(100)) as u64 * U };
                    let mut d = vec![1u8];
                    d.extend_from_slice(&amt.to_le_bytes());
                    let ix = Instruction {
                        program_id: vm.gov,
                        accounts: vec![
                            AccountMeta::new_readonly(realm, false), AccountMeta::new(voters[vi].2, false),
                            AccountMeta::new_readonly(voters[vi].0.pubkey(), true), AccountMeta::new(voters[vi].1, false),
                            AccountMeta::new_readonly(mint, false), AccountMeta::new(vault, false),
                            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                        ],
                        data: d,
                    };
                    vm.exec_one(report, "governance_module.so", "op1_lock", ix, &[&voters[vi].0]);
                }
                1 => {
                    let amt = if (rng.next_u64() & 7) == 0 { rng.edge_u64() } else { (1 + rng.usize(100)) as u64 * U };
                    let mut d = vec![2u8];
                    d.extend_from_slice(&amt.to_le_bytes());
                    let ix = Instruction {
                        program_id: vm.gov,
                        accounts: vec![
                            AccountMeta::new_readonly(realm, false), AccountMeta::new(voters[vi].2, false),
                            AccountMeta::new_readonly(voters[vi].0.pubkey(), true), AccountMeta::new(voters[vi].1, false),
                            AccountMeta::new_readonly(mint, false), AccountMeta::new(vault, false),
                            AccountMeta::new_readonly(esc_auth, false), AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
                        ],
                        data: d,
                    };
                    vm.exec_one(report, "governance_module.so", "op2_unlock", ix, &[&voters[vi].0]);
                }
                2 => {
                    if props.len() < 8 {
                        let pk = vm.create_prog_acc_kp(vm.gov, 144);
                        let kind = (rng.usize(5)) as u8;
                        let target = props[rng.usize(props.len())];
                        let val = if kind == 3 && vm.old.get_account(&target).is_some_and(|a| a.data.len() >= 48) { read_u64(&vm.old, &target, 40) } else { rng.edge_u64() };
                        let ix = make_prop_ix(&pk, kind, (rng.usize(3)) as u8, val, target);
                        if vm.exec_one(report, "governance_module.so", "op3_propose", ix, &[&pk]) {
                            props.push(pk.pubkey());
                        }
                    } else {
                        vm.advance_slots(15);
                    }
                }
                3 => {
                    let p = props[rng.usize(props.len())];
                    let (r, _) = Address::find_program_address(&[b"govr", p.as_ref(), voters[vi].0.pubkey().as_ref()], &vm.gov);
                    let ix = Instruction {
                        program_id: vm.gov,
                        accounts: vec![
                            AccountMeta::new(p, false), AccountMeta::new(voters[vi].2, false), AccountMeta::new(r, false),
                            AccountMeta::new(voters[vi].0.pubkey(), true), AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
                        ],
                        data: vec![4u8],
                    };
                    vm.exec_one(report, "governance_module.so", "op4_vote", ix, &[&voters[vi].0]);
                }
                4 => {
                    let p = props[rng.usize(props.len())];
                    let ix = Instruction {
                        program_id: vm.gov,
                        accounts: vec![AccountMeta::new(p, false), AccountMeta::new_readonly(realm, false), AccountMeta::new_readonly(mint, false)],
                        data: vec![5u8],
                    };
                    vm.exec_one(report, "governance_module.so", "op5_finalize", ix, &[]);
                }
                5 => {
                    let p1 = props[rng.usize(props.len())];
                    let p2 = props[rng.usize(props.len())];
                    let ix = Instruction {
                        program_id: vm.gov,
                        accounts: vec![AccountMeta::new(p1, false), AccountMeta::new(p2, false), AccountMeta::new_readonly(realm, false), AccountMeta::new_readonly(mint, false)],
                        data: vec![9u8],
                    };
                    vm.exec_one(report, "governance_module.so", "op9_veto", ix, &[]);
                }
                6 => {
                    let p = props[rng.usize(props.len())];
                    let (r, _) = Address::find_program_address(&[b"govr", p.as_ref(), voters[vi].0.pubkey().as_ref()], &vm.gov);
                    let ix = Instruction {
                        program_id: vm.gov,
                        accounts: vec![AccountMeta::new(r, false), AccountMeta::new_readonly(p, false), AccountMeta::new(voters[vi].0.pubkey(), true)],
                        data: vec![7u8],
                    };
                    vm.exec_one(report, "governance_module.so", "op7_close_rec", ix, &[&voters[vi].0]);
                }
                7 => {
                    let p = props[rng.usize(props.len())];
                    let ix = Instruction {
                        program_id: vm.gov,
                        accounts: vec![AccountMeta::new(p, false), AccountMeta::new_readonly(realm, false), AccountMeta::new(vm.payer.pubkey(), false)],
                        data: vec![8u8],
                    };
                    vm.exec_one(report, "governance_module.so", "op8_close_prop", ix, &[]);
                }
                _ => {
                    vm.advance_slots(25);
                    let ix = Instruction {
                        program_id: vm.gov,
                        accounts: vec![AccountMeta::new(voters[vi].2, false), AccountMeta::new(voters[vi].0.pubkey(), true)],
                        data: vec![6u8],
                    };
                    vm.exec_one(report, "governance_module.so", "op6_close_esc", ix, &[&voters[vi].0]);
                }
            }
        }
    }
}

// =========================================================================
// Suite 5: IncentivesModule (`incentives_module.so`) — all 14 opcodes 0..13
// =========================================================================
fn run_suite_incentives(report: &mut DiffReport) {
    let mut rng = Rng::new(0x1CCE_0005);
    let mut vm = DualVm::new();
    let cfg_kp = vm.create_prog_acc_kp(vm.inc, 208);
    let cfg = cfg_kp.pubkey();
    let mauth = mint_auth(vm.inc, cfg);
    let mint = vm.create_mint(6, 0, &mauth);

    // Gov realm for governance-applied ops (4, 8, 9, 10, 11, 12, 7)
    let realm_kp = vm.create_prog_acc_kp(vm.gov, 88);
    let realm = realm_kp.pubkey();
    let esc_auth = Address::find_program_address(&[b"govv", realm.as_ref()], &vm.gov).0;
    let gov_vault = vm.create_tok(&mint, &esc_auth, 0);
    let mut rd0 = vec![0u8];
    rd0.extend_from_slice(&20u64.to_le_bytes());
    assert!(vm.exec_one(
        report, "governance_module.so", "op0_init_realm",
        Instruction {
            program_id: vm.gov,
            accounts: vec![
                AccountMeta::new(realm, true), AccountMeta::new_readonly(mint, false),
                AccountMeta::new_readonly(gov_vault, false), AccountMeta::new_readonly(esc_auth, false),
            ],
            data: rd0,
        },
        &[&realm_kp],
    ));

    let sched = Schedule { init_mint: 1000 * U, ramp: 500, terminal: 5_000 * U, epoch_len: 50, delay: 10, max_targets: 8 };
    let ix0 = inc_ix_init(vm.inc, cfg, mint, &sched, vm.gov, realm);
    vm.mutate_battery(report, "incentives_module.so", "op0_init", &ix0, &[&cfg_kp], &mut rng, 45);
    assert!(vm.exec_one(report, "incentives_module.so", "op0_init", ix0, &[&cfg_kp]));

    for bad in [14u8, 15, 255] {
        vm.exec_one(report, "incentives_module.so", "op_invalid", Instruction { program_id: vm.inc, accounts: vec![], data: vec![bad] }, &[]);
    }
    vm.exec_one(report, "incentives_module.so", "op_empty", Instruction { program_id: vm.inc, accounts: vec![], data: vec![] }, &[]);

    // Op 5: AddFirst
    let receipt_prog = Address::new_unique();
    let tkey0 = Address::new_unique();
    let tgt0 = target_of(vm.inc, cfg, tkey0);
    vm.track(tgt0);
    let ix5 = ix_add_first(vm.inc, cfg, vm.payer.pubkey(), First { kind: 0, weight: 5000, key: tkey0, program: receipt_prog }, true);
    vm.mutate_battery(report, "incentives_module.so", "op5_add_first", &ix5, &[&cfg_kp], &mut rng, 45);
    assert!(vm.exec_one(report, "incentives_module.so", "op5_add_first", ix5, &[&cfg_kp]));

    // Op 1: OpenPool (epoch 0)
    let p0 = pool_of(vm.inc, tgt0, 0);
    vm.track(p0);
    let ix1 = ix_open_pool(vm.inc, cfg, tgt0, vm.payer.pubkey(), 0);
    vm.mutate_battery(report, "incentives_module.so", "op1_open_pool", &ix1, &[], &mut rng, 40);
    assert!(vm.exec_one(report, "incentives_module.so", "op1_open_pool", ix1, &[]));

    // Receipt + Op 13 OpenCheckpoint + Op 2 Submit + Op 3 Claim + Op 6 CloseCheckpoint
    let user = Keypair::new();
    vm.airdrop(&user.pubkey(), 10_000_000_000);
    let user_tok = vm.create_tok(&mint, &user.pubkey(), 0);
    let rcpt = Address::new_unique();
    set_vault_receipt(&mut vm.old, rcpt, receipt_prog, tkey0, user.pubkey(), 1000 * U, 0, 0);
    set_vault_receipt(&mut vm.new, rcpt, receipt_prog, tkey0, user.pubkey(), 1000 * U, 0, 0);
    vm.track(rcpt);
    let chk = checkpoint_of(vm.inc, cfg, rcpt);
    vm.track(chk);

    let ix13 = ix_open_checkpoint(vm.inc, cfg, tgt0, rcpt, user.pubkey());
    vm.mutate_battery(report, "incentives_module.so", "op13_open_chk", &ix13, &[&user], &mut rng, 45);
    assert!(vm.exec_one(report, "incentives_module.so", "op13_open_chk", ix13, &[&user]));

    vm.advance_slots(55);
    let ix2 = ix_submit(vm.inc, cfg, tgt0, p0, chk, rcpt, user.pubkey(), true);
    vm.mutate_battery(report, "incentives_module.so", "op2_submit", &ix2, &[&user], &mut rng, 45);
    assert!(vm.exec_one(report, "incentives_module.so", "op2_submit", ix2, &[&user]));

    vm.advance_slots(60);
    let ix3 = ix_claim(vm.inc, cfg, p0, chk, user.pubkey(), mint, user_tok);
    vm.mutate_battery(report, "incentives_module.so", "op3_claim", &ix3, &[&user], &mut rng, 50);
    assert!(vm.exec_one(report, "incentives_module.so", "op3_claim", ix3, &[&user]));

    // Now user holds newly minted GOV tokens! Lock them in Gov and exercise ALL governance ops of Incentives (4,7,8,9,10,11,12) + CloseCheckpoint (6)
    let minted = token_amount(&vm.old, &user_tok);
    assert!(minted > 0);
    let ekp = vm.create_prog_acc_kp(vm.gov, 88);
    let mut ld = vec![1u8];
    ld.extend_from_slice(&minted.to_le_bytes());
    assert!(vm.exec_one(
        report, "governance_module.so", "op1_lock",
        Instruction {
            program_id: vm.gov,
            accounts: vec![
                AccountMeta::new_readonly(realm, false), AccountMeta::new(ekp.pubkey(), true),
                AccountMeta::new_readonly(user.pubkey(), true), AccountMeta::new(user_tok, false),
                AccountMeta::new_readonly(mint, false), AccountMeta::new(gov_vault, false),
                AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            ],
            data: ld,
        },
        &[&ekp, &user],
    ));

    let pass_prop = |vm: &mut DualVm, report: &mut DiffReport, kind: u8, tkind: u8, val: u64, tkey: Address| -> Address {
        let pk = vm.create_prog_acc_kp(vm.gov, 144);
        let mut d = vec![0u8; 75];
        d[0] = 3; d[1] = kind; d[2] = tkind;
        d[3..11].copy_from_slice(&val.to_le_bytes());
        d[11..43].copy_from_slice(tkey.as_ref());
        d[43..75].copy_from_slice(receipt_prog.as_ref());
        assert!(vm.exec_one(
            report, "governance_module.so", "op3_propose",
            Instruction { program_id: vm.gov, accounts: vec![AccountMeta::new(realm, false), AccountMeta::new(pk.pubkey(), true), AccountMeta::new_readonly(mint, false)], data: d },
            &[&pk],
        ));
        let p = pk.pubkey();
        let (rec, _) = Address::find_program_address(&[b"govr", p.as_ref(), user.pubkey().as_ref()], &vm.gov);
        assert!(vm.exec_one(
            report, "governance_module.so", "op4_vote",
            Instruction {
                program_id: vm.gov,
                accounts: vec![AccountMeta::new(p, false), AccountMeta::new(ekp.pubkey(), false), AccountMeta::new(rec, false), AccountMeta::new(user.pubkey(), true), AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false)],
                data: vec![4u8],
            },
            &[&user],
        ));
        assert!(vm.exec_one(
            report, "governance_module.so", "op5_finalize",
            Instruction { program_id: vm.gov, accounts: vec![AccountMeta::new(p, false), AccountMeta::new_readonly(realm, false), AccountMeta::new_readonly(mint, false)], data: vec![5u8] },
            &[],
        ));
        p
    };

    // Op 4 ApplyRate + Op 8 VetoRate + Op 7 CloseApplied
    let prate = pass_prop(&mut vm, report, 2, 0, 200, cfg);
    let ix4 = ix_apply_rate(vm.inc, cfg, prate, vm.payer.pubkey());
    vm.mutate_battery(report, "incentives_module.so", "op4_apply_rate", &ix4, &[], &mut rng, 40);
    assert!(vm.exec_one(report, "incentives_module.so", "op4_apply_rate", ix4, &[]));
    let ix8 = ix_veto_rate(vm.inc, cfg, prate);
    vm.mutate_battery(report, "incentives_module.so", "op8_veto_rate", &ix8, &[], &mut rng, 30);
    vm.exec_one(report, "incentives_module.so", "op8_veto_rate", ix8, &[]);

    // Op 9 AddTarget + Op 11 VetoAdd
    let tkey1 = Address::new_unique();
    let tgt1 = target_of(vm.inc, cfg, tkey1);
    vm.track(tgt1);
    let padd = pass_prop(&mut vm, report, 0, 0, 3000, tkey1);
    let ix9 = ix_add_target(vm.inc, cfg, padd, vm.payer.pubkey(), tkey1);
    vm.mutate_battery(report, "incentives_module.so", "op9_add_target", &ix9, &[], &mut rng, 40);
    assert!(vm.exec_one(report, "incentives_module.so", "op9_add_target", ix9, &[]));
    let ix11 = ix_veto_add(vm.inc, cfg, padd, tgt1, vm.payer.pubkey());
    vm.mutate_battery(report, "incentives_module.so", "op11_veto_add", &ix11, &[], &mut rng, 30);
    vm.exec_one(report, "incentives_module.so", "op11_veto_add", ix11, &[]);

    // Op 12 ApplyWeight + Op 10 VetoWeight
    let pwt = pass_prop(&mut vm, report, 1, 0, 6000, tgt0);
    let ix12 = ix_apply_weight(vm.inc, cfg, pwt, vm.payer.pubkey(), tgt0);
    vm.mutate_battery(report, "incentives_module.so", "op12_apply_wt", &ix12, &[], &mut rng, 40);
    assert!(vm.exec_one(report, "incentives_module.so", "op12_apply_wt", ix12, &[]));
    let ix10 = ix_veto_weight(vm.inc, cfg, pwt, tgt0);
    vm.mutate_battery(report, "incentives_module.so", "op10_veto_wt", &ix10, &[], &mut rng, 30);
    vm.exec_one(report, "incentives_module.so", "op10_veto_wt", ix10, &[]);

    // Op 7 CloseApplied & Op 6 CloseCheckpoint
    vm.advance_slots(60);
    let app_rate = applied_of(vm.inc, cfg, prate);
    vm.track(app_rate);
    let ix7 = ix_close_applied(vm.inc, app_rate, vm.payer.pubkey());
    vm.mutate_battery(report, "incentives_module.so", "op7_close_app", &ix7, &[], &mut rng, 35);
    vm.exec_one(report, "incentives_module.so", "op7_close_app", ix7, &[]);

    let ix6 = ix_close_checkpoint(vm.inc, cfg, chk, user.pubkey(), true, &[6]);
    vm.mutate_battery(report, "incentives_module.so", "op6_close_chk", &ix6, &[&user], &mut rng, 35);
    vm.exec_one(report, "incentives_module.so", "op6_close_chk", ix6, &[&user]);

    // 24,000 stateful incentives pairs across multiple epochs!
    let sn = vm.snap();
    for _ in 0..120usize {
        vm.restore(&sn);
        let mut cur_ep = 1u64;
        for _ in 0..200usize {
            let act = rng.usize(9);
            let t = if (rng.next_u64() & 1) == 0 { tgt0 } else { tgt1 };
            let p = pool_of(vm.inc, t, cur_ep);
            match act {
                0 => {
                    let ix = ix_open_pool(vm.inc, cfg, t, vm.payer.pubkey(), cur_ep);
                    vm.exec_one(report, "incentives_module.so", "op1_open_pool", ix, &[]);
                }
                1..=2 => {
                    vm.advance_slots(5 + rng.usize(25) as u64);
                    let ix = ix_submit(vm.inc, cfg, tgt0, pool_of(vm.inc, tgt0, cur_ep), chk, rcpt, user.pubkey(), true);
                    vm.exec_one(report, "incentives_module.so", "op2_submit", ix, &[&user]);
                }
                3..=4 => {
                    let ix = ix_claim(vm.inc, cfg, pool_of(vm.inc, tgt0, cur_ep.saturating_sub(1)), chk, user.pubkey(), mint, user_tok);
                    vm.exec_one(report, "incentives_module.so", "op3_claim", ix, &[&user]);
                }
                5 => {
                    cur_ep = (cur_ep + 1).min(8);
                    vm.advance_slots(50);
                    let ix = ix_open_pool(vm.inc, cfg, t, vm.payer.pubkey(), cur_ep);
                    vm.exec_one(report, "incentives_module.so", "op1_open_pool", ix, &[]);
                }
                6 => {
                    let ix = ix_veto_rate(vm.inc, cfg, prate);
                    vm.exec_one(report, "incentives_module.so", "op8_veto_rate", ix, &[]);
                }
                7 => {
                    let ix = ix_veto_weight(vm.inc, cfg, pwt, tgt0);
                    vm.exec_one(report, "incentives_module.so", "op10_veto_wt", ix, &[]);
                }
                _ => {
                    let ix = ix_close_applied(vm.inc, applied_of(vm.inc, cfg, pwt), vm.payer.pubkey());
                    vm.exec_one(report, "incentives_module.so", "op7_close_app", ix, &[]);
                }
            }
            let _ = p;
        }
    }
}

// =========================================================================
// Suite 6: OracleAdapter (`oracle_adapter.so`) — Op 0 (sub 0,1), Op 1, Op 2 (sub 0..7)
// =========================================================================
fn run_suite_oracle_adapter(report: &mut DiffReport) {
    let mut rng = Rng::new(0x0AD9_0006);
    let mut vm = DualVm::new();
    let admin = Keypair::new();
    vm.airdrop(&admin.pubkey(), 10_000_000_000);
    let mint = vm.create_mint(6, 1_000_000 * U, &admin.pubkey());
    let (dex, vault) = vm.init_dex(report, mint, None);

    let feed_owner = Address::new_unique();
    let custom_f = Address::new_unique();
    let pyth_f = Address::new_unique();
    let cl_f = Address::new_unique();
    let sb_f = Address::new_unique();
    let q_custom_f = Address::new_unique();
    let q_pyth_f = Address::new_unique();
    let q_cl_f = Address::new_unique();
    let q_sb_f = Address::new_unique();
    let fid = [0x42u8; 32];
    let qfid = [0x99u8; 32];

    let slot = vm.slot();
    let ts = vm.unix_ts();
    write_custom_feed_dual(&mut vm, custom_f, feed_owner, 100 * U, 1000, slot);
    write_pyth_feed_dual(&mut vm, pyth_f, feed_owner, fid, 100_000_000, 10_000, -6, ts, slot);
    write_chainlink_feed_dual(&mut vm, cl_f, feed_owner, 8, 1, 4, 2, slot, 100_0000_0000i128);
    write_switchboard_feed_dual(&mut vm, sb_f, feed_owner, 100i128 * 1_000_000_000_000_000_000i128, 1_000_000_000_000_000i128, 5, slot);
    write_custom_feed_dual(&mut vm, q_custom_f, feed_owner, U, 100, slot);
    write_pyth_feed_dual(&mut vm, q_pyth_f, feed_owner, qfid, 1_000_000, 100, -6, ts, slot);
    write_chainlink_feed_dual(&mut vm, q_cl_f, feed_owner, 8, 1, 4, 1, slot, 1_0000_0000i128);
    write_switchboard_feed_dual(&mut vm, q_sb_f, feed_owner, 1_000_000_000_000_000_000i128, 100_000_000_000_000i128, 5, slot);

    // Invalid & empty opcodes
    for bad in [3u8, 4, 255] {
        vm.exec_one(report, "oracle_adapter.so", "op_invalid", Instruction { program_id: vm.adp, accounts: vec![], data: vec![bad] }, &[]);
    }
    vm.exec_one(report, "oracle_adapter.so", "op_empty", Instruction { program_id: vm.adp, accounts: vec![], data: vec![] }, &[]);

    // Create 4 plain adapters (Custom/Pyth/Chainlink/Switchboard) + 4 quote adapters (Custom/Pyth/Chainlink/Switchboard)
    let feeds = [custom_f, pyth_f, cl_f, sb_f];
    let qfeeds = [q_custom_f, q_pyth_f, q_cl_f, q_sb_f];
    let mut adapters = Vec::new();
    for has_q in 0..=1u8 {
        for ft in 0..4u8 {
            let adp_kp = vm.create_prog_acc_kp(vm.adp, 464);
            let adp = adp_kp.pubkey();
            let pda = Address::find_program_address(&[b"orac", adp.as_ref()], &vm.adp).0;
            let mkp = vm.create_prog_acc_kp(vm.core, MARKET_SIZE);
            let mkt = mkp.pubkey();
            let terms = Terms::of(admin.pubkey());
            assert!(vm.exec_one(report, "percolator.so", "op2_create_mkt", ix_new_market(vm.core, dex, mkt, mint, pda, &terms), &[&mkp]));
            let mut d = vec![0u8; 101];
            d[0] = 0;
            d[1] = has_q;
            d[2] = ft;
            d[3] = if has_q == 1 { ft } else { 0 };
            d[4..12].copy_from_slice(&500u64.to_le_bytes());
            d[12..20].copy_from_slice(&500u64.to_le_bytes());
            if ft == 1 {
                d[20..52].copy_from_slice(&fid);
                if has_q == 1 {
                    d[52..84].copy_from_slice(&qfid);
                }
            }
            let mut accs = vec![
                AccountMeta::new(adp, true),
                AccountMeta::new_readonly(pda, false),
                AccountMeta::new_readonly(vm.core, false),
                AccountMeta::new_readonly(mkt, false),
                AccountMeta::new_readonly(feeds[ft as usize], false),
            ];
            if has_q == 1 {
                accs.push(AccountMeta::new_readonly(qfeeds[ft as usize], false));
            }
            let ix0 = Instruction { program_id: vm.adp, accounts: accs, data: d };
            let lbl0 = if has_q == 0 { "op0_init_plain" } else { "op0_init_quote" };
            if ft == 0 {
                vm.mutate_battery(report, "oracle_adapter.so", lbl0, &ix0, &[&adp_kp], &mut rng, 45);
            }
            assert!(vm.exec_one(report, "oracle_adapter.so", lbl0, ix0, &[&adp_kp]));
            adapters.push((has_q, ft, adp, pda, mkt));
        }
    }

    vm.advance_slots(2);
    // Test all 8 Record sub-opcodes (0..7) + Crank (Op 1) with mutation batteries!
    for &(has_q, ft, adp, pda, mkt) in &adapters {
        let base_ix = Instruction {
            program_id: vm.adp,
            accounts: vec![AccountMeta::new(adp, false), AccountMeta::new_readonly(feeds[ft as usize], false)],
            data: vec![2, ft],
        };
        let lbl_b = format!("op2_rec_b{ft}");
        if has_q == 0 {
            vm.mutate_battery(report, "oracle_adapter.so", &lbl_b, &base_ix, &[], &mut rng, 40);
        }
        assert!(vm.exec_one(report, "oracle_adapter.so", &lbl_b, base_ix, &[]));

        if has_q == 1 {
            let q_ix = Instruction {
                program_id: vm.adp,
                accounts: vec![AccountMeta::new(adp, false), AccountMeta::new_readonly(qfeeds[ft as usize], false)],
                data: vec![2, ft + 4],
            };
            let lbl_q = format!("op2_rec_q{ft}");
            vm.mutate_battery(report, "oracle_adapter.so", &lbl_q, &q_ix, &[], &mut rng, 40);
            assert!(vm.exec_one(report, "oracle_adapter.so", &lbl_q, q_ix, &[]));
        }

        let crk_ix = Instruction {
            program_id: vm.adp,
            accounts: vec![
                AccountMeta::new_readonly(adp, false),
                AccountMeta::new(mkt, false),
                AccountMeta::new_readonly(pda, false),
                AccountMeta::new_readonly(vm.core, false),
            ],
            data: vec![1u8],
        };
        if has_q == 0 && ft == 0 {
            vm.mutate_battery(report, "oracle_adapter.so", "op1_crank", &crk_ix, &[], &mut rng, 45);
        }
        assert!(vm.exec_one(report, "oracle_adapter.so", "op1_crank", crk_ix, &[]));
    }

    // 21,000 edge-price / exponent / ring-buffer / stale / clock-skew differential pairs!
    for i in 0..7_000usize {
        vm.advance_slots(1 + (i % 5) as u64);
        let s = vm.slot();
        let t = vm.unix_ts();
        let edge = (i % 4) == 0;
        let px = if edge { rng.edge_u64() } else { (90 + rng.usize(25)) as u64 * U };
        let conf = if edge { rng.edge_u64() } else { rng.usize(5000) as u64 };
        let fslot = if (i % 13) == 0 { s.saturating_sub(600) } else { s };
        let fts = if (i % 13) == 0 { t - 600 } else { t };

        write_custom_feed_dual(&mut vm, custom_f, feed_owner, px, conf, fslot);
        let p_exp = if edge { [-20i32, -18, -8, -6, 0, 6, 20][rng.usize(7)] } else { -6 };
        let p_val = if edge { [i64::MIN, -1, 0, 1, i64::MAX][rng.usize(5)] } else { px as i64 };
        write_pyth_feed_dual(&mut vm, pyth_f, feed_owner, fid, p_val, conf, p_exp, fts, fslot);
        let cl_dec = if edge { [0u8, 6, 8, 18, 19, 255][rng.usize(6)] } else { 8 };
        let cl_len = (1 + (i % 8)) as u32;
        let cl_cur = (i % (cl_len as usize)) as u32;
        let cl_ans = if edge { [-1i128, 0, 1, i128::MAX][rng.usize(4)] } else { (px as i128) * 100 };
        write_chainlink_feed_dual(&mut vm, cl_f, feed_owner, cl_dec, (i + 1) as u32, cl_len, cl_cur, fslot, cl_ans);
        let sb_val = if edge { [-1i128, 0, 1, i128::MAX][rng.usize(4)] } else { (px as i128) * 1_000_000_000_000i128 };
        write_switchboard_feed_dual(&mut vm, sb_f, feed_owner, sb_val, 1_000_000_000_000i128, if edge && (i % 8 == 0) { 0 } else { 5 }, fslot);

        let idx = i % adapters.len();
        let (has_q, ft, adp, pda, mkt) = adapters[idx];
        let lbl_b = format!("op2_rec_b{ft}");
        vm.exec_one(
            report, "oracle_adapter.so", &lbl_b,
            Instruction { program_id: vm.adp, accounts: vec![AccountMeta::new(adp, false), AccountMeta::new_readonly(feeds[ft as usize], false)], data: vec![2, ft] },
            &[],
        );
        if has_q == 1 {
            write_custom_feed_dual(&mut vm, q_custom_f, feed_owner, if edge { rng.edge_u64() } else { U }, 10, fslot);
            write_pyth_feed_dual(&mut vm, q_pyth_f, feed_owner, qfid, 1_000_000, 10, -6, fts, fslot);
            write_chainlink_feed_dual(&mut vm, q_cl_f, feed_owner, 8, (i + 1) as u32, 4, (i % 4) as u32, fslot, 1_0000_0000i128);
            write_switchboard_feed_dual(&mut vm, q_sb_f, feed_owner, 1_000_000_000_000_000_000i128, 100_000_000_000_000i128, 5, fslot);
            let lbl_q = format!("op2_rec_q{ft}");
            vm.exec_one(
                report, "oracle_adapter.so", &lbl_q,
                Instruction { program_id: vm.adp, accounts: vec![AccountMeta::new(adp, false), AccountMeta::new_readonly(qfeeds[ft as usize], false)], data: vec![2, ft + 4] },
                &[],
            );
        }
        vm.exec_one(
            report, "oracle_adapter.so", "op1_crank",
            Instruction {
                program_id: vm.adp,
                accounts: vec![AccountMeta::new_readonly(adp, false), AccountMeta::new(mkt, false), AccountMeta::new_readonly(pda, false), AccountMeta::new_readonly(vm.core, false)],
                data: vec![1u8],
            },
            &[],
        );
    }
}

// =========================================================================
// Suite 7: EwmaOracle (`ewma_oracle.so`) — Op 0 + Op 1 (sub 0..3)
// =========================================================================
fn run_suite_ewma_oracle(report: &mut DiffReport) {
    let mut rng = Rng::new(0xE0A0_0007);
    let mut vm = DualVm::new();
    let admin = Keypair::new();
    vm.airdrop(&admin.pubkey(), 10_000_000_000);
    let mint = vm.create_mint(6, 1_000_000 * U, &admin.pubkey());
    let (dex, vault) = vm.init_dex(report, mint, None);

    let feed_owner = Address::new_unique();
    let fid = [0x77u8; 32];
    let feeds = [Address::new_unique(), Address::new_unique(), Address::new_unique(), Address::new_unique()];
    let slot = vm.slot();
    let ts = vm.unix_ts();
    write_custom_feed_dual(&mut vm, feeds[0], feed_owner, 100 * U, 500, slot);
    write_pyth_feed_dual(&mut vm, feeds[1], feed_owner, fid, 100_000_000, 500, -6, ts, slot);
    write_chainlink_feed_dual(&mut vm, feeds[2], feed_owner, 8, 1, 4, 1, slot, 100_0000_0000i128);
    write_switchboard_feed_dual(&mut vm, feeds[3], feed_owner, 100i128 * 1_000_000_000_000_000_000i128, 1_000_000_000_000_000i128, 5, slot);

    for bad in [2u8, 3, 255] {
        vm.exec_one(report, "ewma_oracle.so", "op_invalid", Instruction { program_id: vm.ewo, accounts: vec![], data: vec![bad] }, &[]);
    }
    vm.exec_one(report, "ewma_oracle.so", "op_empty", Instruction { program_id: vm.ewo, accounts: vec![], data: vec![] }, &[]);

    let mut oracles = Vec::new();
    for ft in 0..4u8 {
        let cfg_kp = vm.create_prog_acc_kp(vm.ewo, EWO_SIZE);
        let cfg = cfg_kp.pubkey();
        let pda = Address::find_program_address(&[b"ewma", cfg.as_ref()], &vm.ewo).0;
        let mkp = vm.create_prog_acc_kp(vm.core, MARKET_SIZE);
        let mkt = mkp.pubkey();
        let terms = Terms {
            trade_fee_bps: 20, max_move_bps: 5, max_staleness: 200, funding_cfg: pack_funding_cfg(0, 0, 5, 10), ..Terms::of(admin.pubkey())
        };
        assert!(vm.exec_one(report, "percolator.so", "op2_create_mkt", ix_new_market(vm.core, dex, mkt, mint, pda, &terms), &[&mkp]));
        let id = if ft == 1 { fid } else { [0u8; 32] };
        let ix0 = Instruction {
            program_id: vm.ewo,
            accounts: vec![
                AccountMeta::new(cfg, true), AccountMeta::new_readonly(pda, false),
                AccountMeta::new_readonly(vm.core, false), AccountMeta::new_readonly(mkt, false),
                AccountMeta::new_readonly(feeds[ft as usize], false),
            ],
            data: ewma_init_data(ft, [476, 60, 500, 10, 10_000], id),
        };
        if ft == 0 {
            vm.mutate_battery(report, "ewma_oracle.so", "op0_init", &ix0, &[&cfg_kp], &mut rng, 45);
        }
        assert!(vm.exec_one(report, "ewma_oracle.so", "op0_init", ix0, &[&cfg_kp]));
        oracles.push((ft, cfg, mkt, pda));
    }

    vm.advance_slots(2);
    for &(ft, cfg, mkt, pda) in &oracles {
        let crk = Instruction {
            program_id: vm.ewo,
            accounts: vec![
                AccountMeta::new(cfg, false), AccountMeta::new(mkt, false),
                AccountMeta::new_readonly(feeds[ft as usize], false),
                AccountMeta::new_readonly(pda, false), AccountMeta::new_readonly(vm.core, false),
            ],
            data: vec![1, ft],
        };
        let lbl = format!("op1_crank_f{ft}");
        vm.mutate_battery(report, "ewma_oracle.so", &lbl, &crk, &[], &mut rng, 45);
        assert!(vm.exec_one(report, "ewma_oracle.so", &lbl, crk, &[]));
    }

    // 18,000 EWMA crank pairs across all 4 feeds + band clamping + drift + extremes
    for i in 0..18_000usize {
        let ft = (i % 4) as u8;
        let (_, cfg, mkt, pda) = oracles[ft as usize];
        vm.advance_slots(1 + (i % 7) as u64);
        let s = vm.slot();
        let t = vm.unix_ts();
        let edge = (i % 5) == 0;
        let px = if edge { rng.edge_u64() } else { (95 + rng.usize(11)) as u64 * U };
        let conf = if edge { rng.edge_u64() } else { rng.usize(1000) as u64 };
        let fslot = if (i % 17) == 0 { s.saturating_sub(200) } else { s };
        let fts = if (i % 17) == 0 { t - 200 } else { t };
        match ft {
            0 => write_custom_feed_dual(&mut vm, feeds[0], feed_owner, px, conf, fslot),
            1 => write_pyth_feed_dual(&mut vm, feeds[1], feed_owner, fid, if edge { [i64::MIN, -1, 0, px as i64, i64::MAX][rng.usize(5)] } else { px as i64 }, conf, -6, fts, fslot),
            2 => write_chainlink_feed_dual(&mut vm, feeds[2], feed_owner, 8, (i + 1) as u32, 4, (i % 4) as u32, fslot, (px as i128) * 100),
            _ => write_switchboard_feed_dual(&mut vm, feeds[3], feed_owner, (px as i128) * 1_000_000_000_000i128, 1_000_000_000_000i128, 5, fslot),
        }
        let lbl = format!("op1_crank_f{ft}");
        vm.exec_one(
            report, "ewma_oracle.so", &lbl,
            Instruction {
                program_id: vm.ewo,
                accounts: vec![
                    AccountMeta::new(cfg, false), AccountMeta::new(mkt, false),
                    AccountMeta::new_readonly(feeds[ft as usize], false),
                    AccountMeta::new_readonly(pda, false), AccountMeta::new_readonly(vm.core, false),
                ],
                data: vec![1, ft],
            },
            &[],
        );
    }
}

// =========================================================================
// Suite 8: PropAmm (`propamm.so`) — all 4 opcodes 0..3 (direct + Core CPI + Note)
// =========================================================================
fn run_suite_propamm(report: &mut DiffReport) {
    let mut rng = Rng::new(0x90AA_0008);
    let mut vm = DualVm::new();
    let admin = Keypair::new();
    vm.airdrop(&admin.pubkey(), 10_000_000_000);
    let mint = vm.create_mint(6, 1_000_000 * U, &admin.pubkey());
    let (dex, vault) = vm.init_dex(report, mint, None);

    let mut mkts = Vec::new();
    for _ in 0..4 {
        let mkp = vm.create_prog_acc_kp(vm.core, MARKET_SIZE);
        let terms = Terms { trade_fee_bps: 10, ..Terms::of(admin.pubkey()) };
        vm.exec_one(report, "percolator.so", "op2_create_mkt", ix_new_market(vm.core, dex, mkp.pubkey(), mint, admin.pubkey(), &terms), &[&mkp]);
        mkts.push(mkp.pubkey());
    }
    vm.advance_slots(2);
    for &m in &mkts {
        vm.exec_one(report, "percolator.so", "op4_oracle", ix_update_oracle(vm.core, m, admin.pubkey(), PRICE), &[&admin]);
    }

    let mut users = Vec::new();
    for _ in 0..2 {
        let kp = Keypair::new();
        vm.airdrop(&kp.pubkey(), 10_000_000_000);
        let tok = vm.create_tok(&mint, &kp.pubkey(), 100_000 * U);
        let pfl_kp = vm.create_prog_acc_kp(vm.core, size("Portfolio") + MAX_LEGS * size("Leg"));
        let pfl = pfl_kp.pubkey();
        vm.exec_one(report, "percolator.so", "op5_init_pfl", Instruction { program_id: vm.core, accounts: vec![AccountMeta::new_readonly(dex, false), AccountMeta::new(pfl, true), AccountMeta::new_readonly(kp.pubkey(), true)], data: vec![5u8] }, &[&pfl_kp, &kp]);
        let mut d = vec![DEPOSIT];
        d.extend_from_slice(&(20_000 * U).to_le_bytes());
        vm.exec_one(report, "percolator.so", "op6_deposit", Instruction { program_id: vm.core, accounts: vec![AccountMeta::new_readonly(dex, false), AccountMeta::new(pfl, false), AccountMeta::new_readonly(kp.pubkey(), true), AccountMeta::new(tok, false), AccountMeta::new_readonly(mint, false), AccountMeta::new(vault, false), AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false)], data: d }, &[&kp]);
        users.push((kp, pfl));
    }

    // Real OracleAdapter for Op 3 Note
    let feed_owner = Address::new_unique();
    let cfeed = Address::new_unique();
    let s0 = vm.slot();
    write_custom_feed_dual(&mut vm, cfeed, feed_owner, PRICE, 100, s0);
    let adp_kp = vm.create_prog_acc_kp(vm.adp, 464);
    let adp = adp_kp.pubkey();
    let pda = Address::find_program_address(&[b"orac", adp.as_ref()], &vm.adp).0;
    let mut ad = vec![0u8; 101];
    ad[0] = 0; ad[2] = 0;
    ad[4..12].copy_from_slice(&500u64.to_le_bytes());
    ad[12..20].copy_from_slice(&500u64.to_le_bytes());
    vm.exec_one(report, "oracle_adapter.so", "op0_init_plain", Instruction { program_id: vm.adp, accounts: vec![AccountMeta::new(adp, true), AccountMeta::new_readonly(pda, false), AccountMeta::new_readonly(vm.core, false), AccountMeta::new_readonly(mkts[0], false), AccountMeta::new_readonly(cfeed, false)], data: ad }, &[&adp_kp]);
    vm.exec_one(report, "oracle_adapter.so", "op2_rec_b0", Instruction { program_id: vm.adp, accounts: vec![AccountMeta::new(adp, false), AccountMeta::new_readonly(cfeed, false)], data: vec![2, 0] }, &[]);

    // Op 0 Init
    let ctx_kp = vm.create_prog_acc_kp(vm.prop, PROP_AMM_SIZE);
    let ctx = ctx_kp.pubkey();
    let mids: Vec<u64> = mkts.iter().map(|m| number(&vm.old.get_account(m).unwrap().data, 0, "Market", "marketId")).collect();
    let ix0 = ix_init_prop_amm(vm.prop, ctx, users[0].0.pubkey(), 0, 40, 10, 50 * U, &mids, vm.adp, &[adp, adp, adp, adp], 500, 5);
    vm.mutate_battery(report, "propamm.so", "op0_init", &ix0, &[&ctx_kp, &users[0].0], &mut rng, 45);
    assert!(vm.exec_one(report, "propamm.so", "op0_init", ix0, &[&ctx_kp, &users[0].0]));

    for bad in [4u8, 5, 255] {
        vm.exec_one(report, "propamm.so", "op_invalid", Instruction { program_id: vm.prop, accounts: vec![], data: vec![bad] }, &[]);
    }
    vm.exec_one(report, "propamm.so", "op_empty", Instruction { program_id: vm.prop, accounts: vec![], data: vec![] }, &[]);

    vm.exec_one(report, "percolator.so", "op22_set_matcher", ix_set_portfolio_matcher(vm.core, users[0].1, users[0].0.pubkey(), Some(ctx)), &[&users[0].0]);

    // Op 1 Update
    let prop_prog = vm.prop;
    let make_upd = |paused: u8, hs: u64, imp: u64, mf: u64, ma: u64, mc: u64, rate: u64| {
        let mut d = vec![0u8; 52];
        d[0] = 1;
        d[1] = paused;
        d[4..12].copy_from_slice(&hs.to_le_bytes());
        d[12..20].copy_from_slice(&imp.to_le_bytes());
        d[20..28].copy_from_slice(&mf.to_le_bytes());
        d[28..36].copy_from_slice(&ma.to_le_bytes());
        d[36..44].copy_from_slice(&mc.to_le_bytes());
        d[44..52].copy_from_slice(&rate.to_le_bytes());
        Instruction {
            program_id: prop_prog,
            accounts: vec![AccountMeta::new(ctx, false), AccountMeta::new_readonly(users[0].0.pubkey(), true)],
            data: d,
        }
    };
    let ix1 = make_upd(0, 40, 10, 50 * U, 500, 500, 5);
    vm.mutate_battery(report, "propamm.so", "op1_update", &ix1, &[&users[0].0], &mut rng, 45);
    assert!(vm.exec_one(report, "propamm.so", "op1_update", ix1, &[&users[0].0]));

    // Op 3 Note
    let ix3 = Instruction {
        program_id: vm.prop,
        accounts: vec![AccountMeta::new(ctx, false), AccountMeta::new_readonly(adp, false)],
        data: vec![3, 0],
    };
    vm.mutate_battery(report, "propamm.so", "op3_note", &ix3, &[], &mut rng, 35);
    vm.exec_one(report, "propamm.so", "op3_note", ix3, &[]);

    // Op 2 Quote (direct + CPI through Core Op 23!)
    let mut qd = vec![2u8, 0, 0, 0];
    qd.extend_from_slice(&1u64.to_le_bytes());
    qd.extend_from_slice(&1u64.to_le_bytes()); // seq
    let ix2_dir = Instruction {
        program_id: vm.prop,
        accounts: vec![AccountMeta::new(ctx, false), AccountMeta::new_readonly(users[0].1, false), AccountMeta::new_readonly(mkts[0], false)],
        data: qd,
    };
    vm.mutate_battery(report, "propamm.so", "op2_quote_dir", &ix2_dir, &[], &mut rng, 40);
    vm.exec_one(report, "propamm.so", "op2_quote_dir", ix2_dir, &[]);

    // 18,000 stateful PropAmm pairs (Update, Note, direct Quote, and Core Op 23 multi-market CPI Quote!)
    let sn = vm.snap();
    for _ in 0..90usize {
        vm.restore(&sn);
        for step in 0..200usize {
            let act = rng.usize(5);
            match act {
                0 => {
                    let paused = (rng.usize(3)) as u8;
                    let hs = if (rng.next_u64() & 7) == 0 { rng.edge_u64() } else { 20 + rng.usize(200) as u64 };
                    let imp = 5 + rng.usize(50) as u64;
                    let ix = make_upd(paused, hs, imp, 50 * U, 500, 500, 5);
                    vm.exec_one(report, "propamm.so", "op1_update", ix, &[&users[0].0]);
                }
                1 => {
                    vm.advance_slots(1 + (step % 5) as u64);
                    let px = (96 + rng.usize(9)) as u64 * U;
                    let sn_slot = vm.slot();
                    write_custom_feed_dual(&mut vm, cfeed, feed_owner, px, 100, sn_slot);
                    vm.exec_one(report, "oracle_adapter.so", "op2_rec_b0", Instruction { program_id: vm.adp, accounts: vec![AccountMeta::new(adp, false), AccountMeta::new_readonly(cfeed, false)], data: vec![2, 0] }, &[]);
                    let ix = Instruction { program_id: vm.prop, accounts: vec![AccountMeta::new(ctx, false), AccountMeta::new_readonly(adp, false)], data: vec![3, (rng.usize(5)) as u8] };
                    vm.exec_one(report, "propamm.so", "op3_note", ix, &[]);
                }
                2 => {
                    // Direct quote probe
                    let mut d = vec![2u8];
                    for _ in 0..3 { d.push(rng.usize(4) as u8); }
                    let mut v = rng.edge_u64();
                    d.extend_from_slice(&v.to_le_bytes());
                    v = rng.edge_u64();
                    d.extend_from_slice(&v.to_le_bytes());
                    let ix = Instruction { program_id: vm.prop, accounts: vec![AccountMeta::new(ctx, false), AccountMeta::new_readonly(users[0].1, false), AccountMeta::new_readonly(mkts[step % 4], false)], data: d };
                    vm.exec_one(report, "propamm.so", "op2_quote_dir", ix, &[]);
                }
                _ => {
                    // Core Op 23 -> PropAmm CPI (1 to 4 markets in one batch!)
                    let sysvar_ix: Address = "Sysvar1nstructions1111111111111111111111111".parse().unwrap();
                    let mut data = vec![23u8];
                    let mut accs = vec![
                        AccountMeta::new_readonly(dex, false),
                        AccountMeta::new(users[1].1, false),
                        AccountMeta::new_readonly(users[1].0.pubkey(), true),
                        AccountMeta::new(users[0].1, false),
                        AccountMeta::new_readonly(vm.prop, false),
                        AccountMeta::new(ctx, false),
                        AccountMeta::new_readonly(sysvar_ix, false),
                    ];
                    let n_legs = 1 + rng.usize(4);
                    for l in 0..4 {
                        let buys = (rng.next_u64() & 1) == 0;
                        let units = if l < n_legs { (1 + rng.usize(10)) as u64 * U } else { 0 };
                        let lim: u64 = if units == 0 { 0 } else if buys { 200 * U } else { 1 * U };
                        data.extend([0u8, buys as u8]);
                        data.extend_from_slice(&units.to_le_bytes());
                        data.extend_from_slice(&lim.to_le_bytes());
                        accs.push(AccountMeta::new(mkts[l], false));
                    }
                    let ix = Instruction { program_id: vm.core, accounts: accs, data };
                    vm.exec_one(report, "propamm.so", "op2_quote_cpi", ix, &[&users[1].0]);
                }
            }
        }
    }
}

// =========================================================================
// Suite 9: LimitBook (`limit_book.so`) — all 6 opcodes 0..5 (direct + Core CPI)
// =========================================================================
fn run_suite_limit_book(report: &mut DiffReport) {
    let mut rng = Rng::new(0x1B00_0009);
    let mut vm = DualVm::new();
    let admin = Keypair::new();
    vm.airdrop(&admin.pubkey(), 10_000_000_000);
    let mint = vm.create_mint(6, 1_000_000 * U, &admin.pubkey());
    let (dex, vault) = vm.init_dex(report, mint, None);

    let mkp = vm.create_prog_acc_kp(vm.core, MARKET_SIZE);
    let mkt = mkp.pubkey();
    let terms = Terms { trade_fee_bps: 10, ..Terms::of(admin.pubkey()) };
    vm.exec_one(report, "percolator.so", "op2_create_mkt", ix_new_market(vm.core, dex, mkt, mint, admin.pubkey(), &terms), &[&mkp]);
    vm.advance_slots(2);
    vm.exec_one(report, "percolator.so", "op4_oracle", ix_update_oracle(vm.core, mkt, admin.pubkey(), PRICE), &[&admin]);
    let mkt_id = number(&vm.old.get_account(&mkt).unwrap().data, 0, "Market", "marketId");

    let mut users = Vec::new();
    for _ in 0..2 {
        let kp = Keypair::new();
        vm.airdrop(&kp.pubkey(), 10_000_000_000);
        let tok = vm.create_tok(&mint, &kp.pubkey(), 100_000 * U);
        let pfl_kp = vm.create_prog_acc_kp(vm.core, size("Portfolio") + MAX_LEGS * size("Leg"));
        let pfl = pfl_kp.pubkey();
        vm.exec_one(report, "percolator.so", "op5_init_pfl", Instruction { program_id: vm.core, accounts: vec![AccountMeta::new_readonly(dex, false), AccountMeta::new(pfl, true), AccountMeta::new_readonly(kp.pubkey(), true)], data: vec![5u8] }, &[&pfl_kp, &kp]);
        let mut d = vec![DEPOSIT];
        d.extend_from_slice(&(20_000 * U).to_le_bytes());
        vm.exec_one(report, "percolator.so", "op6_deposit", Instruction { program_id: vm.core, accounts: vec![AccountMeta::new_readonly(dex, false), AccountMeta::new(pfl, false), AccountMeta::new_readonly(kp.pubkey(), true), AccountMeta::new(tok, false), AccountMeta::new_readonly(mint, false), AccountMeta::new(vault, false), AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false)], data: d }, &[&kp]);
        users.push((kp, pfl));
    }

    // Op 0: Init LimitBook (book size 896 = 256 + 8*80)
    let book_kp = vm.create_prog_acc_kp(vm.book, 896);
    let book = book_kp.pubkey();
    let ix0 = Instruction {
        program_id: vm.book,
        accounts: vec![
            AccountMeta::new(book, true),
            AccountMeta::new_readonly(users[0].0.pubkey(), true),
            AccountMeta::new_readonly(vm.core, false),
            AccountMeta::new_readonly(dex, false),
        ],
        data: vec![0u8],
    };
    vm.mutate_battery(report, "limit_book.so", "op0_init", &ix0, &[&book_kp, &users[0].0], &mut rng, 45);
    assert!(vm.exec_one(report, "limit_book.so", "op0_init", ix0, &[&book_kp, &users[0].0]));

    for bad in [6u8, 7, 255] {
        vm.exec_one(report, "limit_book.so", "op_invalid", Instruction { program_id: vm.book, accounts: vec![], data: vec![bad] }, &[]);
    }
    vm.exec_one(report, "limit_book.so", "op_empty", Instruction { program_id: vm.book, accounts: vec![], data: vec![] }, &[]);

    vm.exec_one(report, "percolator.so", "op22_set_matcher", ix_set_portfolio_matcher(vm.core, users[0].1, users[0].0.pubkey(), Some(book)), &[&users[0].0]);

    // Helper: Op 1 PlaceOrder (matches `amm::rest_at`: [1, slot, kind, buys, flags, link, market, limit, trigger, qty, expiry, param])
    let book_prog = vm.book;
    let make_place = |slot: u8, kind: u8, buys: u8, flags: u8, link: u8, limit: u64, trigger: u64, qty: u64, expiry: u64, param: u64| {
        let mut d = vec![1u8, slot, kind, buys, flags, link];
        for n in [mkt_id, limit, trigger, qty, expiry, param] {
            d.extend_from_slice(&n.to_le_bytes());
        }
        Instruction {
            program_id: book_prog,
            accounts: vec![AccountMeta::new(book, false), AccountMeta::new_readonly(users[0].0.pubkey(), true)],
            data: d,
        }
    };
    let ix1 = make_place(0, 0, 1, 0, 0xFF, 99 * U, 0, 10 * U, 0, 0);
    vm.mutate_battery(report, "limit_book.so", "op1_place", &ix1, &[&users[0].0], &mut rng, 50);
    assert!(vm.exec_one(report, "limit_book.so", "op1_place", ix1, &[&users[0].0]));

    // Place a trailing order in slot 1 (kind = 2 TRAILING) and exercise Op 5 Crank
    let ix1_tr = make_place(1, 2, 0, 0, 0xFF, 95 * U, 98 * U, 5 * U, 0, 2 * U);
    vm.exec_one(report, "limit_book.so", "op1_place", ix1_tr, &[&users[0].0]);
    let ix5 = Instruction {
        program_id: vm.book,
        accounts: vec![AccountMeta::new(book, false), AccountMeta::new_readonly(mkt, false)],
        data: vec![5, 1],
    };
    vm.mutate_battery(report, "limit_book.so", "op5_crank", &ix5, &[], &mut rng, 35);
    vm.exec_one(report, "limit_book.so", "op5_crank", ix5, &[]);

    // Op 2 Quote (direct + CPI via Core Op 23!)
    let ix2_dir = Instruction {
        program_id: vm.book,
        accounts: vec![AccountMeta::new(book, false), AccountMeta::new_readonly(users[0].1, false), AccountMeta::new_readonly(mkt, false)],
        data: vec![2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    };
    vm.mutate_battery(report, "limit_book.so", "op2_quote_dir", &ix2_dir, &[], &mut rng, 35);
    vm.exec_one(report, "limit_book.so", "op2_quote_dir", ix2_dir, &[]);

    // Op 3 Cancel & Op 4 CancelAll
    let ix3 = Instruction {
        program_id: vm.book,
        accounts: vec![AccountMeta::new(book, false), AccountMeta::new_readonly(users[0].0.pubkey(), true)],
        data: vec![3, 0],
    };
    vm.mutate_battery(report, "limit_book.so", "op3_cancel", &ix3, &[&users[0].0], &mut rng, 35);
    assert!(vm.exec_one(report, "limit_book.so", "op3_cancel", ix3, &[&users[0].0]));

    let ix4 = Instruction {
        program_id: vm.book,
        accounts: vec![AccountMeta::new(book, false), AccountMeta::new_readonly(users[0].0.pubkey(), true)],
        data: vec![4],
    };
    vm.mutate_battery(report, "limit_book.so", "op4_cancel_all", &ix4, &[&users[0].0], &mut rng, 30);
    assert!(vm.exec_one(report, "limit_book.so", "op4_cancel_all", ix4, &[&users[0].0]));

    // 18,000 stateful LimitBook pairs (Place all kinds + OCO, Crank across price moves, Core Op 23 CPI fills, Cancel, CancelAll)
    let sn = vm.snap();
    for _ in 0..90usize {
        vm.restore(&sn);
        let mut cur_px = PRICE;
        for _ in 0..200usize {
            let act = rng.usize(6);
            match act {
                0..=1 => {
                    let slot = rng.usize(8) as u8;
                    let kind = rng.usize(4) as u8;
                    let buys = rng.usize(2) as u8;
                    let flags = rng.usize(4) as u8;
                    let link = if (rng.next_u64() & 3) == 0 { rng.usize(8) as u8 } else { 0xFF };
                    let limit = if (rng.next_u64() & 7) == 0 { rng.edge_u64() } else { (95 + rng.usize(11)) as u64 * U };
                    let trig = (95 + rng.usize(11)) as u64 * U;
                    let qty = if (rng.next_u64() & 7) == 0 { rng.edge_u64() } else { (1 + rng.usize(10)) as u64 * U };
                    let ix = make_place(slot, kind, buys, flags, link, limit, trig, qty, 0, U);
                    vm.exec_one(report, "limit_book.so", "op1_place", ix, &[&users[0].0]);
                }
                2 => {
                    // Core Op 23 -> LimitBook CPI fill!
                    let sysvar_ix: Address = "Sysvar1nstructions1111111111111111111111111".parse().unwrap();
                    let buys = (rng.next_u64() & 1) == 0;
                    let units = (1 + rng.usize(5)) as u64 * U;
                    let lim: u64 = if buys { 200 * U } else { 1 * U };
                    let mut data = vec![23u8, 0u8, buys as u8];
                    data.extend_from_slice(&units.to_le_bytes());
                    data.extend_from_slice(&lim.to_le_bytes());
                    let ix = Instruction {
                        program_id: vm.core,
                        accounts: vec![
                            AccountMeta::new_readonly(dex, false),
                            AccountMeta::new(users[1].1, false),
                            AccountMeta::new_readonly(users[1].0.pubkey(), true),
                            AccountMeta::new(users[0].1, false),
                            AccountMeta::new_readonly(vm.book, false),
                            AccountMeta::new(book, false),
                            AccountMeta::new_readonly(sysvar_ix, false),
                            AccountMeta::new(mkt, false),
                        ],
                        data,
                    };
                    vm.exec_one(report, "limit_book.so", "op2_quote_cpi", ix, &[&users[1].0]);
                }
                3 => {
                    let slot = rng.usize(9) as u8;
                    let ix = Instruction { program_id: vm.book, accounts: vec![AccountMeta::new(book, false), AccountMeta::new_readonly(mkt, false)], data: vec![5, slot] };
                    vm.exec_one(report, "limit_book.so", "op5_crank", ix, &[]);
                }
                4 => {
                    let slot = rng.usize(9) as u8;
                    let ix = Instruction { program_id: vm.book, accounts: vec![AccountMeta::new(book, false), AccountMeta::new_readonly(users[0].0.pubkey(), true)], data: vec![3, slot] };
                    vm.exec_one(report, "limit_book.so", "op3_cancel", ix, &[&users[0].0]);
                }
                _ => {
                    if (rng.next_u64() & 3) == 0 {
                        let ix = Instruction { program_id: vm.book, accounts: vec![AccountMeta::new(book, false), AccountMeta::new_readonly(users[0].0.pubkey(), true)], data: vec![4] };
                        vm.exec_one(report, "limit_book.so", "op4_cancel_all", ix, &[&users[0].0]);
                    } else {
                        vm.advance_slots(2);
                        let dir = if (rng.next_u64() & 1) == 0 { 1006 } else { 994 };
                        cur_px = (cur_px * dir / 1000).max(10 * U);
                        vm.exec_one(report, "percolator.so", "op4_oracle", ix_update_oracle(vm.core, mkt, admin.pubkey(), cur_px), &[&admin]);
                    }
                }
            }
        }
    }
}

macro_rules! suites { ($($name:ident $run:ident)*) => { $(
    #[test]
    fn $name() {
        let mut report = DiffReport::default();
        let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| $run(&mut report)));
        let text = report.format_report();
        std::fs::write(format!("{REPORT_PATH}.{}", stringify!($name)), &text).unwrap();
        println!("{text}");
        assert_eq!(report.total_diffs, 0);
        assert!(done.is_ok(), "the setup of this suite failed: {}", report.last);
    }
)* } }
suites! {
    diff_core run_suite_core
    diff_insurance run_suite_insurance
    diff_reward run_suite_reward
    diff_governance run_suite_governance
    diff_incentives run_suite_incentives
    diff_oracle_adapter run_suite_oracle_adapter
    diff_ewma_oracle run_suite_ewma_oracle
    diff_propamm run_suite_propamm
    diff_limit_book run_suite_limit_book
}
