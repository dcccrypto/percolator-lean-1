# Copies nothing: patches a copy of litesvm 0.18.5 so that every transaction and program is logged to $CU_DIR.
# Measurement only. What a program does and what it costs is not touched.
import sys, pathlib
root = pathlib.Path(sys.argv[1])
def sub(path, old, new, count=1):
    p = root / path
    s = p.read_text()
    assert s.count(old) == count, (path, old, s.count(old))
    p.write_text(s.replace(old, new))

(root / "src/cu_log.rs").write_text(r'''
use std::{cell::RefCell, collections::{BTreeMap, HashSet}, io::Write, sync::Mutex};
thread_local! { pub static FRAMES: RefCell<Vec<(String, Vec<u32>)>> = RefCell::new(Vec::new()); }
static SEEN: Mutex<Option<HashSet<String>>> = Mutex::new(None);
static OUT: Mutex<()> = Mutex::new(());
pub fn dir() -> String { std::env::var("CU_DIR").expect("CU_DIR") }
pub fn line(file: &str, text: &str) {
    let _g = OUT.lock().unwrap();
    let mut f = std::fs::OpenOptions::new().create(true).append(true).open(format!("{}/{}", dir(), file)).unwrap();
    writeln!(f, "{text}").unwrap();
}
fn q(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' | '\\' => { o.push('\\'); o.push(c) }
            c if (c as u32) < 32 => o.push(' '),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}
/// One line per transaction: test, result, total CU, instructions, logs, instructions executed per program.
pub fn tx(ixs: &[(String, String, usize)], ok: bool, cu: u64, logs: &[String]) {
    let frames = FRAMES.with(|f| std::mem::take(&mut *f.borrow_mut()));
    let mut per: BTreeMap<String, (usize, Vec<u32>)> = BTreeMap::new();
    for (p, pcs) in frames {
        let e = per.entry(p).or_default();
        e.0 += pcs.len();
        e.1.extend(pcs);
    }
    // one program counter trace for each (program, op, number of accounts) of a successful one-instruction call
    if ok && ixs.len() == 1 {
        let (prog, data, n) = &ixs[0];
        for (p, (_, pcs)) in &per {
            let key = format!("{prog}-{}-{n}-{p}", &data[..data.len().min(2)]);
            let new = SEEN.lock().unwrap().get_or_insert_with(HashSet::new).insert(key.clone());
            if new {
                let bytes: Vec<u8> = pcs.iter().flat_map(|x| x.to_le_bytes()).collect();
                std::fs::write(format!("{}/pcs/{key}.bin", dir()), bytes).unwrap();
            }
        }
    }
    let test = std::thread::current().name().unwrap_or("?").to_string();
    let ix: Vec<String> = ixs.iter().map(|(p, d, n)| format!("[{},{},{n}]", q(p), q(d))).collect();
    let lg: Vec<String> = logs.iter().filter(|l| l.starts_with("Program ")).map(|l| q(l)).collect();
    let ins: Vec<String> = per.iter().map(|(p, (n, _))| format!("{}:{n}", q(p))).collect();
    line("tx.jsonl", &format!("{{\"t\":{},\"ok\":{ok},\"cu\":{cu},\"ix\":[{}],\"logs\":[{}],\"insns\":{{{}}}}}",
        q(&test), ix.join(","), lg.join(","), ins.join(",")));
}
''')
sub("src/lib.rs", "use crate::register_tracing::DefaultRegisterTracingCallback;",
    "use crate::register_tracing::DefaultRegisterTracingCallback;\nmod cu_log;")
# keep whole logs; remember the instructions before the transaction is consumed
sub("src/lib.rs", """    pub fn send_transaction(&mut self, tx: impl Into<VersionedTransaction>) -> TransactionResult {
        let log_collector = LogCollector {
            bytes_limit: self.log_bytes_limit,
""", """    pub fn send_transaction(&mut self, tx: impl Into<VersionedTransaction>) -> TransactionResult {
        let vtx: VersionedTransaction = tx.into();
        let ixs: Vec<(String, String, usize)> = {
            let keys = vtx.message.static_account_keys();
            vtx.message.instructions().iter().map(|i| (
                keys[i.program_id_index as usize].to_string(),
                i.data.iter().take(24).map(|b| format!("{b:02x}")).collect(),
                i.accounts.len(),
            )).collect()
        };
        cu_log::FRAMES.with(|f| f.borrow_mut().clear());
        let log_collector = LogCollector {
            bytes_limit: None,
""")
sub("src/lib.rs", """        } = match self.sanitize_transaction(tx.into(), self.sigverify) {
            Ok(s_tx) => self.execute_sanitized_transaction(&s_tx, log_collector.clone()),
            Err(e) => e.into(),
        };
        let Ok(logs) = Rc::try_unwrap(log_collector).map(|lc| lc.into_inner().messages) else {
            unreachable!("Log collector should not be used after send_transaction returns")
        };
""", """        } = match self.sanitize_transaction(vtx, self.sigverify) {
            Ok(s_tx) => self.execute_sanitized_transaction(&s_tx, log_collector.clone()),
            Err(e) => e.into(),
        };
        let Ok(logs) = Rc::try_unwrap(log_collector).map(|lc| lc.into_inner().messages) else {
            unreachable!("Log collector should not be used after send_transaction returns")
        };
        cu_log::tx(&ixs, tx_result.is_ok(), compute_units_consumed, &logs);
""")
sub("src/lib.rs", """        let program_id = program_id.into();
        let current_slot = self
            .accounts""", """        let program_id = program_id.into();
        cu_log::line("programs.txt", &format!("{program_id} {} {}",
            register_tracing::compute_hash(program_bytes), program_bytes.len()));
        let current_slot = self
            .accounts""")
# record the program counters in memory instead of writing trace files
p = root / "src/register_tracing.rs"
s = p.read_text()
a = s.index("        let current_dir = std::env::current_dir()?;\n        let sbf_trace_dir = current_dir.join(&self.sbf_trace_dir);\n        std::fs::create_dir_all(&sbf_trace_dir)?;\n\n        let trace_digest")
b = s.index("    /// Persists a mapping of program_id -> SHA-256(ELF)")
s = s[:a] + """        let _ = (svm, executable);
        let pcs: Vec<u32> = register_trace.iter().map(|regs| regs[11] as u32).collect();
        crate::cu_log::FRAMES.with(|f| f.borrow_mut().push((program_id.to_string(), pcs)));
        Ok(())
    }

""" + s[b:]
p.write_text(s)
