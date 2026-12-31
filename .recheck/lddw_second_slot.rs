// The second slot of `lddw`: `lean-svm --oracle` against `solana-sbpf` 0.23.0 (lean-svm#280).
// Needs `lake build lean-svm`.
use solana_sbpf::{
    aligned_memory::AlignedMemory,
    ebpf,
    elf::Executable,
    error::ProgramResult,
    memory_region::{MemoryMapping, MemoryRegion},
    program::{BuiltinProgram, FunctionRegistry, SBPFVersion},
    verifier::{RequisiteVerifier, Verifier},
    vm::{CallFrame, Config, ContextObject, EbpfVm, ExecutionMode},
};
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::Arc;

const V3: SBPFVersion = SBPFVersion::V3;

struct Model {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Model {
    fn start() -> Self {
        let bin = concat!(env!("CARGO_MANIFEST_DIR"), "/../.lake/build/bin/lean-svm");
        let mut child = Command::new(bin)
            .arg("--oracle")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("lake build lean-svm");
        let stdin = child.stdin.take().unwrap();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        Self { child, stdin, stdout }
    }

    /// The verifier's answer, the status and `r0`.
    fn run(&mut self, code: &[u8], r1: u64, r2: u64) -> (String, String, u64) {
        let hex: String = code.iter().map(|b| format!("{b:02x}")).collect();
        writeln!(
            self.stdin,
            r#"{{"kind":"sbpf","bytesHex":"{hex}","textBase":4294967296,"cuBudget":50,"initRegs":[{{"reg":1,"val":{r1}}},{{"reg":2,"val":{r2}}},{{"reg":10,"val":8192}}],"watchRegs":[0]}}"#
        )
        .unwrap();
        self.stdin.flush().unwrap();
        let mut line = String::new();
        self.stdout.read_line(&mut line).unwrap();
        let text = |key: &str| {
            let at = line.find(&format!("\"{key}\":")).unwrap_or_else(|| panic!("{key}: {line}")) + key.len() + 3;
            line[at..].trim_start().trim_start_matches('"').split(['"', ',', '}']).next().unwrap().to_string()
        };
        (text("verify"), text("status"), text("r0").parse().unwrap())
    }
}

impl Drop for Model {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

struct Meter(u64, MemoryMapping);

impl ContextObject for Meter {
    fn consume(&mut self, amount: u64) {
        self.0 = self.0.saturating_sub(amount);
    }
    fn get_remaining(&self) -> u64 {
        self.0
    }
    fn active_mapping_ptr(&mut self) -> std::ptr::NonNull<MemoryMapping> {
        std::ptr::NonNull::from(&mut self.1)
    }
}

fn insn(opc: u8, dst: u8, src: u8, off: i16, imm: i32) -> [u8; 8] {
    let mut b = [opc, dst | src << 4, 0, 0, 0, 0, 0, 0];
    b[2..4].copy_from_slice(&off.to_le_bytes());
    b[4..].copy_from_slice(&imm.to_le_bytes());
    b
}

fn vm_config() -> Config {
    Config { enabled_sbpf_versions: V3..=V3, ..Config::default() }
}

fn chain_verifier(code: &[u8]) -> Result<(), String> {
    RequisiteVerifier::verify(code, &vm_config(), V3).map_err(|e| format!("{e:?}"))
}

/// `r0` from the interpreter, or from the JIT.
fn chain_run(code: &[u8], r1: u64, r2: u64, jit: bool) -> Result<u64, String> {
    let config = vm_config();
    let loader = Arc::new(BuiltinProgram::new_loader(config.clone()));
    #[allow(unused_mut)]
    let mut exec =
        Executable::<Meter>::new_from_text_bytes(code, loader.clone(), V3, FunctionRegistry::default()).unwrap();
    let mut mode = ExecutionMode::Interpreted;
    if jit {
        #[cfg(all(target_arch = "x86_64", not(target_os = "windows")))]
        {
            exec.jit_compile().unwrap();
            mode = ExecutionMode::Jit;
        }
    }
    let mut stack = AlignedMemory::<{ ebpf::HOST_ALIGN }>::zero_filled(config.stack_size());
    let len = stack.len();
    let regions = vec![MemoryRegion::new(stack.as_slice_mut() as *mut [u8], ebpf::MM_STACK_START)];
    let mapping = unsafe { MemoryMapping::new(regions, &config, V3) }.unwrap();
    let mut meter = Meter(50, mapping);
    let mut frames = vec![CallFrame::default(); config.max_call_depth];
    let mut vm = EbpfVm::new(loader, V3, &mut meter, len);
    vm.registers[1] = r1;
    vm.registers[2] = r2;
    match vm.execute_program(&exec, &mut mode, &mut frames).1 {
        ProgramResult::Ok(r0) => Ok(r0),
        ProgramResult::Err(e) => Err(format!("{e:?}")),
    }
}

/// `lddw r0, 0x5566778811223344; exit`, with these bytes in front of the second half of the number.
fn program(opc: u8, regs: u8, off: i16) -> Vec<u8> {
    let first = insn(ebpf::LD_DW_IMM, 0, 0, 0, 0x1122_3344);
    let second = insn(opc, regs & 15, regs >> 4, off, 0x5566_7788);
    [first, second, insn(ebpf::EXIT, 0, 0, 0, 0)].concat()
}

/// Solana looks only at the opcode of the second slot. The registers and the offset there may be anything.
#[test]
fn the_second_slot_of_lddw_agrees() {
    let mut model = Model::start();
    let mut differ = vec![];
    for off in [0, 1, -1, i16::MIN, i16::MAX] {
        for regs in 0..=255 {
            let code = program(0, regs, off);
            assert_eq!(chain_verifier(&code), Ok(()));
            assert_eq!(chain_run(&code, 0, 0, false), Ok(0x5566_7788_1122_3344));
            assert_eq!(chain_run(&code, 0, 0, true), Ok(0x5566_7788_1122_3344));
            let got = model.run(&code, 0, 0);
            if got != ("ok".into(), "halted".into(), 0x5566_7788_1122_3344) {
                differ.push(format!("regs {regs:#x} off {off}: {got:?}"));
            }
        }
    }
    println!("1280 programs that Solana runs, {} that the model does not", differ.len());
    assert!(differ.is_empty(), "{}", differ.iter().take(3).cloned().collect::<Vec<_>>().join("\n"));
}

#[test]
fn a_second_slot_with_an_opcode_is_refused_by_both() {
    let mut model = Model::start();
    for opc in 1..=255 {
        let code = program(opc, 0, 0);
        assert!(chain_verifier(&code).is_err(), "{opc:#x}");
        assert_ne!(model.run(&code, 0, 0).0, "ok", "{opc:#x}");
    }
}
