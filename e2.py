# e2.py tests|fix: adds the cases to loader_diff.rs, or changes the source
import sys
R = 'repo/crates/lean-svm-jit/'
def sub(p, pairs):
    s = open(R + p).read()
    for a, b in pairs:
        assert s.count(a) == 1, (p, a, s.count(a)); s = s.replace(a, b)
    open(R + p, 'w').write(s)
if sys.argv[1] == 'tests':
    sub('tests/loader_diff.rs', [
      ('use agave_feature_set::{loader_v3_minimum_extend_program_size, FeatureSet};', 'use agave_feature_set::{disable_sbpf_v0_v1_v2_deployment, loader_v3_minimum_extend_program_size, FeatureSet};'),
      ('read on 2026-12-27\n', 'read on 2026-12-27\n    features.deactivate(&disable_sbpf_v0_v1_v2_deployment::ID); // this engine deploys v0 to v2\n')])
    open(R + 'tests/loader_diff.rs', 'a').write(r'''
/// The same program as an sBPF v0 file with 8 bytes of `.rodata`, and the values `changed` (place, value, width) in
/// the section header of `.rodata`.
fn elf_v0(changed: &[(usize, u64, usize)]) -> Vec<u8> {
    let names = b"\0.text\0.rodata\0.shstrtab\0";
    let mut elf = [&elf()[..], &[7; 8], names].concat();
    let sections = elf.len().next_multiple_of(8);
    elf.resize(sections + 4 * 64, 0);
    let mut put = |at: usize, v: u64, n: usize| elf[at..at + n].copy_from_slice(&v.to_le_bytes()[..n]);
    for (at, v, n) in [(24, 120, 8), (40, sections as u64, 8), (48, 0, 4), (58, 64, 2), (60, 4, 2), (62, 3, 2), (68, 5, 4),
        (80, 120, 8), (88, 120, 8)] {
        put(at, v, n);
    }
    // Name and type, flags, address, offset, size
    for (section, values) in [(1, [1 | 1 << 32, 6, 120, 120, 16]), (2, [7 | 1 << 32, 2, 136, 136, 8]),
        (3, [15 | 3 << 32, 0, 0, 144, names.len() as u64])] {
        for (i, v) in values.into_iter().enumerate() {
            put(sections + section * 64 + 8 * i, v, 8);
        }
    }
    for &(at, v, n) in changed {
        put(sections + 2 * 64 + at, v, n);
    }
    elf
}

/// Deploys the file on both engines.
fn deploy(what: &str, file: &[u8]) -> Result<String, String> {
    let (id, pd) = (key(21), programdata_of(key(21)));
    let code = given(key(22), LOADER, PLENTY, buffer(Some(signer(2).pubkey()), file));
    let new = given(id, LOADER, PLENTY, vec![0; 36]);
    let accounts = [wallet(3), absent(pd), new, code, read_only(RENT), read_only(CLOCK), read_only(SYSTEM), authority()];
    same(what, &accounts, &ix(2, &[&1000u64.to_le_bytes()]))
}

#[test]
fn a_v0_file_is_deployed() {
    assert!(deploy("unchanged", &elf_v0(&[])).unwrap().starts_with("Ok"));
}

#[test]
fn sections_end_within_the_length_of_the_file() {
    for address in [1000, 1 << 20] {
        assert_eq!(deploy(&format!("address {address}"), &elf_v0(&[(16, address, 8)])).unwrap(), "InvalidAccountData");
    }
}

#[test]
fn a_section_far_away_is_refused() {
    for address in [1 << 56, 1 << 62, u64::MAX - 15] {
        assert_eq!(deploy(&format!("address {address}"), &elf_v0(&[(16, address, 8)])).unwrap(), "InvalidAccountData");
    }
}

#[test]
fn a_section_without_data_lies_in_the_file_too() {
    for offset in [1 << 20, 1 << 56] {
        assert_eq!(deploy(&format!("offset {offset}"), &elf_v0(&[(4, 8, 4), (24, offset, 8)])).unwrap(), "InvalidAccountData");
    }
}
''')
else:
    sub('src/sbpf.rs', [
      ('''        let shstr_type = read_u32_le(elf, shstr_hdr_off + 4);
''', ''),
      ('if shstr_type != 8 && shstr_off.saturating_add(shstr_size) > elf.len() {', 'if shstr_off.saturating_add(shstr_size) > elf.len() {'),
      ('''        let shstr_bytes = if shstr_type != 8 {
            &elf[shstr_off..shstr_off + shstr_size]
        } else {
            &[]
        };
''', '''        let shstr_bytes = &elf[shstr_off..shstr_off + shstr_size];
'''),
      ('if sh_type != 8 && sh_offset.saturating_add(sh_size) > elf.len() {', 'if sh_offset.saturating_add(sh_size) > elf.len() {'),
      ('''        let ro_len = highest_addr.saturating_sub(lowest_addr);
''', '''        // As in `parse_ro_sections` of solana-sbpf: the image, from address 0, is no longer than the file.
        if highest_addr > elf.len() {
            return Err(VerifyError::InvalidElf("read-only sections end past the length of the file".into()));
        }
        let ro_len = highest_addr.saturating_sub(lowest_addr);
''')])
