#!/usr/bin/env python3
"""
Standalone deterministic 3-way reproducer for verified divergences between:
  1. Lean reference model (`diff-model`: Percolator.*.entrypoint + World.serializeTx/commitTx + Runtime.defaultCpiHandler)
  2. Lean sBPF v3 bytecode VM (`diff-v3`: certified ELF .so bytes on V3Machine)
  3. Real Agave 4.3.2 / LiteSVM 0.18.2 (`diff_runner`: certified ELF .so bytes on solana_sbpf v3)
"""
import struct
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import diff_fuzz as df
import fuzz_extra as fe
import fuzz_extra2 as fe2

NATIVE_MINT = bytes.fromhex("069b8857feab8184fb687f634618c035dac439dc1aeb3b5598a0f00000000001")

def main():
    core_pid = df.PROG_IDS["core"]
    gov_pid  = df.PROG_IDS["governance_module"]
    em_pid   = df.PROG_IDS["evil_matcher"]
    ins_pid  = df.PROG_IDS["insurance_module"]

    progs = [
        ("core", core_pid, "w/percolator-lean/build/percolator.so"),
        ("governance_module", gov_pid, "w/percolator-lean/build/governance_module.so"),
        ("evil_matcher", em_pid, "w/percolator-lean/build/evil_matcher.so"),
        ("insurance_module", ins_pid, "w/percolator-lean/build/insurance_module.so"),
    ]
    pm = subprocess.Popen(["w/percolator-lean/.lake/build/bin/diff-model"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
    v_args = ["w/percolator-lean/.lake/build/bin/diff-v3"]
    r_args = ["w/percolator-lean/svm-runner/target/release/diff_runner"]
    for name, pid, path in progs:
        v_args += ["--prog", f"{name}={pid.hex()}={path}"]
        r_args += ["--prog", f"{name}={pid.hex()}={path}"]
    pv = subprocess.Popen(v_args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
    pr = subprocess.Popen(r_args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)

    def run3(c):
        w = c.to_wire() + "\n"
        pm.stdin.write(w); pm.stdin.flush()
        pv.stdin.write(w); pv.stdin.flush()
        pr.stdin.write(w); pr.stdin.flush()
        sm, am = df.parse_resp(pm.stdout.readline().strip())
        sv, av = df.parse_resp(pv.stdout.readline().strip())
        sr, ar = df.parse_resp(pr.stdout.readline().strip())
        return (sm, am), (sv, av), (sr, ar)

    # =========================================================================
    # D1: Canonical Wrapped SOL (NATIVE_MINT) InitDex + DepositCollateral on certified percolator.so
    # =========================================================================
    print("========================================================================")
    print("D1: Certified percolator.so::InitDex + DepositCollateral with canonical wSOL (NATIVE_MINT)")
    print("========================================================================")
    k_dex  = df.det_key("d1:dex")
    k_adm  = df.det_key("d1:admin")
    k_u1   = df.det_key("d1:u1")
    k_pfl  = df.det_key("d1:pfl")
    k_utok = df.det_key("d1:utok")
    vault_pda, vbump = fe.find_pda([b"dvlt", k_dex], core_pid)
    wsol_mint = fe2.make_spl_mint(supply=0, decimals=9)

    c_init = df.Case("D1a:init_dex_wsol", "core", bytes([0, vbump, 9, 0]) + struct.pack("<Q", 2_039_280), [
        df.Acct(k_dex, core_pid, is_signer=True, is_writable=True, data=bytes(136)),
        df.Acct(k_adm, df.SYS_PROG_ID, lamports=10_000_000_000, is_signer=True, is_writable=True),
        df.Acct(NATIVE_MINT, fe2.SPL_TOKEN_PROG, is_writable=False, data=wsol_mint),
        df.Acct(vault_pda, df.SYS_PROG_ID, lamports=0, is_writable=True, data=b""),
        df.Acct(fe2.SPL_TOKEN_PROG, df.SYS_PROG_ID, is_writable=False, is_exec=True),
        df.Acct(df.SYS_PROG_ID, df.SYS_PROG_ID, is_writable=False, is_exec=True),
    ], slot=100)
    (sm, am), (sv, av), (sr, ar) = run3(c_init)
    print(f"Step 1 (InitDex wSOL, rentLamports=2039280): Lean={sm} | V3={sv} | LiteSVM={sr}")
    l_amt = struct.unpack_from("<Q", am[3][1], 64)[0]
    l_nat = struct.unpack_from("<IQ", am[3][1], 109)
    e_amt = struct.unpack_from("<Q", ar[3][1], 64)[0]
    e_nat = struct.unpack_from("<IQ", ar[3][1], 109)
    print(f"  Lean    vaultPda: lamports={am[3][0]} amount={l_amt} is_native={l_nat}")
    print(f"  V3      vaultPda: lamports={av[3][0]} amount={struct.unpack_from('<Q', av[3][1], 64)[0]} is_native={struct.unpack_from('<IQ', av[3][1], 109)}")
    print(f"  LiteSVM vaultPda: lamports={ar[3][0]} amount={e_amt} is_native={e_nat}")
    print(f"  vaultPda data diff: {df.diff_bytes(am[3][1], ar[3][1])}")

    # Step 2a: DepositCollateral from real native wSOL user token account (is_native = Some(1488440))
    pfl_d = df.make_pfl_data(k_dex, k_u1, 1, 0)
    utok_native = bytearray(fe2.make_spl_token_acc(NATIVE_MINT, k_u1, 5_000_000))
    struct.pack_into("<IQ", utok_native, 109, 1, 1_488_440)
    # Run each engine on its OWN Step 1 post-state (exact 2-tx trace!):
    c_dep_lean_state = df.Case("D1b:dep_wsol_lean_post", "core", bytes([6]) + struct.pack("<Q", 1_000_000), [
        df.Acct(k_dex, core_pid, is_writable=True, data=am[0][1]),
        df.Acct(k_pfl, core_pid, is_writable=True, data=pfl_d),
        df.Acct(k_u1, df.SYS_PROG_ID, is_signer=True, is_writable=False),
        df.Acct(k_utok, fe2.SPL_TOKEN_PROG, lamports=6_488_440, is_writable=True, data=bytes(utok_native)),
        df.Acct(NATIVE_MINT, fe2.SPL_TOKEN_PROG, is_writable=False, data=wsol_mint),
        df.Acct(vault_pda, fe2.SPL_TOKEN_PROG, lamports=am[3][0], is_writable=True, data=am[3][1]),
        df.Acct(fe2.SPL_TOKEN_PROG, df.SYS_PROG_ID, is_writable=False, is_exec=True),
    ], slot=101)
    c_dep_elf_state = df.Case("D1b:dep_wsol_elf_post", "core", bytes([6]) + struct.pack("<Q", 1_000_000), [
        df.Acct(k_dex, core_pid, is_writable=True, data=ar[0][1]),
        df.Acct(k_pfl, core_pid, is_writable=True, data=pfl_d),
        df.Acct(k_u1, df.SYS_PROG_ID, is_signer=True, is_writable=False),
        df.Acct(k_utok, fe2.SPL_TOKEN_PROG, lamports=6_488_440, is_writable=True, data=bytes(utok_native)),
        df.Acct(NATIVE_MINT, fe2.SPL_TOKEN_PROG, is_writable=False, data=wsol_mint),
        df.Acct(vault_pda, fe2.SPL_TOKEN_PROG, lamports=ar[3][0], is_writable=True, data=ar[3][1]),
        df.Acct(fe2.SPL_TOKEN_PROG, df.SYS_PROG_ID, is_writable=False, is_exec=True),
    ], slot=101)
    r_m = run3(c_dep_lean_state)[0][0]
    r_e = run3(c_dep_elf_state)[2][0]
    print(f"Step 2 (2-tx trace DepositCollateral real native wSOL): Lean={r_m} | LiteSVM={r_e}")

    # =========================================================================
    # D2: Certified percolator.so::CloseAccount (Op 19) — 0-lamport Agave reclamation vs World.commitTx
    # =========================================================================
    print("\n========================================================================")
    print("D2: Certified percolator.so::CloseAccount (Op 19) — 0-lamport reclamation vs World.commitTx")
    print("========================================================================")
    k_pfl2 = df.det_key("d2:pfl")
    k_dest = df.det_key("d2:dest")
    pfl_flat = df.make_pfl_data(k_dex, k_u1, 1, 0)
    c_close = df.Case("D2a:core_close_account", "core", bytes([19]), [
        df.Acct(k_pfl2, core_pid, lamports=5_000_000, is_writable=True, data=pfl_flat),
        df.Acct(k_u1, df.SYS_PROG_ID, is_signer=True, is_writable=False),
        df.Acct(k_dest, df.SYS_PROG_ID, lamports=2_000_000, is_writable=True, data=b""),
    ], slot=100)
    (sm2, am2), (sv2, av2), (sr2, ar2) = run3(c_close)
    print(f"Step 1 (CloseAccount): Lean={sm2} | V3={sv2} | LiteSVM={sr2}")
    print(f"  Lean    closed acct: lamports={am2[0][0]} data_len={len(am2[0][1])}")
    print(f"  V3      closed acct: lamports={av2[0][0]} data_len={len(av2[0][1])}")
    print(f"  LiteSVM closed acct: lamports={ar2[0][0]} data_len={len(ar2[0][1])}")
    # Step 2: Re-initialize closed portfolio via Op 5 InitPortfolio!
    c_reinit_lean = df.Case("D2b:reinit_lean", "core", bytes([5]), [
        df.Acct(k_dex, core_pid, is_writable=True, data=am[0][1]),
        df.Acct(k_pfl2, core_pid, lamports=0, is_writable=True, data=am2[0][1]),
        df.Acct(k_u1, df.SYS_PROG_ID, is_signer=True, is_writable=False),
    ], slot=101)
    c_reinit_elf = df.Case("D2b:reinit_elf", "core", bytes([5]), [
        df.Acct(k_dex, core_pid, is_writable=True, data=ar[0][1]),
        df.Acct(k_pfl2, df.SYS_PROG_ID, lamports=0, is_writable=True, data=ar2[0][1]),
        df.Acct(k_u1, df.SYS_PROG_ID, is_signer=True, is_writable=False),
    ], slot=101)
    print(f"Step 2 (2-tx trace InitPortfolio on closed key): Lean={run3(c_reinit_lean)[0][0]} | LiteSVM={run3(c_reinit_elf)[2][0]}")

    # =========================================================================
    # D3: Certified percolator.so::DepositCollateral — malformed SPL Token COption tag
    # =========================================================================
    print("\n========================================================================")
    print("D3: Certified percolator.so::DepositCollateral — non-binary SPL COption tag (close_authority=2)")
    print("========================================================================")
    k_mint3 = df.det_key("d3:mint")
    k_vlt3  = df.det_key("d3:vlt")
    k_tok3  = df.det_key("d3:tok")
    dex3_d = df.make_dex_data(k_mint3, k_vlt3)
    mint3_d = fe2.make_spl_mint(supply=10_000_000, decimals=6)
    vlt3_d  = fe2.make_spl_token_acc(k_mint3, k_vlt3, 0)
    tok3_bad = bytearray(fe2.make_spl_token_acc(k_mint3, k_u1, 5_000_000))
    struct.pack_into("<I", tok3_bad, 129, 2)  # close_authority_option = 2 (invalid COption!)
    c_copt = df.Case("D3:dep_bad_coption", "core", bytes([6]) + struct.pack("<Q", 1_000_000), [
        df.Acct(k_dex, core_pid, is_writable=True, data=dex3_d),
        df.Acct(k_pfl, core_pid, is_writable=True, data=df.make_pfl_data(k_dex, k_u1, 1, 0)),
        df.Acct(k_u1, df.SYS_PROG_ID, is_signer=True, is_writable=False),
        df.Acct(k_tok3, fe2.SPL_TOKEN_PROG, is_writable=True, data=bytes(tok3_bad)),
        df.Acct(k_mint3, fe2.SPL_TOKEN_PROG, is_writable=False, data=mint3_d),
        df.Acct(k_vlt3, fe2.SPL_TOKEN_PROG, is_writable=True, data=vlt3_d),
        df.Acct(fe2.SPL_TOKEN_PROG, df.SYS_PROG_ID, is_writable=False, is_exec=True),
    ], slot=100)
    (sm3, _), (sv3, _), (sr3, _) = run3(c_copt)
    print(f"DepositCollateral (close_authority_option=2): Lean={sm3} | V3={sv3} | LiteSVM={sr3}")

    # =========================================================================
    # D4: Certified evil_matcher.so — World.commitTx omits ReadonlyDataModified & ExternalAccountDataModified
    # =========================================================================
    print("\n========================================================================")
    print("D4: Certified evil_matcher.so — ReadonlyDataModified / ExternalAccountDataModified vs World.commitTx")
    print("========================================================================")
    k_em = df.det_key("d4:em")
    ix_em = bytearray(80)
    struct.pack_into("<Q", ix_em, 24, 1)
    struct.pack_into("<QQQ", ix_em, 48, 1000, 50_000_000, 50_000_000)
    c_em_ro = df.Case("D4a:em_readonly", "evil_matcher", bytes(ix_em), [
        df.Acct(k_em, em_pid, is_writable=False, data=bytes(272)),
    ], slot=100)
    c_em_fo = df.Case("D4b:em_foreign_owner", "evil_matcher", bytes(ix_em), [
        df.Acct(k_em, core_pid, is_writable=True, data=bytes(272)),
    ], slot=100)
    (sm4a, _), (sv4a, _), (sr4a, _) = run3(c_em_ro)
    (sm4b, _), (sv4b, _), (sr4b, _) = run3(c_em_fo)
    print(f"EvilMatcher readonly ctx:      Lean={sm4a} | V3={sv4a} | LiteSVM={sr4a}")
    print(f"EvilMatcher foreign-owner ctx: Lean={sm4b} | V3={sv4b} | LiteSVM={sr4b}")

    pm.stdin.close(); pv.stdin.close(); pr.stdin.close()
    pm.wait(); pv.wait(); pr.wait()

if __name__ == "__main__":
    main()
