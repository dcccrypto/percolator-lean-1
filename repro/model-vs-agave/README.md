# Lean model vs Agave: wSOL vault (D1) and 0-lamport reaping (D2)

Target: `percolator-lean` d05d826 (pins `lean-svm` 69cb22d); root causes also present at `lean-svm` 9e1783a.
Certified ELF: `build/percolator.so`, SHA-256 `a79323f143268571169ff496118d9e8149e0eb942297a40779e5280d0d947e26`
(`python3 -B scripts/check_certified_artifacts.py --check-build-dir build` must print `CERTIFIED_ARTIFACTS=OK`).

## Agave side (LiteSVM 0.18.2 / solana-svm 4.3.2, rustc 1.99; needs no Lean)

    cd repro/model-vs-agave/agave
    cargo +1.99.0 build --release
    ELF=../../../build/percolator.so
    # D1: real NATIVE_MINT account data (data/native_mint_mainnet.json), Rent set so minimum_balance(165)=754475 (mainnet value)
    ./target/release/d1_money $ELF ../data/native_mint_mainnet.json mainnet
    # optional: run against the real mainnet Tokenkeg binary instead of LiteSVM's bundled spl-token 3.5.0
    python3 ../fetch_tokenkeg.py ../data/tokenkeg_mainnet.so
    ./target/release/d1_money $ELF ../data/native_mint_mainnet.json mainnet 2039280 ../data/tokenkeg_mainnet.so
    # D2: create market -> wind down -> resolve -> Op 19 close -> re-create same pubkey with new rules
    ./target/release/d2_reuse $ELF

## Lean model side (needs a built percolator-lean checkout; heavy, run under `~/orch-lab/bin/heavy`)

    git apply repro/model-vs-agave/lean-side/lakefile.patch          # adds diff-model / diff-v3 exes
    cp repro/model-vs-agave/lean-side/Diff*.lean .
    cp repro/model-vs-agave/lean-side/svm-runner-bin/diff_runner.rs svm-runner/src/bin/
    lake build diff-model diff-v3 && (cd svm-runner && cargo +1.99.0 build --release --bin diff_runner)
    python3 -u repro/model-vs-agave/lean-side/d2_model_market.py .   # D2: Lean=ERR:AccountAlreadyInitialized | Agave=OK
    # D1 (both worlds in one script; "D1" block; the script's own D3/D4 labels differ from the issue text):
    python3 -u repro/model-vs-agave/lean-side/repro_divergences_gemini.py   # run from a dir where harness/ and w/percolator-lean/ resolve

Expected output is in the issue text. Nothing here sends a transaction anywhere; the only network use is
`fetch_tokenkeg.py` / the saved NATIVE_MINT JSON, both read-only `getAccountInfo` on a public RPC.
