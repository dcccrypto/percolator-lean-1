# InsuranceModule nav overflow (ins + insFronted > u64::MAX)

Build the certified ELFs first (`scripts/build-and-test.sh` step 2, or `lean-svm build ... --certify`) so that
`build/percolator.so` and `build/insurance_module.so` exist, then:

    cargo run --release --manifest-path repro/ins-nav-overflow/Cargo.toml          # delayed pool (delay 10)
    DELAY=0 cargo run --release --manifest-path repro/ins-nav-overflow/Cargo.toml  # immediate pool

Lean witness (std axioms only):

    lake env lean repro/InsNavOverflowWitness.lean

`saturate-ins-nav.patch` is a runtime-only fix (certifies; Verify/InsuranceContract.lean still needs updating).
