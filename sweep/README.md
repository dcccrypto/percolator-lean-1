# SIMD-0460 / direct-mapping differential sweep

Compares the pinned certified ELFs (TypedCertifiedIndex, 12 programs) under three LiteSVM environments:

| env | feature set |
|---|---|
| E0 | LiteSVM 0.18.2 `LiteSVM::new()` (built-in mainnet list, 26 Oct 2026; no SIMD-0460, no direct mapping) |
| E1 | live mainnet set (`svm-runner/mainnet-features-slot483171455.txt`, 258 features) minus `virtual_address_space_adjustments` and `account_data_direct_mapping` |
| E2 | the live mainnet set (both gates on) |

The feature set must be installed **before** `with_builtins()`; `with_feature_set()` afterwards keeps the old program runtime environment.

## Steps (from the repo root, ELFs in `build/` and a copy in `$ELF`; rustc >= 1.97.1)

```
F=$PWD/svm-runner/mainnet-features-slot483171455.txt
# 1. Toly's own suites under the live set (no code change needed beyond svm-runner/src/livesvm.rs)
(cd svm-runner && SIMD460_FEATURES=$F cargo test --release)          # 96/97: boring_75 fails
SIMD460_FEATURES=$F svm-runner/target/release/svm-runner              # 17 suites, identical to default
# 2. record a transaction corpus from the default run, then replay + mutate it in E0/E1/E2
SWEEP_CORPUS=$PWD/corpus.bin SWEEP_CAP=2 svm-runner/target/release/svm-runner
(cd svm-runner && SWEEP_CORPUS=$OLDPWD/corpus.bin SWEEP_CAP=2 cargo test --release)
(cd sweep && cargo build --release)  # rustc >= 1.97.1
for i in 0 1 2 3 4 5 6 7; do SWEEP_OPSWAP=1 sweep/target/release/sweep corpus.bin $ELF $F --shard $i/8 > out-$i.txt & done; wait
python3 sweep/agg.py 'out-*.txt'
# 3. single case: sweep corpus.bin $ELF $F --case <record#> <kind> <ix0.acctN>
```

Mutations per non-signer, non-executable account of each instruction: reaped (no account), empty-system (0 B, system-owned),
empty-owned (0 B, program-owned = freshly created), shrink-1, shrink-to-4, shrink-half, zeroed (fresh, same size),
tombstone-DEAD, grow+1; plus instruction-data truncation, and (SWEEP_OPSWAP) every other opcode of the same program on the
same accounts, alone and combined with reaped / empty-owned / shrink-to-4 / zeroed. Compared: outcome and post-state
(lamports, owner, data length, data hash) of every account.

`results/` holds the logs of the run in the report. `scripts/check_hoisted_loads.py` is the lint prototype.

## Result of the run in `results/` (corpus: 2,919 recorded transactions; 1,356,470 replays x 2-3 environments)

All divergences between E0 and E2 are caused by the two gates (E1 == E0 in every case). 8 handlers change behaviour; none changes a
post-state without changing the outcome; no case turns an E0 failure into an E2 success. See `results/divergences-by-handler.tsv`.
Baseline replays that do not reproduce the recorded outcome: 14 of 2,919 (all `UnsupportedProgramId`: fixed program ids whose
loader state is not reconstructed), so those records' mutants are less meaningful.
