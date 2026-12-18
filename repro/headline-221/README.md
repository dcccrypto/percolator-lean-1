# headline-221: re-created market key freezes RewardModule `rolloverQuote`

Base: aeyakovenko/percolator-lean `b28fa8c` (origin/main on 2026-12-18). Follow-up to #221.

Test code: `svm-runner/src/headline221.rs` (`h221_attack_recreated_market_freezes_rollover`,
`h221_control_closed_market_rollover_drains`, `h221_same_tx_revival_is_a_dead_tombstone`).
The attack test also tries 12 escapes (Core ClaimReward by creator/keeper, Op 19, Op 18, CreateMarket again,
InitReward again, StartEpoch with another market, SubmitBid/SettleEpoch) and checks state is unchanged.

Build the certified ELFs (they match the `TypedCertified*` pins; percolator.so `a79323f1…`, reward_module.so `90d26feb…`):

    ./scripts/build-and-test.sh   # or: lake build + the --certify loop in that script, into build/

Run (LiteSVM 0.18.2 / Agave 4.3.2), default env:

    cd svm-runner && H221_BUILD=../build cargo test --release h221 -- --nocapture --test-threads=1

Mainnet-faithful env (rent 2575 lamports/byte = `getMinimumBalanceForRentExemption(165) = 754475`; mainnet Tokenkeg ELF):

    MN_RENT_LPB=2575 MN_TOKEN_ELF=/path/to/tokenkeg_mainnet.so H221_BUILD=../build cargo test --release h221 -- --nocapture --test-threads=1

Logs of the runs on this branch: `h221-fresh-default.txt`, `h221-fresh-mainnet.txt`. `elf-hashes.txt` has the ELF digests.
