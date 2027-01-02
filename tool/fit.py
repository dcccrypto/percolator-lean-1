#!/usr/bin/env python3
# Puts the game into a checkout of the repo. It only edits svm-runner (test code): the game, a counter, and keys from a seed.
import re, shutil, sys
w = sys.argv[1]
def sub(p, a, b):
    t = open(p).read(); assert t.count(a) == 1, (p, a, t.count(a)); open(p, "w").write(t.replace(a, b))
s = w + "/svm-runner/src/"
shutil.copy(sys.path[0] + "/play_all_tests.rs", s + "play_all_tests.rs")
sub(s + "lib.rs", "mod ewma_crank_tests;", "mod ewma_crank_tests;\nmod play_all_tests;")
sub(s + "world.rs", "\nfn field(record", "\npub(crate) static SENT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);\n\npub(crate) fn field(record")
sub(s + "world.rs", "        self.svm.expire_blockhash();\n        let mut all = vec![&self.payer];", "        SENT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);\n        self.svm.expire_blockhash();\n        let mut all = vec![&self.payer];")
# every key from the seed of the game, so that a game can be played again to the last byte
sub(s + "world.rs", "\npub(crate) static SENT", """
thread_local! { static KEYS: std::cell::Cell<u64> = const { std::cell::Cell::new(1) }; }
pub(crate) fn seed_keys(seed: u64) { KEYS.with(|k| k.set(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x6A09E667F3BCC908)); }
pub(crate) fn key() -> Keypair {
    let mut bytes = [0u8; 32];
    for part in bytes.chunks_mut(8) {
        let mut z = KEYS.with(|k| { k.set(k.get().wrapping_add(0x9E3779B97F4A7C15)); k.get() });
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        part.copy_from_slice(&(z ^ (z >> 31)).to_le_bytes());
    }
    Keypair::new_from_array(bytes)
}

pub(crate) static SENT""")
for f in ["world", "amm", "lib", "incentives_kit", "play_all_tests"]:
    t = open(s + f + ".rs").read()
    t = t.replace("Keypair::new()", "crate::world::key()").replace("Address::new_unique()", "crate::world::key().pubkey()").replace("unwrap_or_else(Address::new_unique)", "unwrap_or_else(|| crate::world::key().pubkey())")
    open(s + f + ".rs", "w").write(t)
print("fitted")
