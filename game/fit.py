#!/usr/bin/env python3
# Puts the game into a checkout `w` of the repo: three small edits of its runner.
import re, shutil, sys
w = sys.argv[1]
def sub(p, a, b):
    t = open(p).read(); assert t.count(a) == 1, (p, a, t.count(a)); open(p, "w").write(t.replace(a, b))
s = w + "/svm-runner/src/"
shutil.copy(sys.path[0] + "/play_all_tests.rs", s + "play_all_tests.rs")
sub(s + "lib.rs", "mod ewma_crank_tests;", "mod ewma_crank_tests;\nmod play_all_tests;")
sub(s + "world.rs", "\nfn field(record", "\npub(crate) static SENT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);\n\npub(crate) fn field(record")
sub(s + "world.rs", "        self.svm.expire_blockhash();\n        let mut all = vec![&self.payer];", "        SENT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);\n        self.svm.expire_blockhash();\n        let mut all = vec![&self.payer];")
print("fitted")
