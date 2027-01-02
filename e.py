p = 'repo/crates/lean-svm-jit/src/memory.rs'; s = open(p).read()
a = "                map.regions[i].len = acc.account.data.len() as u64;\n"; assert s.count(a) == 1
open(p, 'w').write(s.replace(a, """                let len = acc.account.data.len() as u64;
                if let Some(cut) = map.regions[i].len.checked_sub(len) {
                    self.buffer[meta.data_off + len as usize..][..cut as usize].fill(0);
                }
                map.regions[i].len = len;
"""))
