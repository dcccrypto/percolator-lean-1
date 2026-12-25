#!/usr/bin/env python3
"""Compare base and patched theorem TSVs, separating compiler-generated aux proof names."""
import re
import sys
from pathlib import Path

AUX_RE = re.compile(r"\.(_proof_\d+|_eq_\d+|eq_\d+|match_\d+)$")


def load(path: Path) -> dict[str, str]:
    out = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        k, v = line.split("\t", 1)
        out[k] = v
    return out


def main() -> int:
    if len(sys.argv) != 3:
        print("usage: diff_theorems.py BASE.tsv PATCHED.tsv", file=sys.stderr)
        return 2
    base = load(Path(sys.argv[1]))
    patched = load(Path(sys.argv[2]))
    keys = sorted(set(base) | set(patched))
    pub_diffs = []
    aux_diffs = []
    for k in keys:
        bv = base.get(k)
        pv = patched.get(k)
        if bv == pv:
            continue
        clean_k = k.split(":", 1)[-1]
        entry = f"{k}: base={bv} patched={pv}"
        if AUX_RE.search(clean_k):
            aux_diffs.append(entry)
        else:
            pub_diffs.append(entry)
    non_aux_base = sum(1 for k in base if not AUX_RE.search(k.split(":", 1)[-1]))
    non_aux_patched = sum(1 for k in patched if not AUX_RE.search(k.split(":", 1)[-1]))
    print(f"base_total={len(base)} patched_total={len(patched)}")
    print(f"base_non_aux={non_aux_base} patched_non_aux={non_aux_patched}")
    print(f"pub_diffs={len(pub_diffs)} aux_diffs={len(aux_diffs)}")
    for line in pub_diffs[:50]:
        print("  PUB_DIFF:", line)
    for line in aux_diffs[:30]:
        print("  aux_diff:", line)
    return 0 if len(pub_diffs) == 0 and non_aux_base > 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
