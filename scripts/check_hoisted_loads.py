#!/usr/bin/env python3
"""Lint: account-data loads that can run before (or without) a size check on the same account.

Why: on mainnet/devnet (SIMD-0460 `virtual_address_space_adjustments` + account-data direct mapping) a load at an
offset >= data_len faults the instruction (AccountDataTooSmall / InvalidRealloc). Lean's `do` notation lifts every
`(<- ...)` in a statement to the front of that statement, so `(<- dataLen a) >= N && (<- loadU64 (dataPtr a) 8) == x`
performs the load even when the size test fails.

Rules (heuristic, text based):
  H  one statement contains a `(<- ... dataLen A ...)` size test AND a data load of the same account A
     (`loadU8/16/32/64 (AccountView.dataPtr A)`, `tag A`, `word A`, or via an alias `let d := AccountView.dataPtr A`).
     Definite bug shape unless the load is inside a nested `do` block. Exit status 1.
  O  inside one `def`, the first data load of account A comes textually before the first `dataLen A` test, or A is
     loaded but never size-tested in that def. Review item (the size may be checked by a helper). Reported, exit 0
     unless --strict.
usage: check_hoisted_loads.py [--strict] Percolator/*.lean Percolator/Core/*.lean
"""
import re, sys, glob

ARROW = r"\(\s*(?:←|<-)\s*"
ARROW_ANY = r"(?:\(\s*)?(?:←|<-)\s*"   # `(<- f x)` or statement-level `let y <- f x`
LOAD_FN = r"(?:loadU8|loadU16|loadU32|loadU64|loadPubkey|tag|word|pubkeyEq)"

def indent(l):
    return len(l) - len(l.lstrip())

def split_block(lines, base):
    """Split lines (list of (lineno, text)) into statements at indent == base; nested `do` blocks (lines deeper than
    a line that ends in `do`) are removed from the parent statement and returned as their own statements."""
    out, cur = [], []
    def flush():
        if not cur: return
        keep, nested, k = [], [], 0
        while k < len(cur):
            ln, t = cur[k]
            keep.append((ln, t))
            if re.search(r"\b(do|then|else)\s*$", t.strip()):
                sub = []
                m = k + 1
                while m < len(cur) and indent(cur[m][1]) > indent(cur[0][1]):
                    sub.append(cur[m]); m += 1
                if sub:
                    nested.append(sub)
                    k = m
                    continue
            k += 1
        out.append((keep[0][0], " ".join(x[1].strip() for x in keep)))
        for sub in nested:
            out.extend(split_block(sub, indent(sub[0][1])))
    for ln, t in lines:
        if not t.strip() or t.strip().startswith("--"): continue
        if cur and indent(t) <= base:
            flush(); cur.clear()
        cur.append((ln, t))
    flush()
    return out

def statements(body):
    lines = [(i + 1, l) for i, l in enumerate(body)]
    # body[0] is the `def` header (maybe several lines until `:= do`)
    k = 0
    while k < len(lines) and not re.search(r":=\s*(do)?\s*$", lines[k][1]) and k < 12: k += 1
    rest = lines[k + 1:]
    rest = [x for x in rest if x[1].strip()]
    if not rest: return []
    base = indent(rest[0][1])
    return split_block(rest, base)

def analyse(path, strict):
    src = open(path, encoding="utf-8").read().split("\n")
    hits_h, hits_o = [], []
    defs, cur = [], None
    for i, l in enumerate(src):
        if re.match(r"^(private\s+)?(def|partial def|theorem|lemma|instance|abbrev)\b", l):
            if cur: defs.append(cur)
            cur = [i, []]
        if cur: cur[1].append(l)
    if cur: defs.append(cur)
    for start, body in defs:
        name = re.match(r"^\S+\s+(?:\S+\s+)?(\S+)", body[0]).group(1) if body else "?"
        if not any(re.search(ARROW, b) for b in body): continue
        alias = {}  # alias var -> account
        for b in body:
            m = re.search(r"let\s+(\w+)\s*(?::=|←)\s*\(?AccountView\.dataPtr\s+(\w+)\)?\s*$", b.strip())
            if m: alias[m.group(1)] = m.group(2)
        first_load, first_len = {}, {}
        for ln, stmt in statements(body):
            lns = start + ln
            lens = set(re.findall(ARROW + r"(?:AccountView\.)?(?:dataLen|size)\s+(\w+)\s*\)", stmt))
            loads = set()
            for m in re.finditer(ARROW_ANY + LOAD_FN + r"\s+\(?(?:AccountView\.dataPtr\s+)?(\w+)\)?[^)]*\)?", stmt):
                v = m.group(1)
                if v in alias: loads.add(alias[v])
                elif re.search(r"AccountView\.dataPtr\s+" + re.escape(v) + r"\b", m.group(0)): loads.add(v)
            for m in re.finditer(ARROW_ANY + r"(?:tag|word)\s+(\w+)\s", stmt): loads.add(m.group(1))
            for v in lens: first_len.setdefault(v, lns)
            for v in loads: first_load.setdefault(v, lns)
            for v in lens & loads:
                if "do " not in stmt.split("then")[-1][:4]:
                    hits_h.append((lns, name, v, stmt[:140]))
        for v, ll in first_load.items():
            if v not in first_len:
                hits_o.append((ll, name, v, "loaded, no dataLen test in this def"))
            elif first_len[v] > ll:
                hits_o.append((ll, name, v, f"first load at {ll} precedes first dataLen test at {first_len[v]}"))
    return hits_h, hits_o

def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    strict = "--strict" in sys.argv
    files = [f for a in args for f in glob.glob(a)] or sorted(glob.glob("Percolator/*.lean") + glob.glob("Percolator/Core/*.lean"))
    bad = 0
    for f in sorted(files):
        h, o = analyse(f, strict)
        for ln, name, v, s in h:
            print(f"{f}:{ln}: H hoisted load: `{v}` is size-tested and loaded in one statement (in {name}): {s}"); bad += 1
        for ln, name, v, s in o:
            print(f"{f}:{ln}: O review: account `{v}` {s} (in {name})")
            if strict: bad += 1
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
