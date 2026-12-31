#!/usr/bin/env python3
"""No line over 120 columns in the files that people read: every Audit/ and Impl/ folder under Percolator/.

Run from any directory: python3 -B /path/to/repo/scripts/check_lines.py
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
LIMIT = 120

files = [p for p in sorted((ROOT / "Percolator").rglob("*.lean")) if {"Audit", "Impl"} & set(p.relative_to(ROOT).parts)]
long = [
    f"{p.relative_to(ROOT)}:{i}: {len(line)} columns, the limit is {LIMIT}"
    for p in files
    for i, line in enumerate(p.read_text(encoding="utf-8").split("\n"), 1)
    if len(line) > LIMIT
]
for line in long:
    print(f"ERROR: {line}")
print(f"LONG_LINES={len(long)} in {len(files)} Audit and Impl files")
sys.exit(1 if long or not files else 0)
