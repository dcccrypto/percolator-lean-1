# Percolator — Cross-margin perpetuals on Solana

**Research software. No independent production audit is claimed.** Provided under the
[Apache License 2.0](LICENSE), “AS IS”, without warranty.

A cross-margin perpetuals engine written in Lean 4 and compiled to sBPF v3 with
[`lean-svm`](https://github.com/aeyakovenko/lean-svm) (pinned at `7f545795dafe1424c436162726da5c09634775c0`).

## What a human has to read

Lean checks the proofs, about 190,000 lines in the folders `Proofs`. Nobody has to read them. Lean cannot check that a
promise says what you want it to say, or that no promise is missing. That is the part for a human, and it is small.

**Start here, about 1,400 lines:** four pages say what Core, the program that holds the money, promises to everybody.

1. [Headline](Percolator/Core/Audit/Headline.lean): capital, isolation between markets, new markets, safe pools. The
   text at the top of the page also says what is **not** promised.
2. [Never](Percolator/Core/Audit/Never.lean): what never happens, whatever anybody does.
3. [Exit](Percolator/Core/Audit/Exit.lean): nobody's money gets stuck.
4. [BooksClose](Percolator/Core/Audit/BooksClose.lean): why a winner can get less when a market ends, and how
   much less at most.

Then read [what is assumed about Solana](AUDIT.md#4-what-is-assumed-about-solana) and
[what is not covered](AUDIT.md#5-what-is-not-covered). A promise is worth no more than its assumptions.

**Go on only as far as you need:**

| Your question | Read | Lines, about |
|---|---|---|
| What exactly does one operation of Core do? | its promises, then its code: [the table](AUDIT.md#3-core-one-operation-at-a-time) | 100 to 500 |
| Is something missing in Core's promises? | all promises and all code of Core, same table | 3,800 + 4,000 |
| Can I trust another program here? | its promises and its code: [the programs](AUDIT.md#1-the-programs) | 900 to 2,500 each |
| Is the model of Solana right? | [lean-svm's own audit guide](https://github.com/aeyakovenko/lean-svm/blob/main/AUDIT.md), once for all programs | see there |

How to read a promise page: a `def … : Prop` without parameters is a promise, with a comment in plain English above it.
The other definitions are the words that it uses. If comment and definition differ, the definition counts. Two commands
check that every promise has a proof:

```bash
lake build --wfail Percolator
lake env lean -DwarningAsError=true scripts/AxiomAudit.lean
```

**Still to be trusted, not proved:** that the compiled bytes do what the Lean programs do
([below](#programs-and-bytes)). [AUDIT.md](AUDIT.md) is the full guide, with warnings for traders, investors, market
creators and bidders.

---

## Programs and bytes

The promises are proved about the Lean programs. `scripts/build-and-test.sh` compiles 11 programs with `lean-svm build
--certify`: the pinned compiler runs its checks on each compile, as native code, and Lean's kernel checks nothing
about that one program. They are the 9 programs of [`programs.json`](programs.json), the test program `TestMatcher`
and `noop.so`. `programs.json` pins the size and SHA-256 of each of the 9, the compile reproduces them, and the script
fails if one differs.

**There is at the moment no theorem in this repository that ties a promise to the bytes.** That is
[lean-svm#173](https://github.com/aeyakovenko/lean-svm/issues/173).

**Outside the model:** Agave's loader, interpreter and JIT, that the deployed bytes are these programs, that upgrade
authorities are removed, and what the issuer of a collateral mint may do.

---

## Quickstart

Uses the Lean toolchain in [`lean-toolchain`](lean-toolchain) and Rust/Cargo in [`svm-runner`](svm-runner). Run from
the repository root:

```bash
# Build all Lean programs & proofs
lake build --wfail Percolator

# The axioms of every declaration, and a proof for every sentence of the pages
lake env lean -DwarningAsError=true scripts/AxiomAudit.lean

# Fresh independent kernel check of Percolator.Core.Proofs.Program via leanchecker
./scripts/check-kernel.sh

# Check module reachability, the lean-svm pin, and doc anchors
python3 -B scripts/check_orphans.py
python3 -B scripts/check_lines.py
python3 -B scripts/check_certified_artifacts.py --no-build-dir
python3 -B scripts/check_docs.py

# Compile and --certify the 11 programs, then run the stories on LiteSVM
./scripts/build-and-test.sh

# Compare the compiled programs with programs.json
python3 -B scripts/check_certified_artifacts.py --check-build-dir build
```

