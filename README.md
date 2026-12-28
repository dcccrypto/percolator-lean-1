# Check the live exchange

Runs on GitHub's machines, free, in your own copy. It answers two questions about Percolator's exchange on Solana mainnet:

1. **Is the program on the chain the published one?** Builds [percolator-lean](https://github.com/aeyakovenko/percolator-lean) `54c7ebe` with its own compiler and compares all five files with the chain, byte by byte. It fails if a byte differs or if anybody can replace a program.
2. **Is the vault rule proved?** Has Lean check the proof of `Headline.StaysSane` from the first line, and that it assumes nothing but Lean's three standard axioms.

**How:** Fork, open Actions, choose "Check the live exchange", Run workflow.

**What it does not show:** that the compiled file does exactly what the source does (the compiler checks that itself, this is no proof in Lean yet), that the rule says what you think (read [`Headline.lean`](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Audit/Headline.lean)), that prices are right, or that Solana has no bug. See [`AUDIT.md`](https://github.com/aeyakovenko/percolator-lean/blob/main/AUDIT.md).

Core, its proofs and the compiler are Anatoly Yakovenko's work. These scripts are not from them.
