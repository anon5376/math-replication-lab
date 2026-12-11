# Offline proof replay

Read PROOF.md for the exact original-source scope and seam table. Standard Node.js is sufficient; no network access, external dependencies, or other archived proofs are required.

- Verify the bytes: `sha256sum -c SHA256SUMS`, or `node run.js --hashes`.
- `node run.js --controls` independently replays n-specific source, primitive, physical head/mean, large-aspect, and weighted pure-B tests.
- `node run.js --ideal` recomputes the exact two rational ideal ledger segments.
- `node run.js --frontier` recomputes and checks all disjoint boxed physical counts.
- `node run.js --aspect R` replays one required actual residual aspect, as listed in expected.json.
- `node run.js --full` replays all proof stages, including the independent R=4 direct certificate. This may take a substantial time; every result is printed as its stage finishes.
