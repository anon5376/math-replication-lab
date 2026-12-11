# Exact negative-thirteen proof replay

This directory is an independently readable offline certificate for the stated physical chart. Use a standard Node.js installation; no network, nonstandard libraries, or cached source data are needed.

- Read PROOF.md for the actual theorem and all disjoint seams.
- Verify pinned bytes with `sha256sum -c SHA256SUMS` or `node run.js --hashes`.
- `node run.js --controls` checks representative original graphs and true physical phase controls.
- `node run.js --ideal` independently recompiles all rational leading intervals.
- `node run.js --frontier` recomputes the exact physical finite-box cuts.
- `node run.js --aspect R` reproduces the matching checked raw aspect; choose a recorded R in expected.json.
- `node run.js --full` runs the entire offline certificate. This is substantial compute and prints completed stages. The four exact engines are preserved for precise deterministic replay of all disjoint raw aspect rows.
