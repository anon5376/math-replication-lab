# Signed negative remainder seven: exact offline proof packet

This packet is self-contained and has no dependency on proofs for other offsets, on any cloud service, or on third-party software beyond Node.js. Preserve all file names. The theorem, precise original generator condition, and exhaustive seam table are in PROOF.md. Quantities represented as strings in the JSON output are exact integers.

Verify the inputs first:
    sha256sum -c SHA256SUMS
    node run.js --verify-hashes

Recommended replay order:
    node run.js --quick
    node run.js --stage r4-direct
    node run.js --stage analytic-regressions
    node run.js --stage middle-transfer
    node run.js --stage middle-ideal
    node run.js --band 10 10
    node run.js --band 754 898
    node run.js --band 2500 2548

To replay the entire packet, including all of the checked finite ledger, run:
    node run.js --full

The last command can take a substantial time. It writes each completed band to stdout and checks the exact frozen counts. You can instead run each row of expected.json separately as node run.js --band LO HI. Choose the listed pairs to reproduce the same compressed-interval and endpoint counts. The legitimate aspect stride is six. Range counts are not interpolation: the runner asserts the last aspect of each listed row abuts the first actual aspect of the next.

The seven standalone stage files handle the real winding obstruction, aspect-four infinite-width transfer, aspect-four bounded widths, independent analytic spot checks, large-width transfer, the complete rational ideal calculation, and literal original seam controls. The finite-kernel.js library is loaded by run.js. The replay exports no files, requests no network access, and uses no previously cached computation.

Terminology: a price is one actual even T in one admissible (R,s) row. A direct interval certifies all of its prices by endpoint cross margin, and is not a count of individual source shortest-path computations. Ideal transfers and heavy exclusions account for distinct actual prices. The ideal rational intervals are not source-price counts.

Alternative independently checked late analytic completion: read ANALYTIC-PROOF.md, verify SHA256-ANALYTIC and run node run-analytic.js --full. Its smaller direct frontier is an alternative proof, not another source-price tally to add.
