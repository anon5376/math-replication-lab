# Seven omissions, two triples and all membership counts four: exact closure

## 1. Actual scanner forces one support shape

For a potentially unpaid scanner with membership four, its three outside omissions must forbid three different actual head pairs at level zero. This is necessary by the single-scanner/drop-blocker proof: with three or fewer drops the only possible short failure is length two with three drops; with four drops all centered omissions are uniquely blocked, so any pair not forbidden by an outside term is available at every level.

If the triples omit the same axis, all three other axes are in both triples, hence their outside omissions are all pairs which together would require all six distinct pairs, impossible with five. Thus the missing axes are distinct; call them gates A,D. Call the other two core axes B,C. The complement triangles of B and C force exactly the five pair supports $AB,AC,AD,DB,DC$, with no BC omission. The two triples are ABC and DBC. Repeats of pairs are thereby impossible.

The scan on A contains three outside omissions $DB,DC,DBC$. To threaten all three pairs, their exact two-blocker pairs must be $DB,DC,BC$ respectively. The actual fixed $x_D$ is therefore at least the D-threshold in the triple DBC, strictly below both D-thresholds in pair DB and DC. Likewise from the D scan, the A-threshold in the triple ABC is strictly less than the A-threshold in each of AB and AC. Those two strict comparisons will be imposed in the formal profiles.

## 2. At most one high pure extent if all scans can fail

In this all-four case, any axis of pure extent at least four can fail only in the length-two, three-drop case. Its centered terms have thresholds $1,1,1,2$; the three threshold-one terms have distinct single blockers, and the threshold-two term stops the actual selected fibre.

Two large gate axes A,D cannot both fail. At a bad A scan, the outside blocker condition on the DBC triple requires $x_D\ge1$, and the only centered term that can supply the D-head drop is AD, with A-threshold one. If D were also such a large failed scanner, the same pair has D-threshold one. But then the actual A=1 word of that bad A-fibre would already be absent at $x_D\ge1$.

Two large core axes B,C cannot both fail. On a bad B-fibre its C-head drop comes from one of the two triples, say DBC; then its B-threshold is one, while the other triple ABC has strictly smaller C-threshold, because it is either the stopper or controls A and hence its C-threshold is already met by the actual fixed $x_C$. For C to fail as well, it needs a triple of strictly larger B-threshold to cut B. The only option is ABC, so the two triples' B,C exponents must be $(1,2),(2,1)$. On that bad B-fibre the stopper is ABC, requiring $x_C\ge1$. On the bad C-fibre, DBC would be its stopper, so both centered pairs CA,CD have C-threshold one. An outside pair AC on the bad B-fibre then cannot have both blockers: it requires $x_C<1$. Contradiction.

A large gate A and large core B also cannot both fail. The bad A scan has AD A-threshold one to supply the D-head drop. On a bad B-fibre the outside pair AD needs both blockers, hence $x_A=0$. The two B-centered terms BA and ABC then both necessarily have an outside blocker at A: neither can stop the fibre, and both would have to supply a distinct threshold-one drop, but could only cut the *same* A-head at level one. Contradiction. Symmetry covers the other gate/core combinations.

Thus at most one pure extent can be at least four. If it is at least five, the physical repeated-tail bound pays: all other extents at most three give retained $|L_2|\ge|L_1|/4$, and $(p-1)(p-4)\ge4$. Enumerate only extents $1\le p_i\le4$, at most one 4, sorting the gate widths and core widths independently (these are actual support symmetries).

## 3. Exact small certification with a literal scanner filter

The omitted catalogue enumerates the two role-specific gates with the strict comparisons in Section 1, and the independent AD pair. If the gate widths tie, exchange entire gate roles to keep only one ordering. This includes every potentially negative profile. On each case, test whether any axis already has a good scanner as follows. For that axis search all possible true outside words capable of three distinct two-blocker pairs (the outside pair thresholds give coordinate upper bounds; the outside triple, if present, needs exactly the core pair as blockers and imposes the lower bound on its gate). For any outside x in these ranges the initial heads have pure extents, because the outside terms all have two blockers. The first absent scanned level is the smallest threshold of any centered omission with **no outside blocker**, or the pure extent plus one. A centered omission with one blocker reduces its corresponding head cap at its threshold, allowing exact staircase-run counts at each coordinate. No other omission can reduce one head while the actual fixed outside word is held. There can be a possibly unpaid fibre only at length two with exactly three drops, or length three/four with four drops and insufficient square-run sum. At all other lengths or break counts, the preceding head arguments pay exactly. If the test has no possible outside word for one scan, the centroid is certified.

The ledger enumerates 12,637,667 formal profiles; 12,637,658 already have such a good scanner. The other nine (each cardinal at least 31) have exact nonnegative 4×4 integer-Cramer dual certificates of $\bar w\le3H/4$ on all their positively weighted roofs. No approximate result is used for acceptance, and no formal shape is asserted cyclically realizable.

Reproduce with `node two-triples.js`.
