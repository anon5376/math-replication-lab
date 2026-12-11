# The positive signed aspect construction satisfies Wilf

## Statement

Let R≥2 with R≡2 mod 6 and let s≥1 satisfy (R+1)s≡3 mod 8. Put
```
A=Rs+1, J=(A+s)/4, d=x=(J−4)/3≥1,
B=8A+1, u=(17A+1)/2, Z=4B+TA,
p=Z+x, h=Z+2x, a=Z+3x, b=5a−8x, w=4a.
```
For every even 0≤T<8d, the original numerical semigroup S=⟨8A,8B,8u,a,b⟩ has multiplicity 8A, exactly five primitive generators and strict Wilf: W=5(c−g)−c>0. This theorem concerns this explicit positive signed construction only.

## 1. Admissibility and true phase prices

The congruences make A,J,a odd and d integral. The oriented residues of p,h,a modulo A are 4+d,4+2d,J, all below the oriented residue (A+1)/2 of u; B≡1. The exact 2u=B+9A excludes two u from an old minimum. For each of those residues r, one u requires r+(A−1)/2 B letters, while no u requires r. Thus the exact old ⟨A,B,u⟩ Apéry value is rB. The actual p,h,a are strictly below these by T<8d. The old u is primitive since its least B-only representative has (A+1)/2 B letters. We have B<u<p, a>8A, a>u, b>8u, b<5a. Within the original semigroup the even atoms cannot use b or eight a; the odd a cannot use even atoms or the larger b; replacing b without itself would require at least five a modulo 8. The displayed generators are minimal and gcd is one since B is a unit modulo A and a is odd.

An original Apéry word has no m and no two even u letters (that replacement would add m). Reduce groups of three b by 3b=7a+8Z. For b count j∈{0,1,2}, the smallest compatible a count in phase t∈{0,…,7} is [t−5j]_8. Subtracting t a and dividing by eight gives offsets f in K={0,h,2h}, P={0,h,p}, Q={0,−x,p} across phase groups of sizes 2,3,3. The subsequent a count in divided units can be split modulo four, giving exactly 24 starts f+i u+k a per phase, i=0,1, k=0,…,3. The real ray 4a moves by +s modulo A since 4J=A+s.

Write v=p_0s+t'∈[0,A), 0≤t'<s. If w≥sB, any ray usage is dominated by actual s B letters at the same residue, so the exact ray/B price P(v)=vB. If w<sB, at nonnegative lift z the least cost uses the most +s letters, and equals
```
p_0w+t'B+(Rw+B)z+(w−sB)floor((t'+z)/s).
```
This increases between consecutive period seams; successive full block beginnings differ by Aw. The two candidates z=0 and z=s−t' suffice, giving
```
P(v)=min(p_0w+t'B,(p_0+R(s−t')+1)w).
```
This is a statement about true nonnegative integers, not a reduction discarding long physical windings. Denote α=sB and ω=min(w,α). In every case ω p_0≤P(v)≤ω p_0+B t'. In each group the original maximum adds t_i a to eight times its reduced maximum, t_i=1,4,7. With M the whole original maximum and µ the whole original Apéry mean, µ=3.5a+2 mean(K)+3 mean(P)+3 mean(Q). Since c=M−m+1 and g=µ−(m−1)/2, one has W=4M−5µ−3(m−1)/2.

## 2. Exact quarter model and transfer

Give f=0,h,2h,p,−x labels c_f=0,2,4,1,−1, weight ℓ_f=0,1,2,1,0 and γ=0,6,12,11,5. Let j=3k+6i+c_f, ν=(R+1)/3, μ=νj−2i, c_0=γ+4i+k. An actual start has raw oriented position (μs+c_0)/4 and price in [(ℓ_f+k)a−2x,(ℓ_f+k)a+u]. In the ideal period Rs use position μs/4 and price (ℓ_f+k)a. Write λ=w/(sB). The ideal ray cost in units sB is p_0 min(λ,1)+t'/s, provisionally ignoring the extra true seam. At a quarter-cell integer J_0, set r_4=(J_0−μ) mod4, p_0=floor(((J_0−μ) mod4R)/4). Four times the ideal reduced left value, q_{ij}, is the minimum over the 24 starts of
```
(ℓ_f+k+4p_0)λ+r_4       on λ≤1,
(ℓ_f+k)λ+r_4+4p_0       on λ≥1.
```
Put h_{ij}=(q_{ij}+1)/4, the reduced ideal right limit. The ideal whole mean is µ_id=7λ/8+1+Σ_i w_i Σ_j q_{ij}/(16R), w_i=2,3,3. Our chosen normalized head score is
```
L_{ij}=4(t_i λ/4+8h_{ij})−5µ_id−(32/(15R))h_{ij}.
```

### Exact ideal certificate

For fixed fine t and J_0=4q+t, there is one cyclic q wrap per true start. Partition at all such positions. On a strip p_0=q+c is affine and each start's r_4 constant, so all origins have common q slope +4λ (cheap) or +4 (heavy). Take the exact lower envelope of price-affine intercepts and split at its rational switches. The exact strip sum is one arithmetic progression and the peak at the final integer. Merge all events, summing actual ideal weights and testing one real fixed head at both ends of each common price interval. The tested score is affine across the interval, including by continuity at ties. Hence the entire real λ interval is covered, not a sampled price grid.

The ideal stage of the attached offline runner proves on 0≤λ≤(R+1)/3+1:
- R=2: max L_{ij}≥43/16, three exact common pieces.
- R=8,14,…,1634: max L_{ij}≥23/8+(R/4)min(λ,1), 1,632 exact common pieces. Split λ=1.

### Physical transfer, R≥8

Normalize v=r−(μs+c_0)/4+U A. The raw range [−x,(19R+13)s/12+19/4] gives U∈[−1,2]. The correction to the ideal period Rs is δ=U−c_0/4. Its true bounds are −4≤δ≤3/4. If U=−1 the only negative raw start is f=−x,i=k=0, giving δ=−9/4. For c_0≥17 the only starts are 2h,i=1,k≥1 or p,i=1,k≥2, with j≥13 and raw index>A, hence U≥1. All other c_0≤16 give the lower. If U=2, raw>A is necessary and c_0≤4 impossible: such starts have f=0 and raw ≤max(3J,(A+1)/2)<A. If U=1,c_0=0 the raw start would be zero, also impossible. This proves the upper.

For actual upper compare to the ideal winner at r−17/4. The actual forward local movement is in [1/4,5]; ideal prices grow at most B per unit, with nonpositive jumps. The exceptional actual v=Rs has moved coordinate congruent to zero but strictly positive, so can be charged at the nonperiodic last endpoint (the p_0=R price is no larger than its left limit). The actual first term is the modeled upper when cheap, and pure B when heavy. A preceding unit-box integral and one extra real point contribute at most 2B (the ideal peak ≤RsB). The reduced mean is at most ideal+7B+u.

For a chosen ideal reduced head H=sB h_{ij}, probe the real integer r=floor(edge−3/4−H/(Rw)), edge=(J_0+1)s/4. The zero start gives H/(Rw)≤1+s/(15R) since w/B≥15. Retreat and the largest backward correction are <23/4+H/(Rw)≤27/4+s/(15R)<s/4 at R≥8,s≥29. Thus the real corrected point remains strictly inside the chosen preceding fine quarter and below the forward seam by at least H/(Rw)>0. The actual optional positive seam costs ≥Rw(s−t')≥H, with no sign assumption across w=sB. The realized head is at least H−B(6+H/(Rw))−2x. Combining both bounds and 64x+40u+12A<380A≤47.5B gives W≥sB L_{ij}−520B+1.5. The old p gap gives λ<(R+1)/3+11/s+8d/(sB)<(R+1)/3+1 at s≥29. Since min(λ,1)≥15/s, strict Wilf follows whenever 23s+30R>4160.

### First aspect, R=2

The same original chart has U∈[−1,3] by the raw range, hence δ∈[−23/4,3]; only these wider bounds are used here. The upper compare to r−6 has actual forward drift in [1/4,9], giving reduced mean ≤ideal+11B+u with the same exceptional endpoint and discretization. Choose r=floor(edge)−b_0 with b_0=4+ceil(H/(Rw)); H/(Rw)≤s/15. At s≥325 this stays safely in the preceding fine quarter with every origin and leaves forward clearance at least b_0−3, blocking the true extra seam at cost ≥H. The reduced lower loss is at most B(12+H/(Rw))+2x. Hence W≥sB L_{ij}−872B+1.5>0 by L_{ij}≥43/16. The old p gap fits the same ideal λ ceiling.

## 3. Finite original complement

The remaining physical rows up to R=1634 are R=2 with s≤324 (s≡1 mod8 and d≥1 imply s=9,…,321), and R=8,14,…,1634 with s≤max(27,floor((4160−30R)/23)). Use actual r=q s+t with one final extra point (R,0), not the ideal chart. For each fixed true t, at a start C with position o=C modA, its residual v=[qs+t−o]_A has at most one normalization switch at ceil((o−t)/s). Between switches, p increases by one with q and t' is unchanged. Then all true cheap price options have slope +w in q, or all pure B options slope +sB when heavy. Exact minima, sums, maxima follow from the one affine progression on each strip. At fixed R,s, as even T changes, the actual positions stay fixed modulo A and all real pure/zero/seam prices are nondecreasing; the original phase chart remains a bijection. Therefore F and g are nondecreasing, and any even interval [L,H] is certified by 4(F(L)+1)−5g(H)>0. A failed interval bound is bisected, not pruned. Genus arithmetic uses exact integers and BigInt for combined phase sums. The full runner checks 1,163 physical (R,s) rows and covers 3,816,004 physical prices by 7,135 accepted intervals, evaluating 14,270 actual endpoints.

## 4. Large aspect analytic bridge

### 4A. Moderate w≤sB, s≤403, R≥1634

Physical s≥17 since w>16B. The uniform actual relation w p_0≤P(v)≤w p_0+sB uses both original later prices and requires no fine clearance. Each physical phase supplies the 12 ideal coarse slots κ=jR/12. For actual r=q s+t,
```
p_0=q−κ+UR+E_c,quad E_c=(t−t')/s−(3k+c_f)/12+δ/s,
```
so |E_c|<3 at s≥17. The coarse directed function G(q)=w min_j[(q−jR/12)]_R has height H=Rw/12 and mean H/2. Compare each actual upper to the ideal winner at q−3; its corrected movement lies strictly between zero and six, and p_0≤R even at the extra physical point, so physical p_0 is no greater than the ideal distance plus six. Add sB and the physical anchor cap 5a+u<1.5w. Unit-box rounding and the extra actual point add ≤2w. Each reduced mean ≤H/2+10w+sB. Choose literal q=floor(R/12)−3,t=0; every ideal distance at q lies between R/12−4 and R−3, hence physical p_0≥R/12−7 without crossing. This gives a true reduced head ≥H−7w−x. Hence W≥10.5a+(R−624)w−40sB−32x−12A+1.5>0 because R≥1634, s≤403, w>16B.

### 4B. Moderate w≤2sB, s≥405, R≥740

This is the large-s part of the joined rectangle. For each physical phase origin pair use coarse slot κ=jR/12 and fine slot θ=((ν j−2i) mod4)s/4. Every coarse j is represented for i=0 and i=1 (the three outside labels are all classes modulo three), with the two fine slots opposite and of parity j. This is a genuine paired product model; two unrelated nearest origins cannot be independently combined. Put C=R/12, D=s/4, U_0=Cω, V=DB, and use G(q,t) equal to the least sum of forward coarse and fine distances at these paired origins, priced ω and B. Inside each coarse/fine intersection, the value is the ordinary within-cell distance sum plus 0 in a parity match or min(U_0,V) in a mismatch. Consequently H=U_0+V+min(U_0,V), mean H/2.

Use |E_c|<3 and |δ|≤6, both weaker consequences of the source bounds. For an upper value compare G(q−4,t−6) at the same genuine anchor: coarse forward movement is positive and ≤7 even at final p_0=R, and fine positive movement ≤12. Add 5a+u<1.5w, then preceding unit-box integration costs at most ω+B and the single extra point at most H/A<ω+B. Thus each real reduced mean ≤H/2+12ω+14B, using w≤2ω.

Take a true head at q=floor(C)−4 and t=floor(2D)−b_0, with b_0=7+ceil(H/(Rw)) when cheap, 7 otherwise. All ideal coarse distances are in [C−5,R−4], and all ideal fine distances in [D−b_0−1,s−b_0]; since b_0≤9+D/24 the corrections cannot make them wrap. This is a mismatch cell, so the ideal value ≥H−5ω−(b_0+1)B. The real increasing candidate is at least H−8ω−(b_0+7)B−x. Any actual cheap seam is ≥H−x since its fine backward distance is at least b_0−6 and costs Rw per unit. In the cheap case H≤2U_0+V and B/(Rw)<1/24 give b_0+7≤16+V/(Rw); the pure case is no worse. The reduced physical lower is therefore H−8ω−16B−V/24−x. The original lower W is 10.5a+12H−736ω−1072B−(4/3)V−32x−12A+1.5. Since H≥U_0+V, it suffices that (R−736)ω+((8/3)s−1072)B>44A, which holds at R≥740,s≥405 (ω≥128A). This supplies the previously needed moderate large-s rectangle at both price orderings.

### 4C. Heavy w≥sB, all s≥1 for R≥1634 (also s≥405 for R≥740)

Every true ray can be replaced by pure B. Use weighted ideal forward positions jA/12 and ideal weights (ℓ_f+k)a. Each slot has the lower weight of k modulo two, so the period-six weights (units a) are K=(0,3,1,1,2,2), P=(0,1,1,1,2,2), Q=(0,1,1,1,2,0). True positions differ by <E=ceil(13s/12+7) from these positions and weights by [−2x,u]. Put D_0=BA/12, λ_0=a/D_0<2 by the original p-gap. Using the own-slot forward cost gives whole ideal mean ≤D_0(4+12.5λ_0). The ideal Q head just before the end of slot 4 has reduced value D_0(1+min(2λ_0,λ_0+1)), by the exact six preceding candidate lines (the other offsets are λ_0+2, λ_0+3,4,5 in units D_0). Thus the ideal original score at phase 7 is ≥D_0(12+29.5λ_0) below λ_0=1 and ≥D_0(44−2.5λ_0) above; throughout at least BA.

Use actual target r=floor(5A/12)−E−1 for a lower head: if A/12>2E+2, the true forward residue at every origin remains in the genuine same ideal interval, dropping head by at most (2E+2)B+2x. The actual mean compares to ideal target r−E, costs at most (2E+1)B+u per reduced phase by forward monotonicity and one-sided integration. Hence W≥BA−(144E+104)B−64x−40u−12A+1.5. At s≥1, E/s≤13/12+8, so the subtraction divided by sB is ≤1466.5 and R≥1634 suffices. At s≥405 the same ratio is below 160 so R≥740 suffices as well. In both ranges A/12>2E+2. This proves the heavy side at s=1 and completes the large-s all-price joined rectangle with section 4B. Since physical s is odd, there is no gap at s404.

## Replay

Run `node positive-signed-master.js --full`. This is offline, requires no packages or services, and executes the exact ideal and finite stages and both literal control stages; `--ideal`, `--finite`, `--controls`, or `--quick` can be selected. Expected full totals: 273 aspects / 1,635 rational ideal pieces; 1,163 physical rows / 3,816,004 even prices / 7,135 certified intervals / 14,270 endpoint evaluations. Independent true-source controls include both sides of w=sB at s29 and s403, actual s1 and its maximal old-admissible price, the s≥405 joined rectangle and the actual 99-wrap original head with its prior gap.
