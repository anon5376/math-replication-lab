# The negative signed aspect construction satisfies Wilf

## Statement

Let R≥4 with R≡4 mod 6 and let s≥1 satisfy (R−1)s≡5 mod 8. Write
```
A=Rs−1, J=(A−s)/4, d=x=(J−2)/3≥1,
B=8A+1, u=(17A+1)/2, Z=2B+TA,
p=Z+x, h=Z+2x, a=Z+3x, b=5a−8x, w=4a.
```
For every even 0≤T<8d, the original numerical semigroup S=⟨8A,8B,8u,a,b⟩ has multiplicity m=8A, five primitive generators, and satisfies strict Wilf: W=5(c−g)−c>0, with true conductor c and genus g. This is a theorem about this explicit signed construction only.

## 1. Original admissibility and exact phase model

The congruences give A and J odd, s odd, and d integral. In orientation by B modulo A, which here is literal orientation since B≡1, the residues of p,h,a are 2+d,2+2d,J, all below the oriented residue (A+1)/2 of u. The exact replacement 2u=B+9A excludes two u from any old Apéry minimum. For any r in the displayed range, one u requires r+(A−1)/2 B letters rather than r, so the exact old ⟨A,B,u⟩ minimum is rB. Now p=(16+T)A+(2+d), h=(16+T)A+(2+2d), a=(16+T)A+J lie below those minima by T<8d. The old u is primitive over ⟨A,B⟩ because its least B-only representative has (A+1)/2 B letters. We have B<u<p, a odd, a>8A and a>u, b>8u, and b<5a. The three even original atoms cannot use b or eight a; among the even atoms old minimality applies. The odd a cannot use even atoms or the larger b. Any replacement of b using even atoms and a must have at least five copies of a modulo 8, which would exceed b. Cofiniteness follows from gcd(A,B)=1 and a odd. These are original checks, not merely properties inferred from a quotient. The parity quotient has six primitives: its extra odd (a+b)/2=3a−4x is below 3a, and b's only possibly cheaper mod-4 replacement is one a plus 4p, excluded by the actual old p-gap. Any two copies of (a+b)/2 exceed b, and one with two a exceeds b.

An original Apéry minimum has no m and cannot contain two even u letters (such a replacement adds m). Reduce any three b via 3b=7a+8Z. For phase t=0,…,7, the smallest a count given b count j=0,1,2 is [t−5j]_8. Subtracting t a and dividing the remaining price by eight gives f in K={0,h,2h}, P={0,h,p}, or Q={0,−x,p} for phase groups of sizes 2,3,3 respectively. In each group split the remaining a count modulo four after division by eight. Thus the exact reduced phase has all 24 starts f+i u+k a, i=0,1, k=0,…,3. The added ray of physical price w=4a moves by −s because 4J=A−s.

For normalized residual v=p_0s+t'∈[0,A), the literal z-th positive wrap of a negative ray first occurs at
```
N_z=ceil((zA−v)/s)=Rz−p_0−floor((t'+z)/s),
filler=(t'+z) mod s,       z≥1.
```
Within one physical wrap the price grows in N, so only the first N_z matters. Within a block of equal floor((t'+z)/s), its price grows with z; successive full-block starts add Aw. Along with zero, only z=1 and z=s−t' are necessary. The exact three price options are
```
vB,    (R−p_0)w+(t'+1)B,    (R(s−t')−p_0−1)w.
```
At t'=s−1 the nominal middle exceeds the last and can be discarded. The model remains exact at s=1. The maximum in each original group adds respectively t_i a with t_i=1,4,7 to eight times the reduced peak; the average over the original Apéry set is µ=3.5a+2 mean(K)+3 mean(P)+3 mean(Q). If M is the maximum, c=M−m+1 and g=µ−(m−1)/2, so W=4M−5µ−3(m−1)/2.

## 2. Weighted quarter model and physical transfer

Use the auxiliary period A_0=Rs and λ=w/(sB). Label f=0,h,2h,p,−x by c_f=0,2,4,1,−1 and ℓ_f=0,1,2,1,0, and γ=0,2,4,5,3, respectively. At physical start f+i u+k a put j=3k+6i+c_f, ν=(R−1)/3, μ=νj+2i, c_0=γ−k. Its raw oriented index is (μs+c_0)/4, while its price differs from (ℓ_f+k)a by between −2x and u. Its ideal position is μs/4 mod A_0; model the first two choices by d_0(p_0)+θ in units sB, where d_0(p_0)=min(p_0,λ(R−p_0)), θ=t'/s. The extra true seam is handled below, not assumed away.

At a quarter cell J_0 the reduced ideal left value q_{ij}/4 is the minimum of all 24 ideal starts, with each start producing the two lines
```
(ℓ_f+k)λ+r_4+4p_0,        (ℓ_f+k+4(R−p_0))λ+r_4,
r_4=(J_0−μ) mod4,    p_0=floor(((J_0−μ) mod4R)/4).
```
Thus h_{ij}=(q_{ij}+1)/4 is the reduced ideal right limit of this cell. The original ideal mean (units sB) is µ_id=7λ/8+1+Σ_i w_i Σ_j q_{ij}/(16R), w_i=2,3,3. For each cell define
```
L_{ij}=4(t_i λ/4+8h_{ij})−5µ_id−(32/(7R))h_{ij}.
```

### Exact finite ideal certificate (master runner ideal stage)

For fixed phase and fine quarter t, write J_0=4q+t. If μ=4a_0+b_0 mod4R, the ideal normalization of a start has p_0=(q−c') modR, c'=(a_0+1_{t<b_0}) modR. Partition q at these start positions. In a strip q∈[l,r], the exact score q_{ij} is min(4q+U(λ),−4λq+D(λ)); U and D are the two exact lower affine envelopes of starts within that strip. Build each by sorting slopes and keeping increasing exact price switch points. On each such piece, the integer last increasing point is floor((D−U)/(4(1+λ))) clipped to [l−1,r]; every possible integer crossing is recorded as an exact rational event. The sum on the strip is two arithmetic progressions; the largest head occurs at this point or the successor. This holds even at λ=0; adjacent prices coincide at a switch and all interval endpoints are valid by continuity. Merge every strip's events, keeping exact sums and candidate head lines. The checker uses one real head line at both exact endpoints of every common price interval. Affine interpolation proves the entire interval, not a price grid.

The exact computed model theorem on 0≤λ≤(R−1)/3+1 is:
- R=4: max L_{ij}≥43/16, three exact pieces.
- For every R=10,16,…,4852: max L_{ij}≥23/8+(R/4)min(λ,1), 658,116 exact pieces; split at λ=1 before comparing affine endpoints.

### Physical transfer

Normalize real v=r−(μs+c_0)/4+UA into [0,A), so its residual relative to the ideal modulus Rs is corrected by δ=−U−c_0/4. In the ranges used here U∈[−1,2] by the raw origin limits [−x,(19R−13)s/12+5/4]. The **correlated** true bounds are δ∈[−11/4,3/4]: U=−1 forces the only negative raw start f=−x,i=k=0, giving δ=1/4; otherwise c_0≥−3 gives the upper. For U≤1 use c_0≤5 on the lower. For U=2 the raw index must exceed A, but c_0≥4 can only arise from p,k≤1 or 2h,k=0. Their raw indices are ≤(4J+4)/3+(A+1)/2=5A/6−s/3+11/6<A in the stated ranges, hence U=2 implies c_0≤3.

For each actual upper value use an ideal winner at r−3. The real forward movement is [1/4,15/4]. The ideal line has one-sided increasing slope bounded by B, including across its downward strip jumps: increments of min(p_0,λ(R−p_0)) between integer p_0 are ≤1 and the full-period seam is downward. The true first wrap may add B. The cost excess is ≤(19/4)B+u; a preceding unit-box sample and the one omitted r=A_0−1 add at most B+1.25B (the reduced ideal height is ≤RsB). Each true reduced mean is therefore at most ideal+7B+u.

For a chosen cell with ideal price H=sB h_{ij}, take the original oriented integer r=floor(edge−7/4−H/(Rw)), edge=(J_0+1)s/4. The all-zero origin gives h≤Rλ/(1+λ)+1, since min(p_0,λ(R−p_0))≤Rλ/(1+λ), so H/(Rw)≤1/(1+λ)+1/(Rλ)≤1+s/(7R), using w/B≥7. For R≥10,s≥33, the left correction and retreat are <11/2+H/(Rw)≤13/2+s/(7R)<s/4. If 25≤s≤31 and 23s+14R>4160, then R≥250, 49R≥s(s+7), and H/(Rw)≤1. The fractional quarter retreat in this case is at most 7/2, so adding a backward correction of 11/4 still fits the quarter width s/4≥25/4. Equality at a left strip boundary retains that strip's p_0 and t'=0, valid in the original chart. For R=4 the same large-s clearance holds at s≥194. Right correction leaves clearance ≥1+H/(Rw)>1 in all cases, also keeping the corrected original residual below A=Rs−1. Hence the real extra seam costs at least H before the anchor. The true pure/first phase lower is at least H−B(6+H/(Rw))−2x.

Using 64x+40u+12A<380A≤47.5B, the true W estimate is W≥sB L_{ij}−520B+1.5. The actual price fits the certified upper λ since a<(d+2)B+2d, giving λ<(R−1)/3+5/s+8d/(sB)<(R−1)/3+1 at these s. Thus R=4 closes for s≥194 via 43/16. For R≥10 in the ideal certified range, s≥25 and 23s+14R>4160 imply W>0 since min(λ,1)≥7/s.

## 3. Exact finite original complements (master runner finite stage)

The only remaining physical rows up through R=4852 are R=4 with s≤193, and R=10,16,…,4852 with s≤max(23,floor((4160−14R)/23)). For a fine integer t=0,…,s−1, take actual r=qs+t; omit (R−1,s−1). For start C with oriented position o=C mod A, normalize the real residual v=[q s+t−o]_A. The single possible q wrap is at ceil((o−t)/s), clipped to the domain. Within a strip p grows by one and t' is constant, so the exact three-choice phase value is the min of two affine lines in q of slopes +sB and −w. Exact integer crossings compute each actual phase maximum and sum; at most 25s strips per phase. All p/h/a and generator checks use the original conditions. For fixed R,s as even T varies, all C positions remain fixed modulo A, and each actual candidate cost has nonnegative slope in T; the actual Apéry chart remains bijective by a odd. Thus F and genus are both nondecreasing, so an even interval [L,H] is certified when 4(F(L)+1)−5g(H)>0. Intervals with nonpositive cross-end bound are bisected, not discarded. BigInt accumulates the exact phase sums. The finite run covers 2,846 physical (R,s) rows and 24,305,536 prices by 29,436 accepted intervals and 58,872 endpoint evaluations.

## 4. Larger R: analytic bridge, all s and all prices

Assume R≥4852. The same δ correlation holds at all s≥1 because its raw index proof still bounds U and verifies 5A/6−s/3+11/6<A. Write α=sB, β=w, m_0=min(α,β), m_1=max(α,β), coarse slot C=R/12 and fine slot D=s/4. Each phase contains an original start at each ideal coarse jR/12; the two ideal fine slots above that coarse slot are opposite quarters and have the same parity as j because ν is odd. This follows directly by comparing i=0 vs 1 in μ=νj+2i and the three f labels (all classes modulo3). At actual r=qs+t, normalized p_0 differs from q−jR/12 modulo R by
```
E_c=(t−t')/s+(3k+c_f)/12+δ/s.
```
It is <3 in absolute value for s≥25, and <4 for all s≥1. Each actual start costs between −x and 1.5β.

### 4A. Moderate prices β≤8α, s≥25

Use ideal coarse metric d(z)=min(α[z]_R,β[−z]_R) and directed fine B. For a fine cell with residual t, matching parity costs Bt and opposite parity Bt+V with V=BD. The ideal coarse envelope has alternating slot heights 0 and V, spacing C. Let Ω=Cαβ/(α+β). If V≥C m_0, the opposite center is dominated by a neighboring matching center, coarse height 2Ω and mean Ω. Otherwise the two neighboring centers dominate on each interval of length C, since skipping one costs at least C m_0>V. The two coarse peaks are Ω+αV/(α+β) and Ω+βV/(α+β), and their elementary trapezoid means average to Ω/2+V/2−V²/[2C(α+β)]. Adding the fine mean V/2 and the fine head V yields ideal total H and µ_G, with 32H−40µ_G≥(R/2)m_0+8V and H≤2Cm_0+V.

For the actual upper mean in each fine class use ideal target t−3; the fine charge after correction and the first-wrap extra is at most 19B/4. At most 108 integer coarse consecutive rows are within four of one of the 12 positions; their physical fraction is <110/R. At any q a matching fine-parity slow fallback can be chosen at ideal coarse distance in [4,2C+4], giving loss ≤(2C+7)m_0; on bad rows its mean charge is ≤26m_0. For good rows a slow winner costs ≤3m_0 extra. A fast winner lies within ideal fast distance 2Cm_0/m_1 (the matching slow ideal cost is ≤2Cm_0 above matching fine), hence within one of 12 such intervals; extra ≤min(3m_1,(2C+7)m_0). Its mean charge is <9m_0 by the bound 12(2Cm_0/m_1+1) on integer indices. One-sided coarse/fine unit-box rounding adds ≤m_0+B and the missing physical point adds ≤H/A<m_0+B. Thus each reduced mean ≤µ_G+40m_0+7B+1.5β ≤µ_G+52m_0+7B.

For a true head take q on the slow side of the ideal continuous cusp: floor(q*)−3 if the slow direction is forward, or ceil(q*)+3 if backward, modulo R. The directed triangle inequality and |E_c|<3 lose at most 8m_0. Use the fine coordinate just below D: if s≥33, t=floor(D)−b_0 with b_0=2+ceil(H/(Rβ)); if 25≤s≤31, t=floor(D−11/4). Since H/(Rβ)≤1/6+D/(7R), in the latter range it is <1. The exact correction bounds then give no left crossing (allow equality with t'=0), while right clearance minus one is at least H/(Rβ), blocking the actual seam. The fine lower loss is ≤7B+V/24. Thus W≥10.5a+(R/2−2336)m_0+((5/3)s−504)B−32x−12A+1.5>0 since m_0>8B (w≥65A−s>8B) and R≥4852.

### 4B. Moderate prices β≤8α, s≤23

In this range use **only** the coarse model. The actual three-choice price always lies in [d(p_0)−β,d(p_0)+α], since the possible last seam costs at least β(R−p_0−1). All 12 coarse slots give ideal metric peak H_c=Cαβ/(α+β) and mean H_c/2, with no ideal fine condition. A slow fallback can be chosen at directed ideal distance in [5,C+5], so loss ≤(C+9)m_0. At most 132 bad integer q within five of any coarse slot cost ≤12m_0 in the mean (physical fraction <133/R). Good slow rows cost ≤4m_0; the 12 fast-winning intervals have length ≤C m_0/m_1 each by the ideal slow alternative. Their average charge is <6m_0 using min(4m_1,(C+9)m_0) and the integer count 12(Cm_0/m_1+1). Unit-box discretization along the slow direction and omission of a physical point add ≤2m_0; thus each actual reduced mean ≤H_c/2+24m_0+α+1.5β.

Choose q=floor(q*)−4 or ceil(q*)+4 on the slow side of the first cusp q*=βC/(α+β), and take real t=0. If slow forward then q*≥C/2, and if slow backward then q*≤C/2, so q∈[0,R−2], even when s=1. Every true coarse directed distance loses at most 9m_0; actual Q≥H_c−9m_0−β−x without assuming any fine clearance. Thus W≥10.5a+12H_c−1248m_0−40α−92β−32x−12A+1.5. Here H_c≥R m_0/24, β≤8m_0 and α≤3m_0 since s≤23 and β>8B. The net coarse charge is at most 2104m_0<Rm_0/2, proving strict positivity.

### 4C. Heavy prices β≥8α, all s≥1

Use the weighted ideal 12 forward slots jA/12 with start weights (ℓ_f+k)a. At each physical slot select the cheaper repeated k mod2; the period-six lists for K,P,Q are (0,3,1,1,2,2), (0,1,1,1,2,2), (0,1,1,1,2,0) in units a. Real positions differ by less than E=ceil(13s/12+3) and costs by [−2x,u]. Put D_0=BA/12, λ_0=a/D_0<2 from the actual p-gap. The exact ideal forward lower Q head at the right limit of j=4 is H_Q=D_0(1+min(2λ_0,λ_0+1)), since it competes against predecessors with added slot costs. Using the same-slot price upper average across each phase gives overall ideal µ≤D_0(4+12.5λ_0). So the ideal original margin at this Q head is ≥D_0(12+29.5λ_0) for λ_0≤1, and ≥D_0(44−2.5λ_0) for 1≤λ_0≤2. The real upper mean still takes the pure B term at target r−E and adds ≤8[(2E+1)B+u] after integration.

For the true lower choose r=floor(5A/12)−E−g with g=ceil(s(H_Q/w+1)). Because w≥8sB, g≤A/24+s+1 and A/12>2E+g+1 for R≥4852 even at s=1. The forward term is ≥H_Q−(2E+g+1)B−2x, with no residue wrapped out of the chosen ideal slot. For every actual start v≤A−g, so both nonforward prices are ≥w(R−p_0−1)≥w(g/s−1)≥H_Q before adding its start. This single true coarse barrier needs no fine distance and includes the s=1 case where every start is on its last fine position. Since Bg≤H_Q/(w/(sB))+(s+1)B, deducting the extra 32H_Q/(w/(sB)) leaves at least 8D_0 ideal margin. The final W is ≥(2/3)BA−(144E+32s+104)B−64x−40u−12A+1.5>0, because E/s≤61/12, total subtraction/(sB)≤922.5 and (2/3)A/s≥(2/3)(4852−1)>3233.

## Replay

Run `node negative-signed-master.js --full` for the complete ideal and finite certificates and independent physical controls. The flags `--ideal`, `--finite`, and `--controls` select stages; `--quick` runs representative exact scope plus all physical controls. Expected ideal totals are 809 aspects and 658,119 rational pieces including R=4; expected finite totals are 2,846 physical rows, 24,305,536 prices, 29,436 intervals, 58,872 actual endpoint evaluations. The solver does not need a dependency, package install, network, or any service.
