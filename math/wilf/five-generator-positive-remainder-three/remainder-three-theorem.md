# The positive remainder-three construction satisfies Wilf

Let R≥2 with R≡2 mod 6, and let s≥1 satisfy (R+1)s≡1 mod 8. Set
```
A=Rs+3, J=(A+s)/4, d=x=(J−3)/3≥1,
B=8A+1, u=(17A+1)/2, Z=3B+TA,
p=Z+x, h=Z+2x, a=Z+3x, b=5a−8x, w=4a.
```
For every even 0≤T<8d, the original numerical semigroup S=⟨8A,8B,8u,a,b⟩ has five primitive generators, multiplicity 8A, and strict Wilf W=5(c−g)−c>0, with true conductor c and genus g. This is the explicit remainder-three source family, not a claim for arbitrary multiplicity or embedding dimension five.

## 1. Genuine generators and exact phase formula

The congruences give A,J,a odd and d integral. The genuine old core ⟨A,B,u⟩ has B≡1 (mod A), u≡(A+1)/2, and 2u=B+9A. The old residues of p,h,a are 3+d,3+2d,J, all less than u's residue. A one-u word in each such residue takes more B letters, and two u's reduce, so their exact old Apéry minima are the pure B words. The actual prices of p,h,a are strictly less by T<8d. Also B<u<p, u primitive over ⟨A,B⟩, a>8A, a>u, b>8u, b<5a. The original even primitives cannot be made from b or from at least eight a, the odd a cannot use evens and the larger b, and b without itself needs at least five a modulo8. Cofiniteness follows by gcd(A,B)=1 and a odd. If the parity quotient is used to identify the family, it really has six primitives: (a+b)/2=3a−4x<3a, and b's only potentially cheaper residue-compatible replacement is a+4p, excluded by the old p gap.

In an original Apéry word use 3b=7a+8Z to eliminate triples of b, and note that two u letters in divided units would introduce m=8A. For phase t=0,…,7 subtract t a, divide by eight, and group the remaining a degree modulo four. For b counts 0,1,2 its smallest compatible a count is [t−5j]_8. This gives precisely the phase menus K={0,h,2h}, P={0,h,p}, Q={0,−x,p} for groups of sizes 2,3,3, and 24 starts f+i u+k a per menu with i∈{0,1}, k=0,…,3. The core physical price w=4a moves by +s in the B orientation. Put v=p_0s+t'∈[0,A), 0≤t'<s. If w≥sB, the true ray word is always dominated by s B letters with the same residue, so P(v)=vB. Otherwise at each lift z≥0 greedily take floor((v+zA)/s) true rays, with remaining B filler. Within a block where floor((t'+3z)/s) is constant, price strictly grows with z. A positive block start has B filler in {0,1,2}, and successive starts cost strictly more: their z count increases by at least one (s>12 in this cheaper branch), giving a net increase ≥wA/s−2B>0. The w>12B bound follows from w=(97+4T)A+s. Thus only the zero lift and first positive seam are needed:
```
z=ceil((s−t')/3), b_*=t'+3z−s,
P(v)=min(p_0w+t'B,(p_0+Rz+1)w+b_* B).
```
In particular the sole true seam price is bounded below by (Rw/3)(s−t'), not Rw(s−t'). The filler b_* is an actual cost.

If M is the original highest Apéry weight and µ its mean, c=M−m+1, g=µ−(m−1)/2 and W=4M−5µ−3(m−1)/2. Recover the three group maxima by t_i a+8 times the reduced maximum, t_i=1,4,7; the original mean is 3.5a+2 mean(K)+3 mean(P)+3 mean(Q).

## 2. Weighted quarter model: exact certificate and true transfer

Write c_f=0,2,4,1,−1, ℓ_f=0,1,2,1,0, and γ_f=0,6,12,9,3 for f=0,h,2h,p,−x respectively. Then a start f+i u+k a has raw oriented index R'=(μs+c_0)/4, j=3k+6i+c_f, ν=(R+1)/3, μ=νj−2i, c_0=γ_f+8i+3k. Its price differs from (ℓ_f+k)a by between −2x and u. At ideal period Rs use the same ideal coordinate μs/4, and model the cheap zero and heavy pure prices by p_0 min(λ,1)+t'/s in units sB, λ=w/(sB). The optional true first seam is handled separately in the lower transfer.

In quarter cell J_0 let p_0=floor(((J_0−μ) mod4R)/4) and r_4=(J_0−μ) mod4. Four times the ideal left price q_{ij} is the minimum of all lines (ℓ_f+k)λ+4p_0 min(λ,1)+r_4. The right limit is h_{ij}=(q_{ij}+1)/4. The normalized original mean is µ_id=7λ/8+1+Σ_i w_i Σ_j q_{ij}/(16R) with w_i=2,3,3. The relevant ideal head score is
```
L_{ij}=4(t_i λ/4+8h_{ij})−5µ_id−8h_{ij}/R.
```

### Exact rational check

At fixed fine quarter t and J_0=4q+t split coarse q at actual ideal-origin wraps; then p_0=q+c and each r_4 is fixed within the strip. All competing q slopes are equal (4λ or 4). Take the lower hull of its true affine intercept lines. Every merged rational price interval has an exact progression sum and an ideal head at the last q of some strip. The offline checker tests one sufficient head at both exact rational endpoints of each interval: if it passes both, its affine line certifies the entire interval. The λ=1 change is explicit.

The verified finite model covers 368 aspects and 2,205 common price intervals over 0≤λ≤(R+1)/3+1: R2 gives max L≥2, and every R=8,14,…,2204 gives max L≥2+(R/4)min(λ,1). It uses 27 independent literal all-start checks in addition to the exact rational sweep. This is not yet a source inequality without the following physical transfer.

### Physical transfer for R≥8, s≥63

Write the actual normalized residual as r−R'+U A∈[0,A). The physical correction relative to ideal Rs is δ=3U−c_0/4. The raw range [−x,(19R+13)s/12+29/4] gives −1≤U≤2. In fact −5≤δ≤5/2. If U=−1 the only negative raw start is f=−x,i=k=0, c_0=3. For U=0, c_0≥21 implies j≥13 by the true list, which implies R'>A and so is impossible. Higher U automatically satisfy the lower bound. For U=2, c_0≤13 would imply j≤9 and R'<A, impossible. The upper at U=1 also holds because c_0=0 is only the zero start and does not use U=1.

For each true upper value choose the ideal winner at r−8. The true forward movement is in [3,10.5], thus any extra physical normalized coordinate beyond Rs is charged at the corresponding unwrapped ideal endpoint (the three extras cannot be obtained by taking r−Rs in [0,2] as the advanced target). The ideal model increases at most B per unit including after its nonpositive jumps. Add u of real weight error, one unit-box sampling error B and at most 3B from the extra samples, since the zero anchor makes reduced height ≤RsB. Each true phase mean ≤ideal+15B+u.

For a chosen right quarter peak of reduced price H=sB h_{ij}, use literal r=floor(edge−5/2−3H/(Rw)). The zero origin and w/B≥12 give H/(Rw)≤1+s/(12R). The actual left clearance is >2 because retreat+5+2<13.5+s/(4R)<s/4. Thus the perturbation stays in the preceding quarter and does not accidentally choose an extra physical residue beyond Rs. The right fine clearance is ≥3H/(Rw), so the true optional seam costs ≥H before its start. Every other true candidate costs ≥H−B(9+3H/(Rw))−2x. Hence
```
W≥sB max L_{ij}−936B+1.5,
```
using the 8h/R deduction, 64x+40u+12A<380A≤47.5B, and exact weight 2/3/3. The actual price fits the checked λ range by the old p-gap: λ<(R+1)/3+9/s+8d/(sB). Since min(λ,1)≥12/s here, it is sufficient that 2s+3R>936.

For R2 at s≥881 use the wider actual δ∈[−41/4,9], compare to r−13 for the upper (excess ≤26B+u), and probe r=floor(edge−9−3H/(Rw)). This gives left clearance >2 and unchanged true seam protection, with rising lower loss ≤B(21+3H/(Rw))+2x. The resulting W≥2sB−1760B+1.5 is strict.

## 3. Large-aspect proof and narrower bridge

All R≥2204 are dealt with analytically. Let α=sB, use coarse ideal positions jR/12 and fine positions ((νj−2i) mod4)s/4. Each of the 12 coarse slots has the two opposed fine quarter slots of its own parity, coming from the two actual i choices. With C=R/12,D=s/4, literal p_0 differs from q−jR/12 modulo R by E=(t−t')/s−(3k+c_f)/12+δ/s; the coarse error |E|<3 at s≥13 even under the loose bound |δ|≤41/4. The genuine start cap is 5a+u<1.5w.

### Moderate w≤sB, s≤403

Here s≥13 by w>12B. The exact prices give w p_0≤P(v)≤w p_0+sB. This uses no fine-seam exclusion. Ideal coarse directed distance to the 12 positions has peak H=Rw/12 and mean H/2. For true upper compare the winner at q−3: movement positive and <6, so p_0 no greater than corrected ideal even if at the extra points with p_0=R. Fine/anchor costs add sB+1.5w, discretization and the three extra samples add at most 2w. Thus each true reduced mean ≤H/2+10w+sB. For original phase7 take q=floor(C)−3, t=0, giving actual p_0≥C−7 without a wrap for any start. The true head ≥H−7w−x, hence W≥10.5a+(R−624)w−40sB−32x−12A+1.5, strict at R≥2204,s≤403 and w>12B.

### Moderate w≤sB, s≥405

Use the real paired ideal forward coarse/fine origins. With U_0=Cw,V=DB, each model rectangle has base distance plus zero for matching parity or min(U_0,V) otherwise. Thus its peak H=U_0+V+min(U_0,V) and mean H/2. Compare actual upper to G(q−4,t−11); directed corrections are positive and ≤7 coarse, ≤22 fine. Add 1.5w actual start, discretization ≤w+B, extra points 3H/A<w+B. Each actual mean ≤H/2+11w+24B. Probe q=floor(C)−4,t=floor(2D)−b_0 with b_0=11+ceil(3H/(Rw)); this is a mismatch rectangle. Since b_0≤12.5+D/(4R), every coarse/fine correction stays inside its strip, with left clearance beyond the possible extra residues. Rising true value loses ≤8w+(b_0+12)B+x; optional true seam is ≥(Rw/3)(s−t')≥H since s−t'≥b_0−9. Thus Q≥H−8w−25B−V/24−x. So W≥10.5a+(R−696)w+((8/3)s−1760)B−32x−12A+1.5>0. The linewidth s=404 is not physical since s odd.

### Heavy w≥sB, all s

Actual pure B dominates, so use a weighted forward ideal model at jA/12. The cheaper physical k parity at each slot gives period-six weights K=(0,3,1,1,2,2), P=(0,1,1,1,2,2), Q=(0,1,1,1,2,0) in units a. Real position error is bounded by E=ceil(13s/12+12), since 12(R'−jA/12)=(3k+c_f)s−3j+3c_0. Put D_0=BA/12, λ_0=a/D_0<2 by the old p gap. Using the own-slot model upper gives original mean ≤D_0(4+12.5λ_0). At the end of slot4 the exact Q ideal head is D_0(1+min(2λ_0,λ_0+1)) (the other predecessors have λ_0+2,λ_0+3,4,5). Thus ideal margin is ≥D_0(12+29.5λ_0) or ≥D_0(44−2.5λ_0), hence ≥BA. Actual upper compares to translated r−E, adding mean excess 8[(2E+1)B+u]. Actual lower at r=floor(5A/12)−E−1 loses at most (2E+2)B+2x, without wrap because A/12>2E+2. Hence W≥BA−(144E+104)B−64x−40u−12A+1.5>0; the subtracted ratio/sB is at most 2186.5<R. This includes s=1 and every T. For the narrower intermediate connection R≥836,s≥3 the same heavy argument has ratio ≤156+2030.5/s<836. The coarse moderate argument above also already works for R≥836,s≤61: R−624−(10/3)s≥8.66 and w>12B. Thus all R≥836,s≥3 below the quarter threshold are analytically closed. Only the literal s=1 band below R2204 must be checked separately.

## 4. Exact finite original complements

Remaining rows: R2, 11≤s≤879; R=8,14,…,830, s≤max(61,floor((936−3R)/2)); R=836,842,…,2204, literal s=1. All require d≥1, the stated s congruence and even 0≤T<8d. In the middle range when s≥63, sharpen the exact transfer: in one merged ideal price interval let its head-score lines be (a_j λ+b_j)/D. At T=2k the remaining prices satisfy all exact integer half-line inequalities
```
a_j(w_0+8Ak)+b_j sB≤936 D B,
```
intersected with the interval's exact rational price preimage. Outside these intervals there is a proven strict physical head transfer. Retain equality conservatively. This counts analytic price removals separately.

For the residual actual source, use fixed fine t and q strips at each normalized original origin wrap; both cheap ray prices then have slope w in q, or pure B has slope sB. For much larger s than R, the equivalent exact r chart splits all true origin v wraps and v mod s seams, then takes strides three. At fixed p_0 in such a strip, t' rises by three; zero price rises by 3B, the true seam count declines by R and its B filler stays fixed, giving the two true slopes +3B, −Rw. Both direct chart methods compute exact progression sums and maxima in all original phases.

At fixed R,s every true actual candidate price is a nondecreasing affine function of T (pure and two ray choices remain actual words even when dominated). The chart remains a bijection to original source residues for each T; hence F and g are nondecreasing. An actual interval [T_0,T_1] is proved when 4(F(T_0)+1)−5g(T_1)>0. Negative cross-end estimates trigger bisection only. The finite complement represents 2,340 physical rows and 10,424,808 prices: 5,713,910 proved by exact model half-line transfer, and 4,710,898 covered by 11,000 direct original intervals from 21,992 actual endpoint evaluations. The minimum certified original interval bound is 115. These counts do not assert that every T was individually evaluated. The analytic and finite seams are exhaustive since physical s is odd and R increases by six.

## 5. Actual 99th lift requires one physical B

Take T=0, L≥2, gcd(s,3)=1, and s>(52R+12)L+40; target r=A−3L+1. In every original phase t the unique Apéry word is (t+32RL)a+8B, using lift z=L−1 with genuine filler one B in reduced units.

To see uniqueness, at a raw start R' let v=r−R'+UA, q=v+zA−N s be the B filler, y=z+U+1, ξ=y−L. The zero start gives N=RL,z=L−1,q=1. Any word no more expensive has N≤RL since B+x<w, 4q<52RL+8 since w<13B, and z≤L since v+zA≤RLs+q<L A+A. Raw origins have −1≤U≤3 and thus ξ∈[−L,4]. With 4R'=μs+c_0, modulo s one gets 4q≡12ξ+4−c_0, whose RHS lies in [−12L−25,52]. The size conditions force equality with a nonnegative RHS, so c_0 is divisible by four, q=3ξ+1−c_0/4 and N−RL=Rξ−μ/4. Possible c_0 are 0,8,12,20. At c_0=0 only f=i=k=0, ξ=0 and q=1 can tie. At c_0=8, ξ≥1 but μ/4=R/2. At c_0=12 the starts h,k2; 2h,k0; p,k1; −x,k3, all i0, have ξ≥1 and μ/4≤R. At equality (R=2 for two starts) their positive start cost prevents a tie with q=1. At c_0=20 the corresponding i1 starts have ξ≥2 and μ/4<2R. Any earlier ≥3 b in an original word adds at least three B on reduction, incompatible with this one-B winner. Two u are excluded by the m replacement. This proves literal source uniqueness.

The runner tests all eight phases and 24 starts at five physical sources, with original residue shortest paths and independent predecessor nonmembership. At R2,s11651,L100 phase1, head 3,637,637,187 is genuine. Earlier/B-free-only repairs give at least 3,905,551,467; treating its mandatory B as free gives a false underprice 3,636,145,659.

## Offline replay

Run `node remainder-three-master.js --full`, or select `--ideal`, `--finite`, `--controls`, or `--quick`. It requires no service or installation. Exact expected totals are 368 ideal aspects / 2,205 rational price intervals and 2,340 finite physical rows; the ideal-transfer and original-interval price counts are reported separately. The controls include actual W, original membership, and preceding-period gaps at the large/low s boundaries, both price signs, and the indispensable physical filler. The proof and runner are standalone for this family and do not depend on either signed modulus-one theorem.
