# A Wilf criterion for one-width generators and a narrow core

**Theorem.** Let $S$ be a numerical semigroup with multiplicity $m$, embedding dimension $e=d+1$, conductor $c$, and nonmultiplicity generator weights $a_1,\ldots,a_d$. For each residue modulo $m$, choose a factorization of its minimum Apéry weight by an additive lexicographic tie rule, and let $D\subset\mathbb N^d$ be the resulting canonical section. Write $\mu=\mathbb E_D|X|$ and $Q=c/m$. Assume
$$
 \mu\ge10^8,\qquad Q\ge10^8\mu^{3/2},\qquad e>Q/400 .
$$
Assume further that **all nonmultiplicity generators span at most $m$**, and that **all but at most $d/\sqrt\mu$ lie in an interval of width $m/\sqrt\mu$**. Then $en\ge c$, where $n=|S\cap[0,c)|$.

There is no assumption on the residue distribution of the exceptional labels. The conclusion does not assert that an arbitrary Wilf counterexample must have one-width weights or such a core.

The section is hereditary: improving any subword in its own residue by weight or additive tie order would improve the full word in its residue. Its $m$ elements carry the uniform distribution throughout. Write $w(x)=\sum_i a_i x_i$, $H=c+m-1$, $K=\max_D|X|$, and $W=en-c$. In the proof, suppose $W<0$.

## 1. Integer endpoint rounding and a dominant true rank

### 1.1. The exact mark identity

Let $I$ denote the core and $J$ its complement of size $k$. Write $A$ for the core arithmetic mean, $\alpha=A/m$, $G=\min_i a_i/m$, $L=\lfloor G\rfloor$, $t_x=\lfloor (H-w(x))/m\rfloor$, and $f_x=(H-w(x))/m-t_x$. The values of $f_x$ are exactly $0,1/m,\ldots,(m-1)/m$ because Apéry residues are bijective. Also $n=m\mathbb E t_X$ by counting the elements of $S$ below $c$ in each residue.

For $x\in D$ put $\lambda(x)=\sum_{i:x+e_i\notin D}(1+x_i)$, $\Psi=\mathbb E[\lambda(X)t_X]$. Reindex the sum over all accepted $x\to x+e_i$ as a sum over their genuine children. This gives, with terms of zero coefficient omitted,
$$
 e\mathbb E t_X=\mathbb E\left[t_X+\sum_i X_i(t_{X-e_i}-t_X)\right]+\Psi .
$$
Since $t_{x-e_i}-t_x=\lfloor f_x+a_i/m\rfloor$ and $t_x=H/m-f_x-\sum_i x_i a_i/m$, the exact identity is
$$
 \boxed{\quad \Psi={W\over m}-{m-1\over2m}
  +\mathbb E\sum_i X_i\left[{a_i\over m}-\left\lfloor f_X+{a_i\over m}\right\rfloor\right].\quad} \tag{1}
$$
In particular under $W<0$, $\Psi<\mu$. No real-valued fibre coheight is substituted in the mark.

Put $s=\sqrt\mu$, $\theta=\mu/e<4\cdot10^{-6}/s$, $d_I=|I|$. From $\mathbb E w/m=Q+(m-1)/(2m)-n/m>Q(1-1/e)$ and span at most m, $G>Q(1-1/e)/\mu-1$, whence $L\ge.998 Q/\mu$ and $K\le(Q+1)/G\le1.002\mu$ at the displayed scales. Also $e/d_I\le1.000101$ and $\vartheta=K/d_I\le1.003\theta$. If $\beta=|\{x:t_x>0\}|/m$, then $d\beta\le\Psi+\mathbb E|\operatorname{supp}X|<2\mu$: at each low word $t_X\ge1$, and the total accepted out-degrees equal the total support counts. Thus $\beta<2.001\theta$. By true i-fibre endpoint reflection, $\mathbb E t_X\ge(a_i/m-1)\mathbb E X_i$: a word with i-fibre headroom b loses at least $b(a_i/m-1)$ integer height relative to the endpoint, and its conditional mean headroom equals $\mathbb E[X_i\mid \text{i-fibre}]$. Hence $\mathbb E|X_J|\le1.003 k\theta\le1.003s$.

### 1.2. Actual rare-to-core exchange and rank

Let $p_j=\Pr(|X_J|=j)$, $A_j=\mathbb E[\lambda_I(X)t_X;|X_J|=j]$, where $\lambda_I$ restricts missing labels to I. The genuine remove-one-rare/try-every-core flow is
$$
 j p_j\le \vartheta(k+j-1)p_{j-1}+(k+j-1)A_{j-1}/(d_I L).
 \tag{2}
$$
For each source word with j rare occurrences, delete one such occurrence with its multiplicity and try a core birth with weight $1+y_i$ at the true parent. Source trial weight per word at least $jd_I$. At a successful child, the reverse trial weight is at most $K(k+j-1)$. A failed core birth is priced by $\lambda_I(y)t_y$ with $t_y\ge L$ by the genuine rare deletion, and its possible source rare weight at most $k+j-1$. Normalize to get (2).

If J is empty the rare tail is zero. Otherwise choose an integer b between $\lceil1.5s\rceil+1$ and $\lfloor2s\rfloor$ with $p_{b-1}\le2.002/s$, by pigeonhole. Sum (2) for j at least b, setting zero probabilities outside the finite support, and separate the boundary at b-1. This gives
$$
 [(1-\vartheta)b-\vartheta k]\Pr(|X_J|\ge b)
 \le \vartheta(k+b-1)p_{b-1}+(k+K)\Psi/(d_I L).
$$
The denominator exceeds $.496s$, the coefficient $\vartheta(k+b-1)\le1.004s$, and the last term is $<2\cdot10^{-8}$ by $\Psi<\mu$, $k\theta\le s$, $K\theta\le4.008\cdot10^{-6}s$ and $L\ge.998\cdot10^8s$. Thus $\Pr(|X_J|>2s)<4.1/s$.

At every actual literal terminal word with $|X_J|\le2s$,
$$
 |w(X)/m-\alpha |X||\le K/s+2s\le3.002s
$$
by the actual core width and full one-width hypothesis. All such words have one common ordinary rank R, since the difference of their literal weights is at most 1 in units m and $\alpha\ge G>1+6.004s$. There is at least one such terminal word by the true mass bounds just proved. In all,
$$
 \Pr_D(|X|\ne R)\le\beta+\Pr(|X_J|>2s)<4.101/s. \tag{3}
$$

### 1.3. Centering on the exact residue grid

Let $b(u)=\alpha-\lfloor u+\alpha\rfloor$. At the exact grid f, $0\le\mathbb E b(f_X)<1/m$: writing $\gamma=\{\alpha\}$, precisely $\lfloor m\gamma\rfloor$ of the u's have $u+\gamma\ge1$. Also $|b|\le1$. By (3),
$$
 \mathbb E[|X|b(f_X)]\le K/m+4.101K/s.
$$
For each core i, $|a_i/m-\alpha|\le\xi=1/s$. The discrepancy from $b(f_X)$ is at most $\xi$ plus the indicator that $f_X+\alpha$ is within $\xi$ of an integer. This is a circular strip of grid mass at most $2\xi+2/m$, also when it straddles 0 or 1. Hence the total core discrepancy is at most $3K/s+2K/m$. For rare i the discrepancy is always at most 1, because $a_i/m-\lfloor u+a_i/m\rfloor=\{u+a_i/m\}-u$ and the corresponding centered quantity share the same unit-length interval. The rare cost is consequently $\mathbb E|X_J|\le1.003s$. From (1), under $W<0$,
$$
 \boxed{\Psi<3K/m+7.101 K/s+1.003s<8.2s.} \tag{4}
$$
No approximate uniformity of individual low layers is used. This notably holds at exact half and near integer baseline.


## 2. Heat-bath comparison and the two-frequency contradiction

Let $R$ be the rank in (3) and $p_R=\Pr_D(|X|=R)>.99958$. Since $\mu\le R+K(1-p_R)$, we have $R\ge2$; also $R/d<4.02\cdot10^{-10}$.

### 2.1. A paid rank-layer comparison

Let $\Omega_R=\{x\in\mathbb N^d:|x|=R\}$, $\pi_R$ uniform on it, and $\nu_R$ uniform on its true canonical subfamily $D_R$. On $\Omega_R$ use update P: delete one occurrence uniformly, $y=x-e_i$ with probability $x_i/R$; reinsert j with probability $(1+y_j)/(d+R-1)$. Its off-diagonal flow between distinct x and z is $(1+y_i)(1+y_j)/[R(d+R-1)]$, with their common true precursor y when both are in D and the common formal precursor otherwise. Thus P is symmetric and $\pi_R$ stationary. Reject updates leaving $D_R$ by staying put; the restricted kernel $P_D$ is also symmetric and $\nu_R$ stationary.

Give $\Omega_R$ unit distance for moving a single occurrence, then graph distance. For adjacent pair x,z, align occurrence positions so that exactly one differs, and choose the same deletion position. Deleting that differing position (probability $1/R$) coalesces. Otherwise deletion preserves the one mismatch. Couple insertions by choosing the same token among d fixed prior one-per-label tokens and the R-1 aligned surviving tokens. Only the one mismatched token can increase distance to two. Therefore expected new distance for the adjacent pair is at most
$$
 \lambda=(1-1/R)(1+1/(d+R-1))
        =1-\frac d{R(d+R-1)} .
$$
For any indicator h its graph Lipschitz seminorm is at most one, and the adjacent coupling and triangle inequality give $\operatorname{Lip}(P^t h)\le\lambda^t$. Since $\pi_R$ is stationary and the graph has finite diameter, the centered potential $\phi=\sum_{t\ge0}(P^t h-\pi_R h)$ is well-defined and has Lipschitz seminorm at most $R(d+R-1)/d$. Consequently
$$
 |\nu_R h-\pi_R h|
 =|\nu_R(P_D-P)\phi|
 \le \frac{R(d+R-1)}d\,\Pr_{\nu_R}(\text{rejection}). \tag{5}
$$
No stationarity of the unrestricted update on a conditioned rare vector is claimed or needed.

For each real predecessor y of a rank-R source, the sum of initial deletion weights from actual rank-R children is $\sum_{i:y+e_i\in D_R}(1+y_i)\le d+R-1$. The raw missing-insertion weight is $\lambda(y)=\sum_{j:y+e_j\notin D}(1+y_j)$. Every real retained predecessor has $t_y\ge L$ because one actual generator was deleted. Thus summing these genuine incidences, without any amplification over repeated steps,
$$
 \Pr_{\nu_R}(\text{rejection})
 \le \frac{\Psi}{p_R R L}.
$$
Taking the supremum over h in (5) proves
$$
 \boxed{ {\rm TV}(\nu_R,\pi_R)\le
 (1+(R-1)/d)\,\Psi/(p_R L)<8.3\cdot10^{-8}.} \tag{6}
$$
The law uniform on all actual D is within $1-p_R<.0004101$ in TV of $\nu_R$ at these scales. Thus the full true Apéry weight law (normalized by m) is within .000411 in TV of the full unconditioned rank-R weak-composition weight law. This is a single application of the original integer marks to an exact reversible kernel, not iterating conditional true traces.

### 2.2. The exact grid and the iid obstruction

The true Apéry characteristic at $2\pi$ is exactly zero. Its modulus at $\pi$ is at least $1/[m\sin(\pi/(2m))]-2\beta\ge2/\pi-2\beta$, by coupling each representative to the literal terminal integer of its residue (they differ only when height is positive). Therefore, by (6), the weak-composition characteristic is $<.000822$ at $2\pi$ and $>.6357$ in modulus at $\pi$, with any common phase translation irrelevant.

For completeness the weak-composition characteristic is uniformly close to the characteristic of R iid uniform generator weights at either frequency. For any unit complex generator phases $z_i$, write $\bar z=d^{-1}\sum z_i$, and let P be uniform on the probability simplex. Integrating multinomial counts over that simplex gives the uniform rank-R composition law, so its characteristic is $\mathbb E Z^R$ for $Z=\sum P_i z_i$; the iid one is $\bar z^R$. Direct simplex moments give $\mathbb E Z=\bar z$ and $\mathbb E|Z-\bar z|^2=(1-|\bar z|^2)/(d+1)$. Put $D_*=R(1-|\bar z|)$. If $D_*\le20$, centered Taylor on the unit disk gives difference $\le20R/(d+1)$. Otherwise on $|Z-\bar z|\le(1-|\bar z|)/2$ we have $|Z|^R\le e^{-D_*/2}$, and the exceptional probability is at most $8R/[(d+1)D_*]$ by the exact second moment. Together with $|\bar z|^R\le e^{-D_*}$, both cases yield difference $<.000046$ here. Hence the iid characteristic has modulus $<.00087$ at $2\pi$ and $>.6356$ at $\pi$.

For a single unit phase B at $\pi$, rotating its mean real and applying Jensen to its real part gives $|\mathbb E B|^2\le (1+|\mathbb E B^2|)/2$. Raising to $R/2\ge1$ and using convexity of the power gives the iid inequality
$$
 |\widehat\nu_{\rm iid}(\pi)|
 \le (1+\sqrt{|\widehat\nu_{\rm iid}(2\pi)|})/2<.515.
$$
This contradicts $>.6356$, proving the theorem.


## Reproducible integer checks

Save the following as `verify_wilf_geometry.js` and run `node verify_wilf_geometry.js`. It reconstructs five actual Apéry sections by residue Dijkstra, then checks the exact rounding identity and the true predecessor-height charge in integers. These are finite controls for the bookkeeping, not an enumeration proof of the theorem.

```js
// Save as verify_wilf_geometry.js; run with Node.js.
"use strict";
function exact(cond, message) { if (!cond) throw Error(message); }
function apery(m, a) {
  const d = a.length, best = Array(m).fill(null), done = new Uint8Array(m);
  best[0] = { w: 0, x: Array(d).fill(0) };
  function lexLess(x, y) {
    for (let i = 0; i < d; ++i) if (x[i] !== y[i]) return x[i] < y[i];
    return false;
  }
  for (let t = 0; t < m; ++t) {
    let r = -1;
    for (let s = 0; s < m; ++s)
      if (!done[s] && best[s] && (r < 0 || best[s].w < best[r].w)) r = s;
    exact(r >= 0, "unreachable residue");
    done[r] = 1;
    for (let i = 0; i < d; ++i) {
      const w = best[r].w + a[i], s = w % m, x = best[r].x.slice();
      ++x[i];
      if (!best[s] || w < best[s].w || (w === best[s].w && lexLess(x, best[s].x)))
        best[s] = { w, x };
    }
  }
  return best;
}
function children(x, d, cb) {
  for (let i = 0; i < d; ++i) {
    const z = x.slice(); ++z[i]; cb(z, i);
  }
}
function check(m, a) {
  const d = a.length, D = apery(m, a), H = Math.max(...D.map(o => o.w));
  const L = Math.floor(Math.min(...a) / m);
  const trueWords = new Map(D.map(o => [o.x.join(","), o.w]));
  let n = 0, marks = 0, roundNumerator = 0, rejected = 0, paid = 0;
  for (const { w, x } of D) {
    const t = Math.floor((H - w) / m), fNumerator = (H - w) % m;
    n += t;
    children(x, d, (z, i) => {
      if (!trueWords.has(z.join(","))) marks += (1 + x[i]) * t;
      roundNumerator += x[i] * (a[i] - m * Math.floor((fNumerator + a[i]) / m));
    });
  }
  const W = (d + 1) * n - (H - m + 1);
  const left = 2 * m * marks, right = 2 * m * W - m * (m - 1) + 2 * roundNumerator;
  exact(Number.isSafeInteger(left) && Number.isSafeInteger(right) && left === right,
    "integer rounding identity");
  for (const { x } of D) for (let i = 0; i < d; ++i) if (x[i]) {
    const y = x.slice(); --y[i];
    exact(trueWords.has(y.join(",")), "hereditary section");
    const t = Math.floor((H - trueWords.get(y.join(","))) / m);
    exact(t >= L, "true parent mark height");
    children(y, d, (z, j) => {
      if (trueWords.has(z.join(","))) return;
      rejected += x[i] * (1 + y[j]);
      paid += x[i] * (1 + y[j]) * t;
    });
  }
  exact(Number.isSafeInteger(paid) && rejected * L <= paid, "rejected-edge payment");
  return { m, H, W, marks, rejected };
}
const cases = [
  [20, [44, 45, 61]],
  [105, [1514, 1518, 1519, 1522, 1473, 1476, 1534, 1548]],
  [108, [1643, 1644, 1645, 1651, 1634, 1636, 1663, 1683]],
  [401, [3200, 3600, 3205]],
  [3844, [63363, 63487, 63365, 63489, 62868, 63364, 63612, 63860]]
];
for (const [m, a] of cases) console.log(check(m, a));
```
