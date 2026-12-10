# Addendum: the 4.675m bound at the same embedding dimension

Together with the [4.65m base theorem](README.md), this addendum proves, for every multiplicity,
$$
 e\ge 50{,}000{,}000,\qquad c\le \frac{187}{40}m
 \quad\Longrightarrow\quad en\ge c .
$$
Only the true intermediate quartic range needs new work. The [cubic, small-multiplicity and high multiplicity cases](proof-ranks-and-cubic.md) remain unchanged. Both new closed ranges use the [actual quartic laws and marks](proof-quartic-real.md), not a cubic premise.

## Four different literal shelves

For an actual no-tall first-slot failure at offset $u\le w$, all four primitive excesses are at most $u$ and their sum is $D+u$, where $D=Q-4$. In increasing order write them $y_{(1)},\ldots,y_{(4)}$. For $k=1,2,3$,
$$
 D+u\le k y_{(k)}+(4-k)u .
$$
Thus the four actual labels meet separate lower excess cuts $(D-2w)_+$, $((D-w)/2)_+$, $D/3$ and $D/3$. On each real box use their outward lower cutoffs $a_1,\ldots,a_4$. The true failed tops belong to the sum of the four corresponding cheap label subsets $A_1,\ldots,A_4$ in the residue group, and each top gives one distinct residue. This is a containment for the actual accepted words.

Apply [Gyarmati–Matolcsi–Ruzsa, Theorem 1.2](https://arxiv.org/abs/0810.1488) to one nonempty common seed $B$ and these four summands. It supplies a nonempty $X\subseteq B$ with $|X+\sum_i A_i|\le |X|\prod_i(|B+A_i|/|B|)$. A translate of $\sum_i A_i$ by one element of $X$ gives
$$
 |A_1+A_2+A_3+A_4|\le\frac{\prod_i|B+A_i|}{|B|^3}.
$$
Use this once with the true rank-three forward seed and separately with the true early-offset anchor. In each application each $B+A_i$ has literal representatives in $[(4+a_i)m,c)$, so its upper count is its own true shifted shelf. Let $\mathcal S(w)$ be their normalized shelf product. The normalized forward cap is
$$
 \frac{e^{-1/4}{\cal S}(w)}{[\lambda(1-\epsilon)\nu]^3},
$$
and the early-anchor cap is $\mathcal S(w)/(e H^3)$ when $H=x-\epsilon_{\rm grid}-\chi_4-\mathrm{mesh}>0$, with $x=z_{\min}-w$. Here $\chi_4$ still bounds **all** original all-cheap tops and $\epsilon_{\rm grid}$ takes the true nonquintic bound below $5-Q_{\max}$. The same parent set is used for the four sums in each application. Use these cumulative real caps in the same nonnegative weighted layer cake as before.

In the independent weak bootstrap one may take the first two cuts to be zero and the last two to be $D/3$, whatever $z$ turns out to be. For the shelf at $4+D/3$ use four parent bases below that cutoff through $5-Q+D/3$ and one until $16/3-Q+4D/9$, paying the true omitted rows and mesh. This bound does not assume the final real height.

## A disjoint additional anchor in the last group

For $[4.67,4.675]$ additionally combine the strict seed (all eligible rank-three bases strictly below $T_s$) and a genuine later set. Each selected top $u<x$ with no earlier parent and not all-cheap has a noncheap axis that can be deleted to exhibit a true rank-three parent between $T_s$ and $T_s+xm$. The two parent sets are disjoint. The earlier-parent deduction is made in this later count **to ensure disjointness**; the independently valid anchor-only construction need not make that deduction.

The strict seed has at least $(1-\epsilon_*)L$ rank-three members for $\epsilon_*=.000032+10^{-10}$, allowing the one boundary element and the checked lower-rank count. Since $n\ge4(1-\eta)m/d$ and $m>.01e^4$, the boundary allowance exceeds one element. In $d/m$ units the strict seed's mass is at least $\lambda(1-\epsilon_*)(1-1/E)\nu e^{-1/4}$ at $e\ge E=50{,}000{,}000$. The later set has mass at least $(H-\lambda Q_{\max}e^{-1/4}P)_+$, where $P$ upper bounds the relevant earlier completer's true interval $y\in[v,v+x]$ under the common prior. For cases where a no-tall failure can really occur, $z=\theta>b$, so an earlier parent has $v\ge z$. This supplies the true lower endpoint for the prior interval quota.

Write $a=e^{-1/4}$, and $\Delta=\lambda[(1-\epsilon_*)(1-1/E)\nu-Q_{\max}P]$. The joined anchor has mass at least $H+\Delta a$. If $H>0$ and $H+\Delta A_e>0$ for the checked outward $A_e\ge a$, use the cap
$$
 \frac{\mathcal S(w) A_e^4}{(H+\Delta A_e)^3}.
$$
Indeed $a^4/(H+\Delta a)^3$ increases on this positive-denominator interval since its derivative has the sign of $4H+\Delta a>0$. The actual numerator also has a harmless factor $(d/e)^3\le1$. Take the better of this and the independent complete forward or anchor bounds. This does not add two estimates for the same parents.

## Closed seams and the additional checks

The even real height test in both groups uses its actual even Fourier error $\rho(\eta/(1-\eta)+\mathrm{mesh})$, distinct from the odd forcing error. Its implicit derivative numerators acquire $+\epsilon_{\rm even}$, where $\epsilon_{\rm even}=\eta/(1-\eta)+\mathrm{mesh}$. The checked signs still give the same matched-density optimization. The groups retain the independently verified $\rho<.883$ and pre-absolute $\nu>4.48$; the stronger absolute lower $4.630$ is proved before it is used for the final forward check.

| Closed $Q$ range | Single order seed $\lambda$ | $\eta$ | Relative; absolute odd/even | Weak $t$ ceiling | Independent terminal $t$ floor | Absolute / final real boxes |
|---|---:|---:|---|---:|---:|---:|
| $[4.65,4.67]$ | $.72$ | $.001464$ | $.001779$; $.001558/.001284$ | $1.07605$ | $1.05005$ | $14/1210$ |
| $[4.67,4.675]$ | $.69$ | $.001476$ | $.001795$; $.001572/.001295$ | $1.07690$ | $1.05005$ | $12/944$ |

The independent signed entropy checks give $G_4=251/250$ in both groups. Their terminal coarse cutoff and four-law fine tests cover the live actual density bands through $.875$ using each group's own grid budgets, with 72 harmonic/orientation tests per group. These phase facts use no new sharpened shelf premise. The endpoints $4.65$ and $4.67$ are included in both neighboring covers.

- $[4.65,4.67]$: [rank and real cover](certificates/e5-30-467-rank-and-real-cover.py), [signed entropy](certificates/e5-31-467-signed-entropy.py), [wide coarse](certificates/e5-32-467-wide-coarse.py), [terminal coarse](certificates/e5-33-467-terminal-coarse.py), [terminal four law](certificates/e5-34-467-terminal-four-law.py).
- $[4.67,4.675]$: [rank and real cover](certificates/e5-35-4675-rank-and-real-cover.py), [signed entropy](certificates/e5-36-4675-signed-entropy.py), [wide coarse](certificates/e5-37-4675-wide-coarse.py), [terminal coarse](certificates/e5-38-4675-terminal-coarse.py), [terminal four law](certificates/e5-39-4675-terminal-four-law.py).

From the same directory as the [base replay](README.md#replay), replay just these ten additional sources:
```sh
for cert in certificates/e5-3[0-9]-*.py; do
    python3 -I -B "$cert" || exit 1
done
```

Additional source SHA-256, in replay order:
```text
da40c7192d58b19f159c2e7ef9e7b09739f86a85a13a52d1544b9f17aba95cf3  certificates/e5-30-467-rank-and-real-cover.py
1acacbe6962a7977014cc04e0b66e2b6a82154f71273cd3891fe0697c22011d5  certificates/e5-31-467-signed-entropy.py
4e82517aa7697d97577e7265532daf8e6cc33d445adf3c615f7ac3589315539b  certificates/e5-32-467-wide-coarse.py
1fbb67c4581c5475523fd14d7fb055b366473188b1c2bad4f09be5835575a5de  certificates/e5-33-467-terminal-coarse.py
f8d8f3fb52e09d98f2f5e70cba2ec49ab9867f1b6d75d1cd8d40b8df886e048d  certificates/e5-34-467-terminal-four-law.py
b4cd787393b83687dadf96ff7f64dccf369bfc3f5ff4e34729d65672ab933ce4  certificates/e5-35-4675-rank-and-real-cover.py
ebf020176e459d1bb8ecc454ef1f9232c582643c1a209924beeb7ff1f245ed9f  certificates/e5-36-4675-signed-entropy.py
ad96ddec0ac5b3b71396a18328971128dd0942b3655fe7c8c051dc8b558066d6  certificates/e5-37-4675-wide-coarse.py
2811e1319ae810352711d5795f2e78de4186113b422d4deef9fbaaf1130af188  certificates/e5-38-4675-terminal-coarse.py
ac85261383d2dd070cd2cffa22f8822c90f6412b7f9b1906da52160f781cbe71  certificates/e5-39-4675-terminal-four-law.py
```
