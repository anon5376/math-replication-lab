# Two conductor checks per genuine four-generator left core

This exact reduction applies only to the one-right-generator branch of embedding dimension five. It does not enumerate the left cores or restrict the case where all five generators are below the conductor.

Let $G=(m,a,b,d)$ be four increasing minimal generators of $T=\langle G\rangle$, with $m\ge31$, and let $c>\max G$. Write $S_c=T\cup[c,\infty)$. A genuine solution in this branch must have $\gcd(G)=1$: a larger gcd would occupy at most $m/2<m-1$ residues in the right window.

For each residue modulo $m$, let $w_r$ be the least member of $T$ in that residue, and let $H<M$ be the two largest $w_r$. Every primitive at or above $c$ lies in $[c,c+m)$. In that interval it is primitive precisely when it is absent from $T$: a decomposition uses only positive summands below $c$, and a member of $T$ in this interval cannot be one of the four generators. There is therefore exactly one such primitive iff $H<c+m\le M$. For $c$ to be the conductor, also require $c-1\notin T$.

Put $L=\max(\max G+1,H-m+1)$ and $U=M-m$, intersecting $[L,U]$ with any separately justified integer conductor ceiling. Among the residues other than that of $M$, the greatest gap is $H-m$, so only $c=H-m+1$ can qualify. In the residue of $M$, precisely $c\equiv M+1\pmod m$ qualifies throughout $[L,U]$. Thus keep only the boundary $H-m+1$ if eligible, and the first eligible term of the progression.

Writing $n(c)=|T\cap[0,c)|$, every period between successive progression terms contains $m-1$ members of $T$. Hence $W(c)=5n(c)-c$ increases by $4m-5$ per period. The separate strict record test $2122W-609c<0$ has positive increment $2122(4m-5)-609m$ too. The two checks give the exact minima of these two additive objectives. To minimize $W/c$ itself, also keep the *last* progression term: along it $W/c$ is constant plus a fixed multiple of $1/c$, so it is monotone.

### Exact controls

| left generators | boundary conductor and W | first progression conductor and W |
|---|---:|---:|
| 36, 37, 61, 94 | 309, 351 | 310, 350 |
| 47, 77, 87, 128 | 640, 765 | 670, 880 |
| 110, 565, 587, 625 | 5809, 7006 | 5824, 7061 |

The first two examples show why neither check can be dropped. The third is an uncapped arithmetic control: the progression continues through 6264 and advances by 435 in $W$ each time. Run `node verify-two-cutoffs.js` for the residue selector and a separate direct membership and pair-decomposition replay. The fixed-core truncation viewpoint is related to [Delgado's discussion of searches for Wilf counterexamples](https://arxiv.org/abs/1910.12377).
