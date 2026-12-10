# An exact high-depth five-generator Wilf ray

For every integer $k\ge1$, let
$$
S_k=\langle 34,\;34k+3,\;34k+5,\;34k+8,\;68k+25\rangle.
$$
Its multiplicity is 34 and embedding dimension is five. Its arithmetic is
$$
\max\operatorname{Ap}(S_k,34)=136k+41,\qquad c=136k+8,\qquad
g=101k+4,\qquad n=35k+4,\qquad W=39k+12.
$$
In particular $k=312$ gives the actual semigroup $(34,10611,10613,10616,21241)$ with $c=42440$, $g=31516$, $n=10924$, $W=12180$, and $W/c\approx0.286993$. It is not a counterexample. The normalized margin tends to $39/136$. This is an affine family with fixed residues, not common scaling of its non-multiplicity generators.

## Literal Apéry certificate

For $r=0,\ldots,33$ in order let $w_r=34k L_r+B_r$, with the two vectors
~~~
L = [0,4,4,1,4,1,2,4,1,3,2,2,4,2,3,3,2,4,3,3,4,3,4,4,3,2,4,4,3,4,3,4,4,3]
B = [0,35,36,3,38,5,6,41,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]
~~~
To generate the word for a given $r$, inspect all nonnegative four-tuples $x$ with $x_1+x_2+x_3+2x_4\le4$. Among those with $3x_1+5x_2+8x_3+25x_4\equiv r\pmod{34}$, take the lexicographically smallest pair of displayed degree and offset. This reproduces $(L_r,B_r)$, and therefore every proposed label is attained.

For each edge $r\to s$ given by residue $b\in(3,5,8,25)$ and matched degree $d\in(1,1,1,2)$, direct checking of the literal lists gives $L_r+d-L_s\ge0$ and $34(L_r+d-L_s)+B_r+b-B_s\ge0$. The latter affine slack therefore stays nonnegative for every $k\ge1$. Since $w_0=0$, summing these edge inequalities along every word proves the labels are shortest. This does not assume a large parameter or a unique factorization.

The largest label is $136k+41$ at residue 7. The sums are $\sum L=101$ and $\sum B=697$. As $34\cdot33/2=561$, the standard Apéry genus identity gives $g=(34k\cdot101+697-561)/34=101k+4$. For minimality, all three $34k+r$ are smaller than the sum of two non-multiplicity generators, and their residues are distinct. Three of the cheaper generators sum to at least $3(34k+3)>68k+25$. One or two of them have residues among $\{3,5,6,8,10,11,13,16\}$, never $25$. Adding copies of $34$ cannot change residues, so the fourth non-multiplicity generator remains primitive.

The specific $k=312$ case was independently verified by direct membership: 42439 is absent and every number 42440 through 42473 is present. The full certificate is approachable with the 136 literal edge checks, with no fitted quantities.
