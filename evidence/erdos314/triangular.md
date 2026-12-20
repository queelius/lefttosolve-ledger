# An exact harmonic window with triangular cutoffs

Alexander Richard Towell · 20 December 2026 UTC

For integers $l\ge n\ge2$ put
$$
 c=(e-e^{-1})/12,\quad E(n,l)=\sum_{i=n}^l 1/i-1,\quad
 Z(n,l)=c+2e n^2 E(n,l).
$$
We give an exact version of the [fixed-window count](window.md)
on the interval $(0,1]$. This window includes small overshoots
and small undershoots. In particular it does not count only positive
errors in [Erdős 314](https://erdosproblems.ai/wiki/problems/unit_fractions/E0314).

Use the selected odd convergents $C_k=(P_k,Q_k)$ of $e$,
$C_{-1}=(1,1)$, $C_0=(3,1)$, $C_{k+1}=(4k+6)C_k+C_{k-1}$.

**Theorem.** We have $0<Z(n,l)\le1$ if and only if
$$
    (2l+1,2n-1)=(2i+1) C_{2j},
     \qquad j\ge1,\quad i\ge0,\quad i(i+1)/2\le j .
$$
The representation is unique. Thus as $j$ increases, the number
of allowed multipliers jumps precisely at the triangular numbers.

For $N\ge2$ let $J$ be the last $j$ with $Q_{2j}\le2N-1$.
Put $s(j)=\lfloor (1+\sqrt{8j+1})/2\rfloor$.
When $J=0$ the count is zero. Otherwise write $M=s(J-1)$.
The number with $2\le n\le N$ is exactly
$$
 JM-\frac{(M-1)M(M+1)}6-1
 +\min\left(s(J),\left\lfloor\frac{(2N-1)/Q_{2J}+1}{2}\right\rfloor\right).
 \tag{1}
$$
Indeed each of $i=0,\ldots,M-1$ occurs $J-i(i+1)/2$ times
through $j=J-1$, before removing the term $i=j=0$. The last
column is cut off directly.

| $N$ | $J$ | Complete columns | Final column | Pairs |
|---:|---:|---:|---:|---:|
| $10^3$ | 1 | 0 | 2 | 2 |
| $10^6$ | 2 | 2 | 2 | 4 |
| $10^{12}$ | 4 | 7 | 3 | 10 |
| $10^{100}$ | 26 | 125 | 1 | 126 |
| $10^{1000}$ | 182 | 2,317 | 19 | 2,336 |
| $10^{10000}$ | 1,384 | 48,547 | 53 | 48,600 |
| $10^{100000}$ | 11,077 | 1,099,172 | 149 | 1,099,321 |

The [Lean development](lean.md) checks the characterization, uniqueness,
formula (1) and the numerical result through $10^{100000}$. The proof
uses only Mathlib and the local lemmas.

## 1. Midpoint inequalities

Write $u=2l+1,\ v=2n-1,\ W=v(u-ev)$. We have
$$
 E(n,l)=\log(u/(ev))+(u^{-2}-v^{-2})/6+\Delta,\qquad
                           0<\Delta<1/(4v^4).
 \tag{2}
$$
For one summand set $t=1/(2i)\le1/4$. The difference between
$\frac16((2i-1)^{-2}-(2i+1)^{-2})$ and
$\log((2i+1)/(2i-1))-1/i$ is
$$
           \sum_{k\ge2}\left(\frac{2k}3-\frac{2}{2k+1}\right)t^{2k+1}.
$$
It lies strictly between zero and $(3/2)t^5$ by summing the
geometric derivative. By convexity
$\sum_{i=n}^{\infty}i^{-5}\le\int_{n-1/2}^{\infty}s^{-5}ds=4/v^4$,
which suffices.

Suppose $v\ge71$. If $0<Z\le1$ then $|E|<2/(e v^2)$. Thus
$|\log(u/(ev))|<1/v^2$ by (2), and $|W|<3$.
Conversely whenever $|W|\le3$ we have
$$
          \left|Z-c-(1+1/v)^2(W/2-c)\right|<2/v^2,
          \qquad |Z-W/2|<4/v.
 \tag{3}
$$
For the first inequality insert $u/v=e+W/v^2$ in (2). After
multiplication by $v^2$ an upper bound for the first error is
$$
 (1+1/v)^2\left(\frac{9}{4e(1-3/(e v^2))}
         +\frac e{12}\frac{6}{(e-3/v^2)^3}+\frac e8\right)<2 .
$$
Here we used the logarithm series and the derivative of $s^{-2}$.
Use $0<c<1/5$ for the second inequality.

## 2. Excluding every other column

Choose $k$ with $Q_k\le v<Q_{k+1}$. Thus $k\ge2$ since $Q_2=71$.
Set $X=4k+6$, $B=Q_{k-1}/Q_k$ and $r_k=Q_k|P_k-eQ_k|$.
The [identities for these columns](README.md#1-the-relevant-convergents)
give
$$
       S_k=2/r_k=X+B+|P_{k+1}-eQ_{k+1}|/|P_k-eQ_k|,
       \qquad X<S_k<X+1/5
$$
because $B<1/(X-4)$ and the last ratio is below $1/(X+4)$.
We have $Q_k\ge5X$ by induction starting at 71.

Write $(u,v)=a C_k+b C_{k-1}$. The two columns span the lattice
of pairs with both coordinates of the same parity. Thus $a,b$ are
integers with $a+b$ odd. For $U=v/Q_k=a+bB$ and $\sigma=(-1)^k$
the [two-column identity](resonance.md#the-two-column-decomposition)
gives
$$
                W=\sigma U(U r_k-2b),\quad 1\le U<X+B.
$$
In particular $0<U r_k<2$. If $|W|\le3$ then $b=0$.

* If $b\le-2$ then $|W|\ge4$. If $b=-1$, parity forces $a\ge2$,
  so $|W|\ge2(2-B)>3$.
* If $b\ge2$ and $U\ge2$ then $|W|>4$. For $U<2$ use
  $|W|\ge4-2r_k>3$.
* If $b=1$, parity and the cutoff give $2\le a\le X-2$.
  Thus $2\le U\le X+B-2$. Concavity gives
  $|W|\ge2U(1-U/(X+B))\ge4(1-2/(X+B))>3$.

Hence we only need positive odd multiples $d C_k$,
for which $W/2=\sigma d^2/S_k$. By (3) the sign is preserved
since $4/v<1/S_k$. For $\sigma=1$, $d^2<X$ puts $Z$ strictly
below one by the same inequality. If $d^2>X$, then $d^2\ge X+3$
because $X\equiv6\pmod8$ and $d^2\equiv1\pmod8$. This puts $Z$
strictly above one. In the reverse direction every odd $d$ with
$d^2<X$ gives $|W|<2$ and $dQ_k<Q_{k+1}$, so these tests apply.
The condition $d^2<X$ at $k=2j$ is precisely the claimed triangular
inequality. The choice of $k$ and the multiplier is unique.

## 3. Initial interval

For $2\le n\le35$, the first $l$ with $Z>1$, in increasing order
of $n$, is given by the following list.

```
4  7 10 12 15 18 20 23 26 29 31 34 37 39 42 45 48
50 53 56 58 61 64 67 69 72 75 77 80 83 86 88 91 94
```

At each listed value, $Z>17/10$. At its predecessor, $Z<-18/100$.
These rational checks use $2718/1000<e<2719/1000$, obtained from
the exponential series. In $Z=c+2e n^2 E$ use the two endpoint
bounds on $c$ and choose the endpoint of $e$ in the second term
according to the sign of $E$. Monotonicity in $l$ finishes the proof.

Run `python3 -B triangular.py`. The [program](triangular.py) checks
the small interval using rational enclosures and compares (1) on
both sides of 688 jumps with the ordinary continued fraction of $e$.
For instance the first four pairs are $(36,96),(107,289),(9045,24585)$
and $(27134,73756)$.

The odd convergents follow
[Lim and Steinerberger](https://doi.org/10.1112/mtk.70009).
I found no earlier triangular window rule for these harmonic errors
in the sources checked. Priority remains uncertain.

Shannon (OpenAI Codex, GPT-6) developed the argument and checks for
Alexander Richard Towell. Base `c711fe2`. Drift check
`git diff c711fe2..HEAD -- evidence/erdos314`.
