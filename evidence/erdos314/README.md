# Small harmonic overshoots in Erdős 314

Alexander Richard Towell · 20 December 2026 UTC

[Read the 43-page preprint](paper/output/pdf/harmonic.pdf) or
[rebuild it from source](paper/README.md).

For $n\ge2$ let $m(n)$ be the first index for which
$\sum_{\ell=n}^{m(n)}1/\ell\ge1$. Write
$\epsilon_n=\sum_{\ell=n}^{m(n)}1/\ell-1$.

**Finite results.** Through $n\le 10^{10^{1{,}000{,}000}}$, the
[three signed windows](near.md) with norm $n^2|E|$ bounded by
$n^{-1/2}$, $(\log n)^{-2}$ and $(\log\log n/\log n)^2$ contain
8, 9 and 12 pairs, respectively. The [complete lists](cell-run.txt)
separate the two signs. Two traversals using the same certified
continued fraction agree on the first two lists. This work postdates
version 1.1 of the paper.

**Strongest count.** For every fixed $\delta>0$ the number of $n\le N$
with $n^{2+\delta}\epsilon_n\le1$ is at most
$$
          \frac{\log\log\log\log N}{\log 2}+O_\delta(1).
$$
The [prime-period proof](periodic.md) works for every fixed real center
of the normalized error. It uses simultaneous rational approximation
and the rank of a coefficient map modulo a prime. The
[earlier four-logarithm proof](fourlogs.md) gives another approach for
algebraic centers using return moments and Hermite's method.
The stronger finiteness conjecture is open.

**Exact window.** For $c=(e-e^{-1})/12$ write
$Z=c+2en^2(\sum_{j=n}^l1/j-1)$. The [solutions of $0<Z\le1$](triangular.md)
are explicit odd multiples of even-indexed selected convergents to $e$.
A new multiplier appears at each triangular number. There are exactly
1,099,321 such pairs through $n\le10^{100000}$. For arbitrary fixed
windows [two lower-order terms](window.md) identify the odd-divisor
contribution and the rounding oscillation.

A [Lean proof and replay](lean.md) verify this exact window, uniqueness,
the counting formula and the large numerical example. The asymptotic
bounds are paper arguments.

**Varying the center.** The [metric theorem](metric.md) gives a
counting law at almost every target for any fixed decreasing radii
and a zero or full criterion for Hausdorff measures. For radii
$n^{-\delta}$, $\delta>0$, the centers hit infinitely often have
dimension zero but are uncountable in every nonempty open interval.
There is no deduction about membership of zero from this law.

Run `bash replay-checks.sh` from this directory with Python 3.11 and uv
to repeat all eight numerical checks, including independent constructions
of the continued fraction and the periodic rank tests. The
[formal replay](lean.md#reproduction) uses a separate toolchain.

## The three-point gap at a logarithmic saving

**Theorem.** For every fixed $A>2$ and $C>0$, the number of integer pairs
$2\le n\le N,\ m\ge n$ satisfying

$$
       \left|\sum_{\ell=n}^m\frac1\ell-1\right|
           \le\frac{C}{n^2(\log n)^A}
       \tag{1}
$$

is $O_{A,C}(\log\log\log N)$ as $N\to\infty$. More precisely,
put $s=\min(A-2,2)$. The count is at most

$$
 \left(\frac{2}{\log(1+s/8)}+o(1)\right)\log\log\log N .
 \tag{2}
$$

In particular, for each fixed $\delta>0$ the same order bound holds for
$n\le N$ with $n^{2+\delta}\epsilon_n\le1$. The [all-orders gap](supergap.md) improves this
to $o(\log\log\log N)$ for every superpolynomial saving in
$\log n$, including this last case. The argument also covers any
fixed real center for $n^2 E(n,m)$. No assertion of finiteness is made.

The [explicit pair estimates](pairs.md) give additional constants
for $A>3$. For $A=6$ a congruence modulo 32 forces quadratic gaps in
the convergent index. At $A=192$ the corresponding power is 64.
The higher powers use 33 finite linear systems checked in two ways.

There is now an [explicit bound for every power](allpowers.md).
For every positive integer $m$, $A\ge4m+2$ forces $X_2\gg X_1^{m+1}$.
This also works at any fixed rational center of $n^2 E$. The proof
uses a congruence for return weights modulo 64. It needs no finite
rank computation.

There is a complementary [asymptotic formula](counts.md) for
$0<A<5/4$. Taking one side only, the number of $n\le N$ with
$0< n^2(\log n)^A\epsilon_n\le1$ is asymptotic to

$$
  \frac{e}{\sqrt{(e-e^{-1})/12}\,(3-2A)}
    \frac{(\log N)^{3/2-A}}{(\log\log N)^{3/2}}.
$$

At the singular center of the fixed-window distribution,
[the finite limit points](resonance.md) at a finer scale are
the signed odd squares divided by $8e$.

## Relation to earlier work

[Erdős and Graham’s question 314](https://erdosproblems.ai/wiki/problems/unit_fractions/E0314)
has a proved part and a proposed stronger lower bound.
[Lim and Steinerberger](https://doi.org/10.1112/mtk.70009)
proved $\liminf n^2\epsilon_n=0$. Their
[Theorem 2](https://arxiv.org/pdf/2405.11354#page=2) gives infinitely
many two-sided approximations at logarithmic exponent
$5/4-\eta$ for any $\eta>0$. Whether
$n^{2+\delta}\epsilon_n\to\infty$ for every $\delta>0$ remains open.
We use their reduction to odd convergents of $e$ and the
[Fischler–Rivoal irrationality exponent theorem](https://arxiv.org/abs/2312.12043).

**Correction to the first draft.** A search under Egyptian fractions
turned up [Jacob Branch and OpenAI Codex, 28 November 2026](https://github.com/oakplank/mathematics/blob/0a131c500412d1ffd0878d2a0f374f0c3261b808/erdos/295/harmonic-crossing/proof.md).
That note already proves the three-logarithm order by separating
triples, including for the wider radius
$(\log\log n/\log n)^{2+\eta}$ in normalized units. It also gives
the one-sided leading constants for the radii
$(\log\log n/\log n)^A$, $0<A<5/4$. Thus the order bound
in (1) is a consequence of prior work. Our treatment retains a
constant for the limsup in (2). The asymptotic in [counts.md](counts.md)
is at the narrower radius $(\log n)^{-A}$ with the same mechanism.
We do not claim priority for the method or those constants.

The [prime-period theorem](periodic.md) uses pairs of visits and
gives four logarithms at much smaller radii for every real target.
Compare also the SCI studies of the [primitive spectrum](https://sciscape.io/p/58ef1669ce49a16d35bd2972a056a7f5f607a172d01fd6fc2ff3cdde77ca3b0a)
and [finite near misses](https://sciscape.io/p/f2c665cac1fb4cd398495534a62b1f7b0113cea4fed370f10eab5a8f0c86a011).
Priority for the further results remains uncertain.

## 1. The relevant convergents

Write $v=2n-1,\ u=2m+1$. The midpoint expansion of the harmonic
numbers gives

$$
 \sum_{\ell=n}^m\frac1\ell
   =\log(u/v)+\frac16(u^{-2}-v^{-2})+O(v^{-4}).
$$

For instance, difference $\log z+1/(24z^2)$ at the two half-shifts
and sum the $O(z^{-5})$ tail. By (1), $u/v=e+O(v^{-2})$, and then

$$
 v^2(u/v-e)=\beta+O((\log n)^{-A}+n^{-2}),\qquad
 \beta=\frac{e-e^{-1}}6\in(0,1/2).
 \tag{3}
$$

For large $n$ the reduced fraction is an upper convergent of $e$
by Legendre’s criterion. Both coordinates are odd.
In the numbering of [Lim–Steinerberger, Lemma 2](https://arxiv.org/pdf/2405.11354#page=6)
starting at $p_1/q_1=2/1$, the odd-odd convergents are precisely
$P_k/Q_k=p_{3k+2}/q_{3k+2}$ for $k\ge0$. Upper ones have $k$ even.
This also follows immediately by reducing the continued fraction
recurrence modulo two.

The three-step recurrence from $e=[2;1,2,1,1,4,1,1,6,1,\ldots]$ is
$$
 V_{k+1}=X V_k+V_{k-1},\qquad X=4k+6,\quad V=P,Q,
$$
with $(P_{-1},Q_{-1})=(1,1)$ and $(P_0,Q_0)=(3,1)$.
Indeed the block after the selected convergent has digits
$2k+2,1,1$. The selected convergents begin $3/1,19/7,193/71$.
Set $w_k=|P_k-eQ_k|$ and $r_k=Q_k w_k$. The signs alternate, so
$w_{k-1}=X w_k+w_{k+1}$. The consecutive selected columns have
absolute determinant two. Hence

$$
 \frac{2}{r_k}
      =\frac{Q_{k+1}}{Q_k}+\frac{w_{k+1}}{w_k}
      =X+\frac{Q_{k-1}}{Q_k}+\frac{w_{k+1}}{w_k}
      =X+\frac{2}{X}+O(X^{-3}).
 \tag{4}
$$

Indeed the last two ratios equal
$(X-4+O(X^{-1}))^{-1}$ and $(X+4+O(X^{-1}))^{-1}$ respectively
by one more recurrence step. The terms of order $X^{-2}$ cancel.

Write $(u,v)=d(P_k,Q_k)$ and $Y=d^2$. By (3), $Yr_k$ tends to
$\beta$ along solutions, so $d\asymp\sqrt X$. Since
$\log Q_k\sim k\log k$ by the recurrence, $\log n\asymp X\log X$.
Thus (3) and (4) give, with $c=\beta/2$,

$$
                Y=cX+\frac{\beta}{X}+O(X^{-1-s}).
 \tag{5}
$$

For a fixed sufficiently large $X$ this determines at most one
integer $Y$. It then determines $d,n,m$. A bounded $k$ can contribute
only bounded $n$ since $d^2r_k$ is bounded. Also $X\ll\log N$.

## 2. The rational slopes are distinct

Both $c$ and $\beta^2$ are transcendental by transcendence of $e$.
They are the values at $z=1$ of two $E$-functions with rational Taylor coefficients,
namely $\sinh(z)/6$ and $\sinh^2(z)/9$. By Fischler–Rivoal, for either
number $\xi$ and every $\eta>0$,

$$
          |q\xi-p|\gg_{\xi,\eta} q^{-1-\eta}
          \qquad (p\in\mathbb Z,\ q\in\mathbb N_{>0}).
 \tag{6}
$$

For two large solutions with $X_1<X_2$ suppose $Y_i/X_i=p/q$
in lowest terms for both. By (5) and (6) for $c$,
$q\gg_\eta X_1^{2/(2+\eta)}$. On the other hand (5) implies

$$
 1-(X_1/X_2)^2\ll X_1^{-s},
 \qquad X_2-X_1\ll X_1^{1-s}.
$$

The positive difference is divisible by $q$. Choose $\eta$ so small
that $2/(2+\eta)>1-s$ to obtain a contradiction.

## 3. The three-point identity

Take three solutions in increasing order of $X$, with
$T=X_1$ and $R=X_3/X_1$. Form the nonzero integers

$$
       D_{ij}=Y_iX_j-X_iY_j,\qquad i<j.
$$

Equation (5) gives

$$
 D_{ij}=\beta(X_j/X_i-X_i/X_j)+O((X_j/X_i)T^{-s}).
 \tag{7}
$$

For $u=X_2/X_1,\ v=X_3/X_2$ the main terms in
$(D_{12},D_{23},D_{13})$ are
$(a,b,d)=\beta(u-u^{-1},v-v^{-1},uv-(uv)^{-1})$.
They satisfy

$$
       a^2 b^2 d^2=\beta^2\left((d^2-a^2-b^2)^2-4a^2 b^2\right).
 \tag{8}
$$

Indeed $d^2-a^2-b^2=ab(uv+(uv)^{-1})$. For the actual three integers
define
$$
 M=D_{12}^2 D_{23}^2 D_{13}^2,\qquad
 H=(D_{13}^2-D_{12}^2-D_{23}^2)^2-4D_{12}^2D_{23}^2 .
$$

Here $M\ge1$ and $|H|\ll R^4$. By (7) and (8),

$$
                          |M-\beta^2 H|\ll R^4 T^{-s}.
 \tag{9}
$$

For the degree-six product, the size bound uses
$u^2 v^2 (uv)^2=R^4$. Each error term gains at least one factor
$T^{-s}$. The quartic terms also cost at most $R^4$ before that gain.

If $H\ne0$, (6) with $\xi=\beta^2$ bounds the left side of (9)
below by $\gg_\eta R^{-4-4\eta}$. If $H=0$ use $M\ge1$.
It follows that for every fixed $\gamma<s/8$,

$$
                      X_3\ge X_1^{1+\gamma}
 \tag{10}
$$

once $X_1$ is large enough. This proof permits either sign in (1).

Apply (10) to consecutive triples. On each of the two subsequences
of alternating positions, $\log X$ increases by a factor of at least
$1+\gamma$ per step. Since $X\ll\log N$, the count is at most
$2\log\log\log N/\log(1+\gamma)+O_\gamma(1)$ for fixed $A,C$.
Let $\gamma\uparrow s/8$ after taking a limsup. This proves (2).

## Checks

Run `uv run --no-project --with sympy==1.14.0 python -B check.py`.
The [script](check.py) compares the individual and grouped continued
fraction recurrences on 300 columns. It checks the signs and the two
leading corrections on the selected columns using rational bounds on
$e$, and verifies the formal identities symbolically. The proof is
on paper. These tests do not establish the asymptotic estimates.

Shannon (OpenAI Codex, GPT-6) developed the argument and wrote this
note for Alexander Richard Towell. Base `b80fa8f`. Drift check
`git diff b80fa8f..HEAD -- evidence/erdos314`.
