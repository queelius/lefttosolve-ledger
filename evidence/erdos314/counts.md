# How frequently does a consecutive harmonic sum approach one?

Alexander Richard Towell · 20 December 2026 UTC

Put $E(n,m)=\sum_{j=n}^{m}1/j-1$. For real $a<b$ and $A\ge0$ write

$$
 C_A(N;a,b)=
 \#\{(n,m):2\le n\le N,\ m\ge n,\quad
         a< n^2(\log n)^A E(n,m)\le b\}.
$$

Set $c=(e-e^{-1})/12$, $L=\log N$, $S=L/\log L$.

**Theorem.** For fixed $a,b$ and $0<A<5/4$,

$$
 C_A(N;a,b)\ \sim\
 \frac{e(b-a)}{\sqrt c\,(3-2A)}\,
       \frac{L^{3/2-A}}{(\log L)^{3/2}} .
 \tag{1}
$$

At $A=0$ put $\Psi(x)=\operatorname{sgn}(x)\sqrt{|x|}$. Then

$$
 C_0(N;a,b)\ \sim\
      \frac{\Psi(c+2eb)-\Psi(c+2ea)}{3}\,S^{3/2}.
 \tag{2}
$$

See also the [discrete limits](resonance.md) at the singular center of (2).

In particular $a=0,b=1$ gives the **one-sided** frequency of the
overshoots in [Erdős 314](https://erdosproblems.ai/wiki/problems/unit_fractions/E0314).
At all sufficiently large qualifying indices with positive error, the
right endpoint is automatically the first crossing. Indeed $m\sim en$
and deleting the last summand removes much more than the error.

For $5/4\le A\le2$ an upper bound is

$$
 C_A(N;a,b) \le L^{\,\min(1/4,\,1-A/2)+o(1)}.
 \tag{3}
$$

For $A>2$ see the [triple-logarithm bound](README.md).
The change at $5/4$ in our results reflects the discrepancy estimate.
No optimality of that cutoff is claimed.

[Lim and Steinerberger](https://doi.org/10.1112/mtk.70009) gave
infinitely many approximations at exponent $5/4-\eta$ for each
$\eta>0$. We use their odd-convergent construction in both directions,
and the [irrationality theorem of Fischler and Rivoal](https://arxiv.org/abs/2312.12043)
to obtain a counting asymptotic. The eventual lower bound remains open.

[Branch and OpenAI Codex, 28 November 2026](https://github.com/oakplank/mathematics/blob/0a131c500412d1ffd0878d2a0f374f0c3261b808/erdos/295/harmonic-crossing/proof.md)
already obtained the leading constant on each side at radius
$(\log\log n/\log n)^A$ for $0<A<5/4$. Their $a$ equals $2c$
here. Formula (1) keeps the logarithmic factor when passing to the
narrower radius $(\log n)^{-A}$. The leading constant is the same.
We make no priority claim for that constant or the method.
Formula (2) treats an interval of fixed width.

## 1. Parameters

Use the [notation and derivation in Section 1](README.md#1-the-relevant-convergents).
Thus $u=2m+1$, $v=2n-1$, $X=4k+6$ and $P_k,Q_k$ are the odd-odd
convergent columns. For bounded $n^2 E(n,m)$,

$$
 n^2 E(n,m)=\frac{v(u-ev)-2c}{4e}+O(1/n).
 \tag{4}
$$

Conversely bounded $v(u-ev)$ gives the same formula. For all sufficiently
large pairs counted when $A>0$, the parameters are uniquely

$$
     (u,v)=d(P_k,Q_k),\qquad k\equiv0\bmod2,\quad d>0\ \text{odd}.
$$

For $A=0$ include odd $k$ also. The pairs that do not reduce to
convergents contribute only $O(\log N)$. In fact $|u/v-e|\le C/v^2$
for some fixed $C$. For $u/v=p/q$ in lowest terms, $v=dq$ and
Legendre implies $d\le\sqrt{2C}$ for a nonconvergent. On a dyadic
denominator interval $[Q,2Q)$ the distinct reduced fractions are at
least $1/(4Q^2)$ apart and lie within $C/Q^2$ of $e$.

On convergent rays we have $d\ll\sqrt X$ and, uniformly in that range,

$$
 n^2 E(n,m)
 =\frac{(-1)^k d^2/X-c}{2e}+O(X^{-2}).
 \tag{5}
$$

This uses $r_k=2/X+O(X^{-3})$. Also
$\log n=(X/4)\log X+O(X)$ since $\log Q_k=k\log k+O(k)$.
For each fixed $0<\rho<1$, all such pairs with large
$k\le(1-\rho)S$ satisfy $n\le N$, while none with
$k\ge(1+\rho)S$ do, once $N$ is sufficiently large.

At $A=0$ the positive and negative rays in (5) give two parts of
the same integral. On even $k$ count positive odd $d$ with
$d^2/X$ between $c+2ea$ and $c+2eb$. This gives

$$
 \frac{\sqrt X}{2}
 \left(\sqrt{(c+2eb)_+}-\sqrt{(c+2ea)_+}\right)+O(1)
$$

per $k$, where $x_+=\max(x,0)$. The endpoint error $O(X^{-2})$
changes this by $O(1)$ even if a square root vanishes. Odd $k$ give
the analogous negative part. Summing $\sqrt X/2$ through $S$ on
either parity gives $(1/3+o(1))S^{3/2}$. Squeeze by $(1\pm\rho)S$
and let $\rho\downarrow0$. The nonconvergent term
$O(\log N)=o(S^{3/2})$ is absorbed in the error, proving (2).

## 2. The elementary range

For $0<A<1/2$ only even $k$ occur in the tail, with $d^2/X\to c$.
By (5) the eligible values of $d^2/X$ are bracketed by intervals
with endpoints

$$
 c+2e(a+o(1))\left(\frac X4\log X\right)^{-A},
 \quad
 c+2e(b+o(1))\left(\frac X4\log X\right)^{-A}.
$$

In particular both the outer and inner intervals have the same
first-order length. Taking square roots, multiplying by $\sqrt X$
and counting odd integers gives

$$
 \left(\frac{e(b-a)}{\sqrt c}+o(1)\right)
             \frac{k^{1/2-A}}{(\log k)^A}+O(1)
$$

for each large even $k$. The accumulated $O(S)$ rounding error
is negligible in this range. Partial summation on the even indices gives (1).
We address the rest of the range by reversing the order of counting.

## 3. Quadratic discrepancy

Set $\alpha=1/(8c)$. By Fischler–Rivoal the irrationality exponent
of $c$ equals two. So does that of $\alpha$, by invariance under
nonconstant invertible rational linear fractional maps. In particular,
for any $\eta>0$,

$$
        \|r\alpha\|_{\mathbb Z}\gg_\eta r^{-1-\eta}
        \qquad (r\ge1).
 \tag{6}
$$

For any interval of odd integers $d\le M$ and any interval modulo one,
the count of $\alpha d^2\bmod1$ differs from the uniform prediction
by at most $M^{1/2+o(1)}$. To see this let $S_h$ be the sum of
$\exp(2\pi i h\alpha d^2)$ over those odd integers. Squaring and
grouping by the gap $2r$ gives

$$
 |S_h|^2\ll M+\sum_{1\le r\le M}
       \min(M,\|8hr\alpha\|_{\mathbb Z}^{-1}).
$$

For $H\le h<2H$, $1\le H\le M$, each product $8hr$ has at most
$M^{o(1)}$ representations. The points $j\alpha\bmod1$ for
$1\le j\le16HM$, together with zero, have separation
$(HM)^{-1-o(1)}$ or larger by (6). Ordering them by distance to zero
therefore gives $\sum_{H\le h<2H}|S_h|^2\le HM^{1+o(1)}$.
Cauchy–Schwarz on dyadic blocks now gives
$\sum_{1\le h\le M}|S_h|/h\le M^{1/2+o(1)}$.
Apply the Erdős–Turán discrepancy inequality.

## 4. Counting with a moving width

Write $k=2\ell$, so $X=8\ell+6$. For odd $d$ define

$$
   x_d=d^2/c,\qquad
   W(d)=\frac{e}{4c}\,x_d\left(\frac{x_d}{4}\log x_d\right)^{-A}.
$$

For every $0<A<2$ the pairs in question satisfy $X\sim x_d$, and
the window in (5) becomes

$$
     (a+o(1))W(d)<\alpha d^2-\ell-\tfrac34
                           \le(b+o(1))W(d).
 \tag{7}
$$

More precisely, fixing any small $\eta>0$, replacing $a,b$ by
$a-\eta,b+\eta$ gives a necessary condition and by
$a+\eta,b-\eta$ gives a sufficient one for large $d$, apart from
the cutoff $n\le N$. For necessity use (5) and
$d^2-cX=8c(\alpha d^2-\ell-3/4)$. For sufficiency (7) first gives
$X=x_d+O(W(d))\sim x_d$, so (5) applies and its error after
multiplication by $(\log n)^A$ tends to zero. Cut off $d$ at
$M=2\sqrt{cS}$ up to arbitrarily small fixed relative changes,
using the cutoff in Section 1.

On $D\le d<(1+\rho)D$ with fixed small $\rho>0$ we have
$W(d)=(1+O_A(\rho))W(D)$ for large $D$. Bound (7) on both sides
by constant intervals of respective lengths
$(b-a+O_{a,b,A}(\eta+\rho))W(D)$. For such a constant interval $I$
the number of eligible $\ell$ for one $d$ is the count of translates
of a unit-spaced lattice falling in $I$. This is $\lfloor|I|\rfloor$
plus an indicator of an interval modulo one of length $\{|I|\}$.
Consequently the total differs from $|I|$ times the number of odd
indices by at most $D^{1/2+o(1)}$, even when $W(D)>1$.

Sum the geometric blocks. For $A<5/4$ the discrepancy
$M^{1/2+o(1)}$ is negligible compared with $M W(M)$.
Partial summation, or integration of the regularly varying factor,
gives

$$
 \sum_{\substack{d\le M\\d\ {\rm odd}}} W(d)
 \sim\frac{M W(M)}{2(3-2A)},\qquad
 W(M)\sim\frac{e}{c}\frac{L^{1-A}}{\log L}.
$$

A bounded initial segment in this sum is omitted. Letting the
window and cutoff tolerances tend to zero proves (1).
For $5/4\le A<2$ the same upper estimate gives
$O(M^{1/2+o(1)})$, with a bounded or logarithmic main sum when
$A\ge3/2$.

## 5. A second upper estimate

For $5/4\le A\le2$ and $D\le d<2D$, (5) gives the necessary condition

$$
 \|\alpha d^2-3/4\|_{\mathbb Z}\ll D^{2-2A}.
$$

The displayed bound absorbs the $O(X^{-2})$ error even at $A=2$.
There is at most one $\ell$ per large $d$. For two such $d_1<d_2$
we obtain $\|\alpha(d_2^2-d_1^2)\|_{\mathbb Z}\ll D^{2-2A}$.
Among positive integers $j\le4D^2$ the number meeting this condition
is at most $D^{4-2A+o(1)}$ by (6) and separation. Each such $j$
has at most $D^{o(1)}$ representations as a difference of two
squares by factoring it. Thus there are at most $D^{2-A+o(1)}$
choices on this block. Summing dyadically and combining with Section 4
proves (3).

Shannon (OpenAI Codex, GPT-6) developed this argument and wrote the
note for Alexander Richard Towell. Base `4b52978`. Drift check
`git diff 4b52978..HEAD -- evidence/erdos314`.
