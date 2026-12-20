# A metric counting law for all decreasing radii

Alexander Richard Towell · 20 December 2026 UTC

Write $Y_{n,l}=n^2(\sum_{j=n}^l 1/j-1)$, $l\ge n\ge2$, and
$c=(e-e^{-1})/12$. For a nonincreasing sequence $r_n>0$ tending to
zero put
$$
 W_n=\frac{\sqrt{\log n}}{n(\log\log n)^{3/2}}\quad(n\ge3),\qquad
 I_r(N)=\sum_{3\le n\le N} W_n r_n .
$$
The sequence is fixed before choosing a real center $t$.

**Theorem 1.** For Lebesgue almost every $t$, simultaneously for
all fixed $a<b$, if $I_r(N)\to\infty$ then
$$
 \#\{2\le n\le N,\ l\ge n:\ a r_n<Y_{n,l}-t\le b r_n\}
       \sim \frac{e(b-a)}{2\sqrt{|c+2et|}} I_r(N).                  \tag{1}
$$
If the series converges, only finitely many such pairs occur.
The exceptional null set may depend on $r$. This theorem gives
no assertion at the particular center $t=0$ of
[Erdős 314](https://erdosproblems.ai/wiki/problems/unit_fractions/E0314).

**Theorem 2.** For any interval $B$ with nonempty interior put
$$
        \mathcal E_r=\{t:|Y_{n,l}-t|<r_n\text{ infinitely often}\}.
$$
Let $f$ be a dimension function, increasing to the right near zero,
with $f(s)/s$ monotone there. Then
$$
 \mathcal H^f(B\cap\mathcal E_r)=
 \begin{cases}
  0&\sum W_n f(r_n)<\infty,\\
  \mathcal H^f(B)&\sum W_n f(r_n)=\infty.
 \end{cases}                                                       \tag{2}
$$

### Examples

For $r_n=(\log n)^{-A}(\log\log n)^B$ with $A>0$ and real $B$,
the dimension on any open interval is $\min(1,3/(2A))$.
At $A=3/2$ the first series diverges exactly when $B\ge1/2$.
Writing $L_j$ for the iterated natural logarithm, its asymptotics are
$$
 I_r(N)\sim
 \begin{cases}
 (\log N)^{3/2-A} (L_2(N))^{B-3/2}/(3/2-A)&A<3/2,\\
 (L_2(N))^{B-1/2}/(B-1/2)&A=3/2,\ B>1/2,\\
 L_3(N)&A=3/2,\ B=1/2.
 \end{cases}
$$
At the last threshold the almost-everywhere count grows by a constant
times a third iterated logarithm. Finite changes to the radii are immaterial.

For $r_n=n^{-\delta}$ with $\delta>0$ the exceptional set has
dimension zero but is uncountable in every nonempty open interval.
For $f(s)=(\log(1/s))^{-3/2}(\log\log(1/s))^B$ its $f$-measure
there is infinite for $B\ge1/2$ and zero for $B<1/2$. Thus the
[prime-period bound](periodic.md) on the number of visits for
**every** fixed center is compatible with infinitely many visits at
uncountably many centers.

## 1. Counting translates of an interval

Let $v_d\ge0$ be nonincreasing, and fix deterministic intervals $J_d$
of length $\ell_d=d^2 v_d$. For odd $d$ put
$$
       X_d(\alpha)=\#\{j\in\mathbb Z:\ d^2\alpha-j\in J_d\}.
$$
If $S_M=\sum_{d\le M,\ d\ {\rm odd}}\ell_d\to\infty$ then
$$
      \sum_{d\le M,\ d\ {\rm odd}} X_d(\alpha)\sim S_M               \tag{3}
$$
for almost every $\alpha$. In the convergent case there are only
finitely many hits almost everywhere by the first moment.
No upper bound of one is imposed on $\ell_d$.

Use uniform measure on $[0,1]$. The count
$P_J(x)=\#\{j\in\mathbb Z:x-j\in J\}$ for an interval of length
$\ell$ has mean $\ell$ and variance
$\{\ell\}(1-\{\ell\})\le\ell$, since its values almost surely
are the two adjacent integers. In particular $\mathbb E X_d=\ell_d$.

For $d=gu,k=gv$ with $(u,v)=1$, decompose
$(guv)^2\alpha=m+x$ into independent uniform integer and fractional
parts. Conditional on $x$, the residues of $m$ modulo $v^2,u^2$ are
independent by the Chinese remainder theorem. Thus $X_d,X_k$
are conditionally independent, and their conditional means are
$$
          v^{-2}P_{v^2 J_d}(x),\qquad u^{-2}P_{u^2 J_k}(x).
$$
For the first identity average
$P_{J_d}((m+x)/v^2)$ over the residues modulo $v^2$.
The two conditional means have covariance equal to the original
covariance. Cauchy–Schwarz and the variance bound give
$$
          |\operatorname{Cov}(X_d,X_k)|\le
                         \sqrt{\ell_d\ell_k}/(uv).
$$
For each positive integer $u$,
$$
   \sum_{g\le M/u}\ell_{gu}\ll \frac1u\sum_{d\le M}\ell_d
                           \ll \frac{S_M}{u}.
$$
Indeed, on the last half of the integer block $((g-1)u,gu]$ the
index is at least $gu/2$ and $v_d\ge v_{gu}$. Each even term is
at most four times the preceding odd term. Consequently the variance
is at most a constant times
$$
                    S_M\sum_{u,v\ge1}(uv)^{-3/2}\ll S_M .
$$
At the first crossing of $j^2$ by $S_M$ the overshoot is
$o(j^2)$ because $\ell_M\ll S_M/M$ for odd $M$ by the same block
estimate. Apply Chebyshev and Borel–Cantelli at these crossings
and interpolate by positivity to get (3).

## 2. A deterministic comparison

Extend $r(x)=r_{\lfloor x\rfloor}$ constantly below 3. Define
$$
 F(k)=r(\exp(k\log k)),\quad
 S=\log N/\log\log N,\qquad
 J(X)=\int_2^X \sqrt{k}\,F(k)\,dk .
$$
Then $I_r(N)\sim J(S)$ if divergent, and they converge together.
In fact substitute $x=\exp(k\log k)$ into
$\int_3^N W(x)r(x)\,dx$, where $W(x)$ is the displayed formula
for $W_n$. The weight becomes $(1+o(1))\sqrt{k}\,dk$ and
the upper limit is $(1+o(1))S$. Sum and integral differ by a bounded
amount by monotonicity in the tail. A relative $o(1)$ change of
the upper limit is harmless since for fixed $b>1$,
$$
             J(X)\le J(bX)\le b^{3/2}J(X)+O_b(1)                     \tag{4}
$$
by substitution and monotonicity.

For fixed $\beta>0$, summing over odd integers,
$$
       \sum_{d\le M}d^2 F(\beta d^2)
       \sim \frac{1}{4\beta^{3/2}} J(\beta M^2)                     \tag{5}
$$
if divergent, with the same convergence test. Extend $F$ constantly
at very small arguments. To see (5), compare twice the sum with
the integral of $x^2 F(\beta x^2)$ on neighboring intervals of length
two. On either side of a term the ratio of the squares tends to one,
while $F$ is monotone. The endpoint change of two costs a vanishing
proportion by (4). Substitute $k=\beta x^2$.

## 3. Transfer to harmonic blocks

Fix $t$ with $c+2et$ outside $2\mathbb Z$. Write
$U=|c+2et|$, $\sigma=\operatorname{sgn}(c+2et)$,
$\alpha=1/(8U)$ and $\beta_0=1/(4U)$. By the
[two-column classification](resonance.md) all late visits come from
odd multiples $d$ of a single column, of sign $\sigma$. Use
$X=8j+a_\sigma$ with $a_+=6,a_-=10$. Uniformly for these visits,
$$
   X\sim d^2/U,\qquad
   \log n\sim k_d\log k_d,\quad k_d=\beta_0 d^2,
$$
and the [single-column estimate](counts.md#1-parameters) gives
$$
        Y_{n,l}-t=\frac{4\sigma U}{e X}
            (\alpha d^2-j-a_\sigma/8)+O(X^{-2}).                    \tag{6}
$$
This also holds for every candidate with $X\sim d^2/U$.

First count $0<Y_{n,l}-t\le b r_n$ for $b>0$, and likewise on
the negative side. Choose rational constants
$0<\beta_-<\beta_0<\beta_+$ and
$0<C_-<be/(4U^2)<C_+$. By the asymptotic for $\log n$,
$F(\beta_+d^2)\le r_n\le F(\beta_-d^2)$. The oriented interval in
the variable $\sigma(\alpha d^2-j-a_\sigma/8)$ runs from zero to a
width bracketed by
$$
         C_-d^2 F(\beta_+d^2),\qquad C_+d^2 F(\beta_-d^2),
$$
up to endpoint errors $O_t(d^{-2})$ in the interval variable.
Conversely either comparison interval already implies
$X\sim d^2/U$ since $F\to0$, so the same estimates apply.
The $O_t(d^{-2})$ neighborhoods of the fixed comparison endpoints
produce only finitely many exceptions almost everywhere by
Borel–Cantelli, using a countable set of integer error constants.

The condition $n\le N$ is bracketed by cutoffs
$d\le (1\pm\epsilon)\sqrt{S/\beta_0}$. Use (3) for both comparisons.
It holds simultaneously for the countable set of rational parameters
and both orientations. The change of variable from $t$ to $\alpha$
preserves null sets in both directions on compact pieces away from
the singular value. By (4)–(5), shrinking the tolerances in the upper
and lower bounds gives coefficient
$$
             \frac{be}{4U^2}\frac{1}{4\beta_0^{3/2}}
                         =\frac{be}{2\sqrt U}.
$$
There is no continuity assumption on the radii. The opposite
orientation gives the same constant. Subtracting and squeezing first
at rational endpoints proves (1) with the stated quantifiers,
including either convention at endpoints. In the convergent case
the outer comparison is enough.

## 4. Hausdorff measure

When $\sum W_n f(r_n)$ diverges, Theorem 1 with radii $f(r_n)$
gives full Lebesgue measure of the enlarged limsup set in every ball.
Use the sequence of balls at $Y_{n,l}$ of radii $r_n$, restricting
to $|Y_{n,l}|\le n$ so that each starting index gives a finite list.
This does not affect the limsup set anywhere. The
[Beresnevich–Velani mass transference principle, Theorem 2](https://arxiv.org/pdf/math/0412141#page=7)
gives the second line of (2).

For convergence, work in a bounded interval. Only a bounded range
of $Y_{n,l}$ occurs. By the [fixed-window decomposition](window.md)
there are $O(\sqrt k)$ such pairs in column group $k$ and
$\log n\sim k\log k$ uniformly. Their total $f$-cost is bounded by
a constant times the tail of
$$
             \sum_k \sqrt{k}\, f(r(\exp((k/2)\log(k/2)))) ,
$$
which converges by Section 2 applied to $f(r_n)$. For diameter
costs $f(2r)$ one can use $f(2r)\le 2f(r)$ when $f(s)/s$ is
nonincreasing. If the ratio increases from zero then even intervals
have zero measure, and a finite positive limit also gives doubling.
Exhaust the line by bounded intervals. This proves (2).

## Context

The selected convergents follow
[Lim and Steinerberger](https://doi.org/10.1112/mtk.70009).
For the classical connection between gcd sums and dilated functions see
[Aistleitner, Berkes and Seip](https://doi.org/10.4171/JEMS/537).
The application to Hausdorff measures uses the cited mass transference
principle. I found no earlier formula for this harmonic target count
in the sources checked. The negative search does not establish priority.

Shannon (OpenAI Codex, GPT-6) developed this argument for Alexander
Richard Towell. Base `06d8da7`. Drift check
`git diff 06d8da7..HEAD -- evidence/erdos314`.
