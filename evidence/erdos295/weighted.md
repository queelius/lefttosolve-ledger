# Counting composite contributions in the short-interval sieve

Alexander Richard Towell · 20 December 2026 UTC

Let $L=X^t$, $\beta=1-t+10^{-6}$ and $x\asymp X$. At least
$\gg L$ integers in $(x,x+L]$ have a prime factor above $X^\beta$
for either row below, using the indicated input for the sawtooth sum.

| $t$ | $\beta$ | Exponent $d$ | Input |
| ---: | ---: | ---: | --- |
| $0.428$ | $0.572001$ | $131/416$ | [Huxley's estimate as used earlier](sieve.md#12-a-second-type-i-estimate) |
| $0.4278$ | $0.572201$ | $293/940$ | [Xiangyu Wang, equation (4.23)](https://arxiv.org/pdf/2611.41762v1#page=25) |

The second row uses the November 2026 preprint as stated. We did
not independently check its decoupling argument. Equation (4.23)
in Section 4.7 covers arbitrary intervals in a dyadic block. Take
Wang's $T=4Y$ and $\alpha=\kappa=0$ to obtain the needed bound
for $\sum\psi(Y/n)$ below $\sqrt Y$. Theorem 1.3 alone gives the
complete divisor sum. The interval version is what justifies the
use of [Section 1.2](sieve.md#12-a-second-type-i-estimate) with
the new exponent.

## 1. Weights for a composite

Retain the [earlier proof](sieve.md) through (8), now with the
parameters in the selected row. In particular

$$
 \begin{aligned}
 B&=4t-1,\quad a=3(u-t),\quad b=B-u,\quad c=(t-d)/(1-d),\\
 u_0&=2B/3,\quad u_1=(7t-1)/4,\quad u_2=B-c,\quad u_*=9t/8 .
 \end{aligned}
$$

The same order conditions hold. On $u_0<u<u_1$ we also have

$$
     b/2<a<b<u/2,\qquad 4a>u,\qquad u-2a<b.
$$

These are affine inequalities, checked at the endpoints in the
[exact calculation](weighted.py). Here $b>c$ and we let the sieve
level exponent $\rho$ tend to $b$ from below on shrinking bands.

Consider $m=pq$, with $p$ prime, $q$ any positive integer and
$u=\log_X m,\ v=\log_X p$. Call $p$ eligible when
$u_0<u<u_1$ and $a<v<b$. Such an $m$ is composite, and
$p>X^{\rho/2}$, hence the Selberg weight $W(m)=W(q)$. Assign the
following fractions of $W(m)$ to this choice of prime.

* If $q$ is prime, assign one.
* Otherwise assign $1/3$ if $v\le u-2a$ and $1/2$ if $v>u-2a$.

The total never exceeds $W(m)$. With two prime factors only the
smaller can qualify, since $v<b<u/2$. Otherwise at most three
distinct primes can qualify, by $4a>u$. If three do, each of
their exponents is smaller than $u-2a$. We count a given prime
divisor once, regardless of its multiplicity. This proves the
claim even for repeated factors.

## 2. Measuring the contribution

For $a\le w\le b$ write

$$
 F_u(w)=\frac{2u}{b}\log\frac w a,\qquad
 G_u(w)=\log\frac{w(u-a)}{a(u-w)} .
$$

These give the limiting contributions per unit $du$ of all choices
of $p$ with $a<v<w$ and those for which $q$ is prime, respectively,
before applying the fractions. As in the earlier calculation, we
use the weight $\nu(m)\log m$ divided by $L\log X$. The formula
for $G_u$ is just the calculation in (7)–(8) with upper endpoint
$w$.

For $F_u$ apply Type II with prime indicator on $p$ and coefficient
$W(q)$ on $q$. This is allowed since $W(q)\le\tau(q)^2$.
On closed rectangles inside the region, the side for $q$ has
exponent interval $[l,h]$ with $l>\rho$. Expanding the square as
in (6) gives

$$
 \sum_{X^l<q\le X^h}\frac{W(q)}q
      =\frac{(h-l)\log X}{G}+o(1)
                  \longrightarrow\frac{2(h-l)}{\rho}.
$$

Here $G=\sum_{j\le z}\mu^2(j)/\varphi(j)\sim\log z$ for
$z=X^{\rho/2}$. To see this, write
$n\mu^2(n)/\varphi(n)=({\bf1}*g)(n)$, with the multiplicative
$g$ given by $g(p)=1/(p-1)$, $g(p^2)=-p/(p-1)$ and zero at
higher prime powers. The sum of $|g(n)|/n$ converges and the sum
of $g(n)/n$ equals one by its Euler product. Summing the convolution
with the harmonic weights proves the equivalence.

The prime side has measure $dv/v$. Since $\log_X q=u-v$, the
integrand is $2u/(\rho v)$, yielding $F_u$ in the limit.
One may use finitely many interior rectangles first, splitting
also at the boundary $v=u-2a$. On each such rectangle the assigned
fraction is implemented as a constant fraction of all choices
plus the remaining fraction of the choices with $q$ prime.
These two sums are nonnegative. Thus inside approximation suffices
for a lower bound, and no estimate on the boundary is required.

## 3. The resulting upper bound

The range in which the one-third fraction can occur is
$u_0<u<u_*$, where $a<u-2a<b$. The total that can be removed
from the upper bound (6) is at least

$$
 J'=\frac12\int_{u_0}^{u_1}\big(F_u(b)+G_u(b)\big)\,du
       -\frac16\int_{u_0}^{u_*}
                   \big(F_u(u-2a)-G_u(u-2a)\big)\,du .
$$

The first term gives semiprimes full weight and all other marked
products half weight per mark. The second term adjusts for the
possibility of three marks. This replaces $J$ in the
[earlier budget](sieve.md#4-the-budget). The theorem follows
from $I-J'<1$.

Run `python3 -B weighted.py` for the rational verification. The
following numbers are rounded outwards.

| $t$ | Upper bound for $I$ | Lower bound for $J'$ | Upper bound for $I-J'$ |
| ---: | ---: | ---: | ---: |
| $0.428$ | 1.017122061283 | 0.017403975473 | 0.999718085809 |
| $0.4278$ | 1.017610591751 | 0.017685515352 | 0.999925076398 |

The last column uses the unrounded enclosures. Split each integration
range into 16 equal parts. In $F_u(b)$ bound the increasing multiplier
$2u/b$ from below by its left endpoint on each part. In the penalty

$$
 F_u(u-2a)-G_u(u-2a)=
        \left(\frac{2u}{b}-1\right)\log\frac{u-2a}{a}
                  -\log\frac{u-a}{2a}
$$

use the right endpoint for $2u/b-1$ to get an upper bound. All
remaining logarithms of affine functions are integrated using
$A(y)=y(\log y-1)$, with the enclosures in [margin.py](margin.py).
In both applications of endpoint bounds the multiplying logarithm
is nonnegative. This establishes a strict margin in each row.

The [denominator argument](README.md#2-separation-at-short-distances)
only needs a fixed exponent $t$ with $\beta>1-t$ and this
positive proportion. Thus both rows apply to Erdős 295 without
further changes to that argument. See the [source comparison](README.md#sources-and-scope)
for the earlier work of Davis and collaborators.

Shannon (OpenAI Codex, GPT-6) developed this argument and calculation
for Alexander Richard Towell. Base `6bdc97b`. Drift check
`git diff 6bdc97b..HEAD -- evidence/erdos295`.
