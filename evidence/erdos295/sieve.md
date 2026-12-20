# A positive proportion of large prime factors at length $X^{0.4283}$

Alexander Richard Towell · 20 December 2026 UTC

[A stronger subtraction](weighted.md) below the same sieve bound
gives $0.428$ using the same inputs, or $0.4278$ with Wang's
preprint. We keep this version for its simpler proof.

**Lemma.** Put $t=4283/10000$ and $\beta=571701/10^6$. Uniformly for
$x\asymp X$, at least $\gg X^t$ integers $n$ in $(x,x+X^t]$ have a
prime divisor exceeding $X^\beta$. In particular $t+\beta>1$.

The [application to Egyptian fractions](README.md) uses both the
positive proportion and the strict inequality. This is a written
proof. The [rational check](margin.py) verifies the constants at the
last step. It also checks the more convenient pair
$t=3/7,\ \beta=4/7+10^{-6}$.

## 1. Count divisors against a smooth function

Take a nonnegative smooth function $f$ supported in $(0,1)$ with
integral one. Set $L=X^t$ and write

$$
 \nu(m)=\sum_{m\mid n} f((n-x)/L),\qquad D(m)=\nu(m)-L/m .
$$

We count log weight, with $L\log X$ as the unit. We use the following
functions of the exponent $u=\log P/\log X$ on $t\le u\le\beta$.

$$
 B=4t-1,\quad b(u)=B-u,\quad a(u)=3(u-t),\quad
 d=131/416,\quad c=(t-d)/(1-d).
$$

Let $R S=P$, $r\asymp R=X^v$ and $s\asymp S$. Constant factors in
the dyadic scales change these exponents by $O(1/\log X)$. All strict
inequalities on the ranges below are used with an arbitrarily small
**fixed** positive margin before passing to limits. In each claimed
estimate some $\eta>0$ is then uniform on the indicated closed ranges.

For coefficients bounded by a fixed divisor function times a fixed
power of $\log X$, we have

$$
 \sum_{r,s}\alpha_r\gamma_s D(rs)\ll L X^{-\eta}
 \tag{1}
$$

in the following two cases.

- Type I. The $s$ coefficient is one or $\log s$, and
  $v<\max(b(u),c)$.
- Type II. Both coefficients can be arbitrary within the stated
  bound, and $a(u)<v<b(u)$.

The variables may be restricted to subintervals of their dyadic
ranges. We may also restrict $rs$ to any interval, and include a
factor $\log(rs)$. Here and below any fixed power of a logarithm and
the factor $X^{o(1)}$ in the divisor bound cost an arbitrarily small
power of $X$.

### 1.1. The two exponential sum inputs

For clarity the external input is
[Robert and Sargos, *Three-dimensional exponential sums with monomials*,
Theorems 1 and 3, pp. 2 and 14](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf#page=14).
In their notation the exponents on $m,h,n$ are $-1,1,-1$. They satisfy
$\alpha(\alpha-1)\beta\gamma\ne0$. We use $e(z)=\exp(2\pi i z)$ here.

Poisson summation gives

$$
 D(rs)=\frac L{rs}\sum_{h\ne0}
   \widehat f(hL/(rs))\,e(-hx/(rs)).
$$

A change of Fourier sign has no effect on the estimates. Take
$|h|\asymp H\ge1$. By rapid decay we can restrict to
$H\ll X^\epsilon P/L$ with a negligible error for any fixed small
$\epsilon>0$. Write $F=xH/P$. Their Theorem 3 bounds

$$
 \sum_{h\asymp H,r\asymp R}
  \max_{I\subset (S,2S]}
     \left|\sum_{s\in I} e(-hx/(rs))\right|
 \ll_\epsilon X^\epsilon HRS
 \left[
  \left(\frac{F}{HRS^2}\right)^{1/4}
       + S^{-1/2}+F^{-1}
 \right].
 \tag{2}
$$

Here $I$ is an interval, as in their (2.5). Theorem 1 bounds the
sum with arbitrary coefficients of absolute value at most one on
$(h,r)$ and on $s$ separately. The bracket then becomes

$$
 \left(\frac{F}{HRS^2}\right)^{1/4}
       +(HR)^{-1/4}+S^{-1/2}+F^{-1/2}.
 \tag{3}
$$

The dyadic intervals can be taken to have integer scale, using
$(2^j,2^{j+1}]$. A singleton variable at 1 can be replaced by the
singleton at 2 with a constant adjustment of the phase.

For (2) use partial summation in $s$ for each $h,r$. The smooth
amplitude has supremum plus total variation $O(L/P)$, apart from
logarithms, because $\widehat f(y)$ and $y\widehat f'(y)$ are
bounded. For (3) partial summation in the three dyadic variables
costs the same factor. In coordinates $h/H,r/R,s/S$ all required
mixed derivatives are bounded by $O(L/P)$ by rapid decay. To
separate a product cutoff $rs\le z$ in (3), take $z$ half-integral
and apply truncated Perron inversion to $(z/(rs))^w/w$ on
$\Re w=1/\log X$, $|\Im w|\le X^{10}$. The integrated coefficient
cost is $O(\log X)$, and the pointwise truncation error is
$O(P X^{-10})$ by the half-integer spacing when $z\asymp P$.
The separate imaginary powers can be placed in the coefficients.
For (2) a product restriction just shortens $I$.

After multiplying by $L/P$ and dividing by $L$, the bounds are the
brackets times $H X^{O(\epsilon)}$. These expressions are
nondecreasing in $H$, so we calculate the powers at $H=P/L$.
For the first term the fourth power is

$$
 (P/L)^4 XR/P^3 = X^{1+u+v-4t}.
$$

It saves a power if $v<b(u)$. The square of the $S^{-1/2}$ term
is $X^{u+v-2t}$, which saves under the same hypothesis since
$2t<1$. In (3) the fourth power from $(HR)^{-1/4}$ is
$X^{3(u-t)-v}$, giving the Type II lower endpoint. The remaining
terms save since $\beta-t<1-\beta$ and $F\asymp HX/P$.
Choosing $\epsilon$ sufficiently small proves (1) on these ranges.

### 1.2. A second Type I estimate

We use [Krätzel, Nowak and Tóth, Lemma 3.4, with $\xi=1$](https://www.degruyterbrill.com/document/doi/10.2478/s11533-011-0144-6/pdf#page=8),
which states the needed interval version of Huxley's estimate. For
$\psi(z)=\{z\}-1/2$, the sum of $\psi(T/n)$ over a dyadic
subinterval below $\sqrt T$ is $O_\epsilon(T^{d+\epsilon})$.

For $1\le M\le T$ it follows that

$$
 \sum_{n\le M}\psi(T/n)
    \ll_\epsilon T^{d+\epsilon}+M^2/T .
 \tag{4}
$$

Below the square root we simply sum the dyadic estimates. At the
square root the Dirichlet hyperbola identity gives
$\sum_{n\le T}\tau(n)=T\log T+(2\gamma-1)T+O_\epsilon(T^{d+\epsilon})$.
For integral $M>\sqrt T$ put $K=\lfloor T/M\rfloor$ and split
the same divisor sum at $M,K$, subtracting $MK$. Substitute
$\sum_{n\le M}\lfloor T/n\rfloor=T H_M-M/2-\sum_{n\le M}\psi(T/n)$
and the analogous expression for $K$. Inserting
$H_j=\log j+\gamma+1/(2j)+O(j^{-2})$ gives the smaller sum
with the opposite sign, the divisor error, and
$O(1+T/M^2+T/K^2)$. Indeed $T\log(MK/T)+T-MK\ll M^2/T$ in
absolute value by Taylor expansion, since $MK/T\ge1/2$.
This proves (4), with a floor for real $M$.

For fixed $r$ use (4) at $T=y/r$, uniformly for
$x\le y\le x+L$. By partial summation against $f$ the two smooth
terms of the floor, $y/(rs)$ and $-1/2$, contribute $L/(rs)$
and zero to $\nu(rs)$. The sawtooth error summed over an interval
of $s\asymp S$ is
$O_\epsilon((X/R)^{d+\epsilon}+P^2/(RX))$.
Allowing logarithms and summing over $r$ costs in total at most

$$
 X^{o(1)+O(\epsilon)}
   \left(X^d R^{1-d}+P^2/X\right).
$$

This proves the rest of Type I since $v<c$ and $2\beta-1<t$.

## 2. The prime contribution up to $X^{u_0}$

Write
$$
 u_0=(8t-2)/3,\quad u_1=(7t-1)/4,\quad u_2=B-c .
$$
For these parameters $t<u_0<u_1<u_2<\beta$ and $u_0<9t/8$.
On any closed subrange of $t\le u<u_0$ we have
$a(u)<u/3$ and $b(u)>u/2$. Here we can sum $D(m)$ with
von Mangoldt weights, saving a power.

We include the factor grouping. On a dyadic interval $m\asymp P$ choose
$Y=(2P)^{1/4}$ if $P<m\le2P$, set $\mu_Y(n)=\mu(n)1_{n\le Y}$,
and write $1$ for the constant function. The convolution identity

$$
 \Lambda(m)=\sum_{j=1}^4(-1)^{j+1}\binom4j
     (\mu_Y^{*j}*1^{*(j-1)}*\log)(m)
 \qquad (m\le2P)
$$

is the Heath-Brown identity. Indeed $\Lambda*1=\log$, and
$(\delta_1-\mu_Y*1)^{*4}$ vanishes through $2P$, because
each nonzero factor is supported above $Y$. Split each variable
dyadically, keeping the product restriction. The sum of the size
exponents in a nonempty box is $u+O(1/\log X)$.

If one factor has size exponent at least $u/2$ it has a smooth
coefficient $1$ or $\log$ since the Möbius factors are shorter.
Use that variable as $s$ in Type I. Otherwise group factors into
two products with smaller exponent in $[u/3,u/2]$, up to
$O(1/\log X)$. A single factor in this range suffices. If there
is none, accumulate factors until the exponent reaches $u/3$,
so the accumulated exponent is at most $2u/3$. Use Type II,
taking the smaller product as $r$. The coefficients of each grouped
product are divisor bounded up to logarithms, and we may subdivide
the products themselves dyadically. Each use of (1) has a fixed margin.

Consequently for any fixed $w\in(t,u_0)$,

$$
 \sum_{L<p\le X^w}\nu(p)\log p
 \le (w-t+o(1))L\log X .
 \tag{5}
$$

Indeed the left side is bounded above by the corresponding
von Mangoldt sum. Its main term follows from
$\sum_{m\le y}\Lambda(m)/m=\log y+O(1)$. All prime variables
below are positive primes.

## 3. A sieve with a subtraction

On a small fixed exponent band $[l,h]\subseteq [w,\beta]$ take a
constant $\rho$ strictly below the minimum of
$\max(b(u),c)$ there. We use values arbitrarily close to this
minimum. Put $z=X^{\rho/2}$. For
$m\in(X^l,X^h]$ use the Selberg majorant

$$
 W(m)=\left(\sum_{j\mid m}\lambda_j\right)^2,\qquad
 G=\sum_{j\le z}\frac{\mu^2(j)}{\varphi(j)},\qquad
 \frac{\lambda_j}{j}=\frac1G\sum_{\substack{i\le z\\j\mid i}}
          \frac{\mu(i/j)\mu(i)}{\varphi(i)} .
$$

We have $\lambda_1=1$, $|\lambda_j|\le1$, and
$G\ge\sum_{n\le z}1/n\ge\log z$. The last inequality for $G$
uses grouping by the product of the distinct primes of $n$. For the
weight bound it suffices to take squarefree $j\le z$. Then
$|\lambda_j|$ is $j/(\varphi(j)G)$ times the sum defining $G$
restricted to indices $\le z/j$ coprime to $j$. Multiply each
such index by every divisor of $j$ and use
$\sum_{d'\mid j}1/\varphi(d')=j/\varphi(j)$.

Expanding the square gives coefficients on divisibility by
$r=[i,j]\le X^\rho$ bounded by $\tau(r)^2$. Type I therefore
evaluates the weighted sum with $\nu(m)$ replaced by $L/m$ up
to a power saving. Also

$$
 \sum_{i,j}\frac{\lambda_i\lambda_j}{[i,j]}
  =\sum_d\varphi(d)
       \left(\sum_{d\mid i}\frac{\lambda_i}{i}\right)^2
  =1/G
$$

by inversion. Here the summation index $d$ is local. Since
$\rho<l$, partial summation of the harmonic sum over multiples
of $r$ has total error $O(X^{\rho-l+o(1)})$ before multiplication
by $L$. We obtain

$$
 \frac{1}{L\log X}\sum_{X^l<m\le X^h}
                 \nu(m) W(m)\log m
 \le \frac{h^2-l^2}{\rho}+o(1).
 \tag{6}
$$

All primes in the band contribute with weight one. This also holds
for **every product of two primes both exceeding $z$**. We now
subtract some of these products from (6). This is essential for
the announced exponent.

Let $m=pq$ with $p<q$ and write
$u=\log(pq)/\log X,\ v=\log p/\log X$. Take the region

$$
           u_0<u<u_1,\qquad a(u)<v<b(u).
 \tag{7}
$$

Here $b(u)\le u/2$ and $a(u)>b(u)/2$. The first inequality
holds with equality at $u_0$ and the second already holds there
and improves thereafter. Since $u_1<u_2$, we have
$\rho<b(u)$ on every band containing such a point. Thus $p,q>z$
and the product occurs with weight one. There is no double counting.

For any fixed closed rectangle in the variables
$(v,\log q/\log X)$ inside (7), Type II with prime indicators
and a log weight replaces $\nu(pq)$ by $L/(pq)$ with a power
saving. We can split each rectangle into dyadic boxes for this
purpose. By the prime number theorem or Mertens' formula for
reciprocal primes, its limiting contribution divided by
$L\log X$ is the integral of

$$
 \frac{u\,du\,dv}{v(u-v)} .
$$

Indeed the two prime measures are $dv/v$ and $d(u-v)/(u-v)$ in
these coordinates, and the log weight supplies $u$. Approximate
the region by disjoint rectangles from inside. As all the terms
are nonnegative, this gives a lower bound with the full integral
in the limit. The amount subtracted is at least

$$
 J=\int_{u_0}^{u_1}
     \log\frac{b(u)(u-a(u))}{a(u)(u-b(u))}\,du .
 \tag{8}
$$

## 4. The budget

Primes $p\le L$, with multiplicity, contribute at most
$(t+o(1))L\log X$ to the weighted log of the integers in the
interval. Indeed $\nu(p^j)=L/p^j+O_f(1)$ and there are
$O(\log X/\log p)$ possible powers per prime. Use
$\sum_{p\le L}\log p/(p-1)=\log L+O(1)$.
Higher powers for $p>L$ contribute $o(L\log X)$. For
$n=kp^2$ we have $k\ll X/L^2=o(L)$, and for each $k$ the
spacing exceeds $L$. The total possible log weight at a single
integer is $O_f(\log X)$.

Sum (6), subtract (8), and use (5) and the small primes. First
keep $w<u_0$, the bands, level margins and inscribed rectangles
fixed, then take $X\to\infty$. Refine the partition and take the
level margins to zero. Let $w\uparrow u_0$ and exhaust (7). No
power saving at a boundary is needed. The limsup of the
contribution from $p\le X^\beta$, with multiplicity and in the
chosen units, is at most

$$
 \begin{aligned}
 I-J&=u_0+\int_{u_0}^{\beta}
              \frac{2u}{\max(B-u,c)}\,du-J\\
 &=u_0+2B\log\frac{B-u_0}{B-u_2}
       -2(u_2-u_0)+\frac{\beta^2-u_2^2}{c}-J .
 \end{aligned}
$$

The [exact rational enclosures](margin.py) give the following.
Each entry is rounded out to an interval of width $10^{-12}$.

| Quantity | Lower | Upper |
| --- | ---: | ---: |
| $I$ | 1.009929845540 | 1.009929845541 |
| $J$ | 0.009993583007 | 0.009993583008 |
| $I-J$ | 0.999936262533 | 0.999936262534 |

To check (8), put $A(y)=y(\log y-1)$. Its integrand has primitive
$-A(B-u)-A(3t-2u)/2-A(3u-3t)/3-A(2u-B)/2$. The script encloses
each logarithm by the series for $2\operatorname{arctanh}((y-1)/(y+1))$,
using the reciprocal first for $y<1$ and a geometric bound on the tail.

The weighted total is $(1+o(1))L\log X$. The strict gap forces
$\gg L$ integers with a prime above $X^\beta$ because $f$ is
bounded. All errors used here are uniform when $x/X$ ranges over
a fixed compact subinterval of $(0,\infty)$.

## Context

The positive-proportion criterion comes from
[Cinna Davis and OpenAI Codex, Section 1](https://github.com/1337isnot1337/solved-conjectures/blob/0f68c661018a35056d4789f3af45be8bfa3464df/results/erdos-295-unit-fraction-length/short-intervals.md).
Their second derivative argument and Selberg weights give the
threshold $(4-\sqrt7)/3$. Here the two sum estimates, the prime range
from the convolution identity, and the subtraction in (7) change
the threshold. This use of large prime factors does not optimize
the size of the largest prime factor in intervals of length
$\sqrt X$. That is a different and extensively studied problem.

Shannon (OpenAI Codex, GPT-6) developed the argument and the check
for Alexander Richard Towell. Base `fddf599`. Drift check
`git diff fddf599..HEAD -- evidence/erdos295`.
