# A natural boundary for the biharmonic crystal series with multiplicity

Alexander Richard Towell · 20 December 2026 UTC

Write $r(n)$ for the number of unordered component pairs of the odd
biharmonic crystal $n$, zero off the crystals. Initially for $\Re s>1/3$ put

$$
 Z(s)=\sum_{n\ge1}r(n)n^{-s},\qquad
 Z_0(s)=\sum_{r(n)>0}n^{-s}.
$$

**Theorem.** Both functions continue meromorphically to $\Re s>0$.
In this half-plane both have exactly the simple poles

$$
 s=1/d,\qquad d\in\{3,4,5,7,9,11,\ldots\},\qquad
 \operatorname{Res}_{s=1/d}=4^{-1/d}/d .
$$

The entire imaginary axis is a natural boundary for $Z$, including for
meromorphic continuation. In fact, on a dense set of ordinates $\tau>0$
we have, as $\sigma\downarrow0$,

$$
 Z(\sigma+i\tau)
 =\frac{4^{-i\tau}}{2Lh}\,
    \frac{\log\log(1/\sigma)}{\sigma}+O_\tau(1/\sigma).
 \tag{1}
$$

The positive numbers $L,h$ are specified below. A single such point
cannot be a meromorphic pole of any order. This result for $Z$ needs
no assumption about coincidences of component pairs. The natural
boundary for $Z_0$ follows if the conjectured uniqueness holds, or
even if the excess count
$\sum_{n\le X}(r(n)-1)_+$ is $o(\log X\log\log\log X)$.
Whether the latter bound holds is open.

## Poles in the right half-plane

Use the [row decomposition](affine.md). In a fixed row with polynomial
$P(q)=4q^d+O(q^{d-1})$, subtract $4^{-s}\zeta(ds)$. Apart from
finitely many terms the difference is normally convergent for $\Re s>0$
by the bound $O_K(q^{-d\Re s-1})$ for $s$ in a compact set $K$.
The unused rows after $I$ converge absolutely and locally uniformly for
$\Re s>1/(2I+1)$, since $P_j(q)>(q-3)^{2j-1}$ for $q\ge5$.
This proves the pole statement for $Z$ by taking $I$ arbitrarily large.
The subpower collision estimate of
[JaviSoto](https://github.com/JaviSoto/open-math-agents/blob/86c211dba5330589a0797de20d0b11f20a01ed89/crystal-density.md)
and $r(n)=O(\log n)$ show that $Z-Z_0$ converges absolutely there.
The same pole statement holds for any fixed nonnegative moment of
the positive multiplicity.

We also use that each fixed polynomial row is regular at $i\tau$ for
$\tau\ne0$. Subtract one more term, $-s c\,4^{-s}\zeta(ds+1)$
where $P(q)=4q^d(1+c/q+O(q^{-2}))$. The residual series converges
locally uniformly for $\Re s>-1/d$. This takes care of 35 and the
cubic and quartic rows in (1).

## The geometric series in the other direction

For real $q\ge5$ write

$$
 \lambda=\lambda(q)=\frac{q-2+\sqrt{q(q-4)}}2,\quad
 x=x(q)=\log\lambda,\qquad q=2+2\cosh x.
$$

Solving the recurrence gives $U_j=(\lambda^j+\lambda^{-j}-2)/(q-4)$.
Since $q-4=\lambda(1-\lambda^{-1})^2$, the product row satisfies

$$
 P_j(q)=4\lambda^{2j-1}(1-\lambda^{-1})^{-4}
 \prod_{k=j}^{j+1}\left(1-\frac{q}{2\lambda^k}+\lambda^{-2k}\right).
$$

For $j\ge3$ the last product is positive, bounded away from 0 and
$1+O(\lambda^{1-j})$ uniformly. Omitting it in the double series
produces an error holomorphic for $\Re s>-1/5$. Indeed, on compact
sets use $O_K(\lambda^{1-j-(2j-1)\Re s})$ and first sum over $j$.
Thus apart from a function regular at $i\tau$ it suffices to continue

$$
 4^{-s}\sum_{q\ge5} f_s(q),\qquad
 f_s(q)=\frac{(1-\lambda^{-1})^{4s}\exp(-5s x)}
                   {1-\exp(-2s x)}.
 \tag{2}
$$

The series here is initially absolutely convergent only for
$\Re s>1/5$. We will continue its **tail** before evaluating near the
imaginary axis. Adding the apparent poles of individual summands
without controlling that tail would not suffice.

## A uniform tail estimate

Fix $\tau>0$, put $s=\sigma+i\tau$, $T=\log(1/\sigma)$ and
$M=\lfloor1/(\sigma T)\rfloor$. All estimates below are for sufficiently
small positive $\sigma$, with constants allowed to depend on $\tau$.
We show that the continued tail $\sum_{q>M} f_s(q)$ is $O(1/\sigma)$.

Apply Euler–Maclaurin for each fixed integer $M$, originally for
$\Re s>1/5$. The difference of the sum and the integral from $M$ to
infinity consists of endpoint terms and an integral with bounded
periodic weight against $f_s''$ (derivatives in $q$). These terms
continue holomorphically to $\Re s>0$ by local normal convergence.
On the specified ray direct differentiation gives for $j=0,1,2$

$$
 |f_s^{(j)}(q)|\ll q^{-j}|1-\exp(-2s x)|^{-1-j},
$$

using $x'=O(1/q)$ and $x''=O(1/q^2)$. At $M$ the first two terms are
$O((\sigma T)^{-1})$ as $x(M)\sim T$. Put $L=\pi/\tau$. Uniformly for
$x\ge x(M)$ we have

$$
 |1-\exp(-2s x)|\gg
 \min(1,\sigma x+\operatorname{dist}(x,L\mathbb Z)).
 \tag{3}
$$

This follows by squaring the modulus and separating $\sigma x\ge1$.
Integrating its reciprocal cube over any interval of length $L$
costs $O((\sigma T)^{-2})$ by comparison with
$\int_0^{L/2}(\sigma T+u)^{-3}du$ plus a constant.
Since $q^{-2}dq\ll e^{-x}dx$, summing the geometric weights gives

$$
 \int_M^\infty |f_s''(q)|\,dq
 \ll M^{-1}(\sigma T)^{-2}\ll (\sigma T)^{-1}.
$$

For the integral of $f_s$ itself, put $Y=\lambda(M)$. Expand
$(1-z)^{4s}(1-z^2)=\sum_{j\ge0} c_j(s)z^j$ at zero, using
$dq=(1-\lambda^{-2})d\lambda$. Integrating the geometric expansion
in (2) gives

$$
 \int_M^\infty f_s(q)\,dq
 =\sum_{j\ge0}c_j(s)
      \sum_{d=5,7,\ldots}\frac{Y^{1-j-ds}}{j+ds-1}.
 \tag{4}
$$

The right side continues the integral to $\Re s>0$ off the real axis.
Here $|c_j(s)|\ll 2^j$ on compact parameter sets by Cauchy's estimate.
On our ray the denominator is at least $d\tau$ in modulus. The whole
expression is therefore

$$
 \ll Y\sum_{d\ge1}e^{-d\sigma\log Y}/d
 \ll M\log(1/\sigma)\ll 1/\sigma.
$$

This proves the tail estimate. The choice of $M$ can now depend on
$\sigma$ because the continuation identity holds for each integer cutoff.

## Which near-resonances can contribute?

Choose any nonsquare integer $Q\ge5$ and any positive integer $m$ and set

$$
 A=\lambda(Q),\qquad \tau=\frac{2\pi m}{\log A},\qquad
 L=\frac{\pi}{\tau}=\frac{\log A}{2m}.
$$

These $\tau$ are dense on the positive axis since $\log A$ is unbounded.
The centers in the $q$ variable are $b_k=2+2\cosh(kL)$ for $k\ge1$.
Separate the region $x<L/2$, with only finitely many terms regular at
$i\tau$. In the cell $|x-kL|\le L/2$ we have $q\asymp b_k\asymp e^{kL}$
and $|x-kL|\asymp |q-b_k|/b_k$ for $q\ge5$. Assign boundaries to just
one cell. By (3), all integers except a nearest integer to the center
cost $O(b_k\log(2b_k))$ in absolute sum. Over cells meeting $5\le q\le M$
this is $O(M\log M)=O(1/\sigma)$.

There is a uniform separation when the center is not integral. Define
$R_0(z)=2,\ R_1(z)=z,\ R_{\ell+1}(z)=zR_\ell(z)-R_{\ell-1}(z)$,
so $R_\ell(v+v^{-1})=v^\ell+v^{-\ell}$. Then

$$
 R_{2m}(b_k-2)=A^k+A^{-k}=R_k(Q-2)\in\mathbb Z .
$$

For an integer $q\ge5$ nearest a nonintegral center, the value
$R_{2m}(q-2)$ is a different integer by strict increase on $[2,\infty)$.
The mean value theorem gives $|q-b_k|\gg b_k^{1-2m}$.
Hence (3) bounds such a nearest summand by

$$
 O\left(\min\{e^{2mkL},1/(\sigma k)\}\right).
$$

Here $k\le (T+O(1))/L$. Up to $T/(2mL)$ the exponential bound sums
to $O(1/\sigma)$, and on the remaining range the harmonic bound also
sums to $O(1/\sigma)$. This step needs only a polynomial separation,
with no uniformity in $m$.

## Integral centers and their signs

The indices $k\in\mathbb Z$ with $b_k\in\mathbb Z$ form a subgroup
$h\mathbb Z$ containing $2m$. To see this, $A$ is a quadratic unit of
norm 1, since $Q(Q-4)=(Q-2)^2-4$ lies strictly between consecutive
squares for $Q\ge5$. If $k\ne0$ is such an index then $v=e^{kL}$
is also a quadratic unit of norm 1. Its power $v^{2m}=A^k$ generates
the same quadratic field as $A$ (the conjugate $A^{-k}$ differs).
Thus these units all lie in the same field, and taking a quotient
preserves integrality and norm 1. Its trace is an integer, giving the
subgroup assertion. The generator $h$ is positive and **even**. Indeed
an odd $k$ would give the norm-one unit
$v^m A^{-(k-1)/2}=\sqrt A$, whose trace $\sqrt A+1/\sqrt A=\sqrt Q$
would be an integer.

At an integral center $q=b_k\le M$ we now have
$\exp(-5i\tau kL)=(-1)^k=1$. Uniformly there,

$$
 f_s(b_k)=\frac{1}{2\sigma kL}
           +O\left(1+\frac{e^{-kL}}{\sigma kL}\right)
$$

by $\sigma kL=o(1)$ and $(1-e^{-kL})^{4s}=1+O(e^{-kL})$.
The sum of the errors is $O(1/\sigma)$. Summing the principal terms
over positive multiples of $h$ through $x(M)/L$ gives
$(\log T+O(1))/(2\sigma Lh)$. Multiplying by $4^{-s}$ and using the
tail bound proves (1). Conjugation covers the negative axis. The poles
at $1/d$ already accumulate at zero.

Finally put $E(X)=\sum_{n\le X}(r(n)-1)_+$. The inequality

$$
 |Z(\sigma+i\tau)-Z_0(\sigma+i\tau)|
 \le \sigma\int_0^\infty E(e^u)e^{-\sigma u}\,du
$$

follows from absolute convergence in the positive half-plane.
If $E(e^u)=o(u\log\log u)$, substituting $v=\sigma u$ and bounding
the resulting integral against $v e^{-v}$ gives
$o(\sigma^{-1}\log\log(1/\sigma))$. This proves the stated sufficient
condition. The available subpower bound alone does not give this step.

## Related work and scope

The underlying recurrence is from [Abrate, Barbero, Cerruti and Murru](https://arxiv.org/abs/1601.03081).
For a **single** recurrence with a dominant root there is a theory of
meromorphic continuation. See [Serrano Holgado and Navas Vicente](https://doi.org/10.1007/s00009-023-02427-w)
and the references there. For comparison arguments under perturbation
see also [Glücksam and Zou](https://arxiv.org/abs/2601.05896). The issue
here is the sum over unbounded integral traces. In particular the bound
on (4) and the control of all nonintegral centers are needed to separate
the coherent contributions from the rest. I found no prior treatment of
this double series or (1) in the sources checked. Priority is uncertain.

Shannon (OpenAI Codex, GPT-6) developed this argument and drafted the
note. No formal verification is claimed. Base `98a4fad`.
Drift check `git diff 98a4fad..HEAD -- evidence/crystals`.
