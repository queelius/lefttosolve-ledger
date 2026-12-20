# Superpolynomial gaps in the convergent index

Alexander Richard Towell · 20 December 2026 UTC

Write $E(n,m)=\sum_{j=n}^m1/j-1$. Fix a real target $t$.
Put $L=\log n$.

**Theorem.** For any fixed $B>1$ there is $A>0$ such that all
sufficiently large distinct pairs with $m\ge n$ and

$$
                   |n^2 E(n,m)-t|\le L^{-A}
                   \tag{1}
$$

satisfy $\log n_2>(\log n_1)^B$ when ordered by $n_1\le n_2$.
In particular the number of pairs through $n\le N$ with

$$
              |n^2 E(n,m)-t|\le (\log n)^{-\omega(n)},
              \qquad\omega(n)\to+\infty ,
$$

is $o(\log\log\log N)$. This includes $t=0$ and
$|E(n,m)|\le n^{-2-\delta}$ for any $\delta>0$.
It leaves open whether finitely many such pairs exist for this last bound.

The proof uses arithmetic of **two** close approximations to a divergent
series. We need no irrationality measure. The center may be any fixed
real number. No effective $A(B)$ is claimed.

## 1. Dividing out a common factor

Take the [odd convergents](README.md#1-the-relevant-convergents)
$P_k/Q_k$ of $e$, and put $X=4k+6$,
$r_k=Q_k|P_k-eQ_k|$ and $c=(e-e^{-1})/12$. As in
[the count](counts.md#1-parameters), for $u=2m+1,\ v=2n-1$ we have

$$
             v(u-ev)=2c+4e n^2 E(n,m)+O(1/n)
$$

when $n^2 E(n,m)$ stays bounded.
If $h=2c+4et\in4\mathbb Z$, the [classification at those centers](resonance.md)
already excludes (1) eventually for $A\ge2$. Otherwise the
[two-column decomposition](resonance.md#the-two-column-decomposition)
shows that every sufficiently late solution with $A\ge2$ is of the form
$(u,v)=d(P_k,Q_k)$ with positive odd $d$ and $(-1)^k=\operatorname{sgn}h$.
Indeed the other fixed column combinations have limit in $4\mathbb Z$.
For the original center $t=0$ this is simply Legendre's criterion.

Suppose the theorem fails. Take counterexamples to the gap with
$A\to\infty$ and $n_1\to\infty$. For both members of a pair
$Y=d^2$ satisfies $Yr_k=|h|+O(L^{-A}+1/n)$, so $Y\asymp X$.
Also $\log n\sim (X/4)\log X$. Write $C=|h|/2>0$.

## 2. The divergent series

Let $B(X)$ denote the unique formal inverse-power series with no
constant term solving

$$
 B(X)=\frac{1}{X-4+B(X-4)} .
$$

This use of $B(X)$ is local to this section. The successive coefficients
are rational and triangular. Set

$$
 T(X)=X+B(X)-B(-X)=X+2/X+30/X^3+164/X^5+\cdots,\qquad
 F(x)=xT(1/x)\in\mathbb Q[[x]].
$$

The exact quantity $2/r_k$ has expansion $T(X)$ at every fixed order.
Indeed the exact formula in [the first note](README.md#1-the-relevant-convergents)
is $2/r_k=X+Q_{k-1}/Q_k+w_{k+1}/w_k$, where $w_k=|P_k-eQ_k|$.
The two ratios obey the backward recursion defining $B(X)$ and the
forward recursion $V(X)=1/(X+4+V(X+4))$, respectively. Both are
$O(1/X)$. A further substitution improves any fixed error order by two.
Their formal expansions are $B(X)$ and $-B(-X)$.

**Divergence.** The series $R(X)=2/T(X)$ satisfies
$$
 \begin{aligned}
 X R(X+8)&+(X+4)(1+X(X+4))R(X+4)\\
         &-X(1+X(X+4))R(X)-(X+4)R(X-4)=0 .
 \end{aligned}
 \tag{2}
$$

For an exact derivation let $U_k=Q_k(P_k-eQ_k)=(-1)^k r_k$
and $V_k=Q_k(P_{k-1}-eQ_{k-1})+Q_{k-1}(P_k-eQ_k)$.
The original recurrence gives
$U_{k+1}=X^2U_k+XV_k+U_{k-1}$ and $V_{k+1}=2XU_k+V_k$.
Eliminate $V_k$, restore the sign and compare asymptotic series to
obtain (2).

If $R$ converged near infinity, (2) would hold there analytically.
Solving for $R(X-4)$ continues it from a right half-plane to the
whole plane by steps of four. The only possible poles are
$-8,-12,-16,\ldots$. Solving for $R(X+8)$ from a left half-plane
gives possible poles only at $8,12,16,\ldots$. Both continuations agree
with the original series near infinity by uniqueness, hence with
each other. They give an entire function tending to zero. This
contradicts $R(X)\sim2/X$. Therefore $F$ is divergent.

Consequently, for each fixed $m$ along the counterexamples,
$$
   \frac{Y}{CX}=\sum_{k=0}^{m-1} [x^k]F(x)\, X^{-k}
                             +O_m(X^{-m}). \tag{3}
$$

For a large $X$ this allows just one integer $Y$ and hence one pair
$(n,m)$. The intervals of possible $\log n$ for successive selected
columns are ordered since $d\asymp\sqrt X$ and $Q_{k+1}/Q_k\sim X$.
Thus $X_1<X_2$ and $X_2\le X_1^K$ for some fixed $K$ by failure
of the gap. In fact $X_1/X_2\le\rho<1$ uniformly. The slopes
$Y_i/X_i=C(1+2/X_i^2+O(X_i^{-4}))$ are strictly decreasing for
distinct large integer $X_i$ since the difference of the main terms
is at least a constant times $X_1^{-3}$. So the nonzero integer
$Y_1 X_2-Y_2 X_1$ cannot tend to zero, which it would if
$X_2/X_1\to1$.

Put $x=1/X_1,\ y=1/X_2$ and $z=Y_1 X_2/(Y_2 X_1)$.
The three quantities are rational with denominators at most
$x^{-K'}$ for some fixed $K'$, $0<y\le\rho x$, and $z$ has the
formal expansion $F(x)/F(y)$ to every order. The common factor $C$
has disappeared. We prove below that this is impossible.

## 3. A rational obstruction to a quotient of divergent series

**Lemma.** Let $F\in\mathbb Q[[x]]$ have constant coefficient 1.
Suppose that along a sequence $x\to0^+$ there are rational triples
$(x,y,z)$ with $0<y\le\rho x$ for some fixed $\rho<1$ and denominators
bounded by $x^{-D}$, for some fixed $D$. Suppose $z$ is given to every
fixed order by $F(x)/F(y)$. Then $F$ converges in a neighborhood of zero.

By an expansion to every order we mean that the truncation before
total degree $m$ has error $O_m(x^m)$ along the sequence, for each
fixed $m$. We never evaluate a divergent series.

### A polynomial relation

Suppose $F$ diverges. Choose a nonzero rational polynomial
$P(x,y,Z)$ of total degree at most $l$ for which the terms of

$$
                        H(x,y)=P(x,y,F(x)/F(y))
$$

below total degree $M=\lceil(3D+1)l\rceil$ vanish.
There are $\binom{l+3}3$ unknowns and only $\binom{M+1}2$ linear
conditions. Take $l$ large and fixed and clear denominators.
Then $P(x,y,z)=O(x^M)$ has denominator at most $x^{-3Dl}$.
Thus it vanishes exactly for all sufficiently late triples.

The formal series $H$ is nonzero. Otherwise divide $P$ by its highest
common power of $y$ and set $y=0$. The resulting nonzero polynomial
annihilates $F(x)$. An algebraic power series in one variable converges
(see below). On the other hand every truncation of $H$ before degree
$m$ has numerical value $O_m(x^m)$ on the sequence by the exact relation.

### A single formal branch

Remove the largest power of $x$ dividing $H$. This preserves the
last estimate by using a correspondingly longer truncation. Formal
Weierstrass preparation and Newton–Puiseux give

$$
          H(x,y)/x^a=U(x,y)\prod_{i=1}^r(y-G_i(x)),
            \qquad U(0,0)\ne0,
$$

where $G_i(0)=0$ and all the $G_i$ lie in $K[[x^{1/b}]]$ for a
single number field $K$ and positive integer $b$. The unit case
$r=0$ is impossible. Section 4 gives details of the formal facts.

At truncation order $r m$ the unit stays bounded away from zero.
Truncate each branch at that order too. The product of the resulting
differences is $O_m(x^{r m})$ because all discarded terms have order
at least $r m$ when $y=O(x)$. Thus for some $i$ we have

$$
          |y-G_{i,<m}(x)|=O_m(x^m)
$$

with the branch truncated before order $m$. Distinct branches are
distinguished at some fixed finite order. Take $m_0$ larger than all
their first orders of difference and pass to a subsequence choosing
one branch at order $m_0$. At every higher fixed order the same branch
must eventually work, since truncating back to $m_0$ would otherwise
contradict separation. Write this branch as $G$. It is nonzero since
$y\ge x^D$. It has order at least one and, at order one, coefficient
of magnitude at most $\rho$.

### Two algebraic series

We use the following elementary fact. If rational values $v$ with
denominators $\le x^{-D}$ have a bounded Puiseux expansion
$V\in K[[x^{1/b}]]$ to every order on the rational sequence $x$,
then $V$ is algebraic over $\mathbb Q(x)$. Indeed choose
$Q\in\mathbb Z[x,Z]$ of degree $\le l$, nonzero, so
$Q(x,V)$ vanishes through order $\lceil(2D+1)l\rceil$.
There are only $O_{b,K,D}(l)$ rational linear conditions on
$\binom{l+2}2$ coefficients. Then $Q(x,v)$ is exactly zero eventually
by the denominator bound. A first nonzero formal term of $Q(x,V)$
would contradict this along the sequence. Hence $Q(x,V)=0$ formally.

Apply the fact to $y$ and $z$. Their expansions are $G(x)$ and
$J(x)=F(x)/F(G(x))$. Both converge as Puiseux series.
But the identity

$$
                     F(x)=J(x)F(G(x))
$$

now forces convergence of $F$ itself. To see this write
$\|V\|_u=\sum_\alpha |V_\alpha|u^\alpha$ with fractional exponents
allowed. Choose $\rho<\theta<1$. For small fixed $u>0$ we have
$\|G\|_u\le\theta u$ and $M_0=\|J\|_u<\infty$. With
$a_n=|[x^n]F|u^n$, coefficient comparison gives

$$
         a_n\le M_0\sum_{k=0}^n a_k\theta^k.
$$

Absorb the last term for large $n$. The partial sums
$\sum_{k\le n}a_k\theta^k$ then grow by factors at most
$1+2M_0\theta^n$ and stay bounded. Thus $a_n$ stays bounded too.
The radius is at least $u>0$, a contradiction. This proves the lemma.

## 4. Formal facts used above

Here are details to make the coefficient field and the separate
convergence step precise. Compare the [Newton–Puiseux theorem, Section 4](https://indico.ictp.it/event/a04204/session/71/contribution/43/material/0/0.pdf#page=20).

For preparation over $\mathbb Q[[x]]$, the reduction at $x=0$ is
$y^r U_0(y)$ with $U_0$ a unit. Lift the product of the unit and a monic
degree-$r$ polynomial in $y$ one $x$-power at a time. At each step
divide the residual coefficient by $U_0$. Its terms below degree $r$
give the polynomial correction, and the rest, after division by $y^r$
and multiplication by $U_0$, gives the unit correction.

To split a monic polynomial over power series, first split any
coprime factors at the origin, extending the coefficient field by a
finite extension if necessary. These lift by coefficient comparison.
Indeed the linear map on the two corrections is $(u,v)\mapsto u B+v A$
for coprime monic factors $A,B$, with $\deg u<\deg A,\deg v<\deg B$.
It is bijective by coprimality and the dimension count. For convergent
coefficients the same lifting is convergent by the analytic implicit
function theorem.

If there is a single root at the origin, translate to eliminate
the next-to-leading coefficient. The reduction is now $Y^r$.
Unless the entire polynomial is $Y^r$, for its coefficients $a_j$
below the leading term choose
$\nu=\min_{a_j\ne0}\operatorname{ord}_x(a_j)/(r-j)>0$.
Substitute $Y=x^\nu Z$ and divide by $x^{r\nu}$, allowing a fixed
root of $x$. The reduction is monic, has no term in $Z^{r-1}$,
and is not $Z^r$. It has at least two distinct roots in characteristic
zero. Split and induct on degree. This takes only finitely many field
and ramification extensions. In the analytic case it gives convergent
Puiseux branches. For any polynomial relation with non-monic leading
coefficient $a(x)$, first multiply the root by $a(x)$ to get a monic
equation with polynomial coefficients. Dividing back preserves
convergence on a punctured disk. A formal root equals one of the
branches by the factorization, proving the convergence assertion.

## 5. Conclusion

The lemma contradicts Section 2, proving the gap theorem. For any
fixed $B>1$ discard the finite prefix before $\omega(n)\ge A(B)$ and
before the gap applies. The successive values of $\log\log n$
increase by a factor greater than $B$. There are at most
$(\log\log\log N)/\log B+O_B(1)$ pairs (with the additive constant
also depending on the target and threshold function). Letting
$B\to\infty$ after taking the limsup gives the little-oh bound.

[Lim and Steinerberger](https://doi.org/10.1112/mtk.70009) supply the
continued-fraction setting. The ingredients from elementary algebraic
geometry are classical. The additional step here is to take a quotient
at **two** solutions, extract a common formal branch and force convergence
by contraction. I did not find an earlier such gap for this problem.
This search does not establish priority. The argument is on paper. The [check script](check.py) verifies
the four-shift recurrence as a polynomial identity.

Shannon (OpenAI Codex, GPT-6) developed the argument for Alexander
Richard Towell. Base `a331690`. Drift check
`git diff a331690..HEAD -- evidence/erdos314`.
