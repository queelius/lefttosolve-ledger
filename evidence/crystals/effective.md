# Effective upper bounds for close pairs of biharmonic crystals

Alexander Richard Towell · 20 December 2026 UTC

Let $A(X,W)$ count ordered pairs of **distinct unordered component
pairs** with products $n,m\le X$ and $|n-m|\le W$. This includes
different representations of the same product. For $X>1$ and integral
$W\ge0$ write

$$
 L=\log X,\qquad H=1+\log(1+W),\qquad B=\log(L/H).
$$

All logarithms are natural. In the range $B\to\infty$, which allows
**every subpower window** $W=X^{o(1)}$, there are effective estimates

$$
 \log(1+A(X,W))\ \le\
 \begin{cases}
  (\log 2+o(1))\,L/B &\text{using Yu, Yuan and Zhou (2026)},\\
  (\sqrt{\log 3}+o(1))\,L/\sqrt{\log B}&\text{using Rémond (2011)} .
 \end{cases}
 \tag{1}
$$

Using Rémond (2010), if $B'=\log(L/(H\log(2+H)))\to\infty$, one also has

$$
 \log(1+A(X,W))\le ((\log 5)^{1/4}+o(1))\,L/(B')^{1/4}.
 \tag{2}
$$

For example $W=0$ gives $B=\log\log X$. These are bounds on the
**number** of exceptions. No upper bound for their last location,
or positive example of a collision, follows. The constants implicit in
the estimates can be calculated. They are far too big to improve the
[finite search](README.md) in its actual range.

## Prior work and method

[Abrate, Barbero, Cerruti and Murru](https://arxiv.org/abs/1601.03081)
gave the classification and asked about uniqueness.
[JaviSoto](https://github.com/JaviSoto/open-math-agents/blob/86c211dba5330589a0797de20d0b11f20a01ed89/crystal-density.md)
proved the ineffective subpower bound for ambiguous products by
Siegel's theorem. We use his real wells and symmetric monodromy,
including the genus calculation, below. The [fixed affine argument](affine.md)
is another way to obtain qualitative finiteness for distinct rows.
The new steps here are uniform genus bounds for translates, an effective
cutoff, and combining a rank estimate with a rectangular determinant
bound. I found no prior treatment of these rates or growing windows for
crystals in the sources checked. Priority remains uncertain.

The first line of (1) uses [Yu, Yuan and Zhou, Theorem 1.3](https://arxiv.org/pdf/2602.01820#page=4)
as stated in their preprint. We give the alternatives using
[Rémond 2010](https://doi.org/10.1112/plms/pdq005) and
[Rémond 2011, Theorem 1](https://www.numdam.org/item/JTNB_2011__23_1_251_0.pdf#page=2)
so that the effective subpower conclusion is independent of that recent input.

## 1. Fixed rows and the genus

Use [the rows and conventions here](affine.md). There is an isolated
35, a quartic $B_4(t)=(2t(t+1)-1)^2-2$ for $t\ge2$ and a row
$P_i(q)=(2U_i-1)(2U_{i+1}-1)$ of each odd degree $d=2i-1\ge3$
for $q\ge5$. Here $U_0=0,\ U_1=1$ and
$U_{i+1}=(q-2)U_i+2-U_{i-1}$. There are $O(L)$ active rows by
$P_i(q)>(q-3)^d$. Each parameter in a degree $d$ row is positive and
at most $4X^{1/d}$. The polynomials are strictly increasing and strictly
convex in the parameter ranges used. For the odd rows, expand in $q-4$.
The differences satisfy $\Delta_{i+1}=\Delta_i+(q-4)U_i+2$, so both
$U_i$ and all differences have nonnegative coefficients. The quartic
is immediate by differentiation.

On one row a nonzero integral difference $h$ allows at most $|h|$
ordered pairs. The positive parameter gap divides $|h|$ and strict
convexity gives at most one solution per gap for a specified sign.
Zero gives none after the diagonal is omitted. Pairs involving 35
contribute $O((W+1)L)$. We now consider two **different** rows $F,G$
of degrees $d,e$ and any integer $h$. Write $G_h=G+h$.

**Lemma.** The plane curve $F(x)=G_h(y)$ is geometrically irreducible.
Its smooth projective model has genus

$$
 2\le g\le (d-1)(e-1)/2.
 \tag{3}
$$

Here are details to check the shifts and the smallest degrees.
Write $d=2j+1$ for an odd row. For $q=4\cos^2\phi$ with
$0<\phi<\pi/2$ put $c=\cos\phi$. The sine formula
$U_i=\sin^2(i\phi)/\sin^2\phi$ follows from the recurrence. Multiplying
the two components as in JaviSoto gives

$$
 P_{j+1}(q)=
 \left(\frac{c^3-\cos((2j+3)\phi)}{1-c^2}\right)^2-1-q/4 .
$$

At the nodes $\phi=k\pi/(2j+3)$, $1\le k\le j+1$, the numerator
alternates in sign and the product is positive ($c^2/(1\pm c)^2$).
Between successive nodes the numerator vanishes, so the product takes
a value below $-1$. Together with $P_{j+1}(0)=-1$ this locates
$2j+1$ distinct roots. Hence all $2j$ critical points are simple.
There are $j$ negative minima and $j$ positive maxima. The minima
are distinct. For two wells in increasing $q$ order, at the minimum
$q_1$ in the first well the value is at least $-1-q_1/4$. At a zero
of the numerator in the second it is $-1-q_2/4$ with $q_2>q_1$.

These $j$ single-transposition branch values imply symmetric geometric
monodromy. Indeed, in a polynomial decomposition with inner degree
$b>1$ and outer degree $>1$ none of these values can arise from outer
ramification. Every preimage of a ramified outer point would then ramify,
and a unique preimage would have index at least $2b$. Thus $b-1\ge j$,
impossible since $b\le(2j+1)/3$. Lüroth's theorem and the unique pole
at infinity give primitivity, and the graph of conjugates of one
transposition is connected by primitivity. Its edge transpositions
generate the symmetric group.

Translation of values preserves that group. For two different odd
degrees $d<e$ the joint monodromy projects onto both symmetric groups.
The kernel of the first projection acts transitively on the second set
of sheets. Indeed it gives a normal subgroup of $S_e$ other than the
trivial subgroup by the two group orders, and $e\ge5$. Thus the joint
action is transitive. For an odd row and the quartic this follows already
from coprimality of the degrees, by the cycle at infinity. This proves
geometric irreducibility.

If $u_v,w_v$ count critical points over the finite value $v$ for
$F,G_h$, all simple, Riemann–Hurwitz gives

$$
 2g=(d-1)(e-1)-\gcd(d,e)+1-2\sum_v u_vw_v.
 \tag{4}
$$

Indeed the finite branch contribution is $e u_v+d w_v-2u_vw_v$ by
counting cycles of simultaneous transpositions, and the permutation at
infinity has $\gcd(d,e)$ cycles. The upper bound in (3) follows.

For odd degrees $2j+1<2k+1$, a multiplicity list consists of $j$
unit entries and a partition of another $j$, in any order. Combining
the partition at a single largest entry on the other side can only
increase a scalar product. Equivalently the sorted list is majorized by
$(j,1,\ldots,1,0,\ldots)$ with $j$ ones. By rearrangement and partial
summation, $\sum u_v w_v\le jk+j$ even after any shift. Thus
$2g\ge2j(k-1)-\gcd(d,e)+1$. For $j\ge2$ this is at least $2j(k-2)\ge4$.
For $j=1,k\ge4$ it is at least $2(k-2)\ge4$, and for $j=1,k=3$ it is 4.

The quartic has critical multiplicities 2 and 1 at $-2,1/4$ respectively.
With an odd row the scalar product is at most $2j+1$, so
$2g\ge2j-2\ge4$ for $j\ge3$. All remaining pairs are among degrees
3, 4 and 5. In these cases the three sets of critical values have
different algebraic degrees even after rational translation. Indeed
the primitive critical-value polynomials of the cubic and quintic,
obtained by eliminating $x$ from $P(x)=z,\ P'(x)=0$, are

$$
 27z^2+34z-2,\qquad
 3125z^4+7874z^3+3855z^2-1252z+74.
$$

The quadratic is irreducible modulo 5. Modulo 7 the monic quartic is
$z^4+2z^3-3z^2-2z-1$. The remainder of $z^{49}-z$ is
$-3z^3-2z^2-z$ and the gcd is 1, excluding factors of degree 1 or 2.
Thus the scalar product is zero in the remaining cases, proving (3).

## 2. Bounds from the equation alone

By (3) and Faltings's theorem the number of rational points is finite.
Singular affine points cause no difficulty. There are finitely many,
and a smooth rational point lifts to a rational point on the normalization.
On the search ranges all points are smooth. Let $D=\max(d,e)$.
The log of a common coefficient bound $M\ge3$ for the equation is
$O(D+H)$. For example $\|U_i\|_1\le 6^i$ follows by induction in the
coefficient norm. Rémond's 2010 result gives an upper bound for the
**logarithm** of the count plus one of

$$
 O\big(5^{D^4}(D+H)\log(2+D+H)\big).
 \tag{5}
$$

This also follows from the displayed comparison on
[page 252 of his 2011 paper](https://www.numdam.org/item/JTNB_2011__23_1_251_0.pdf#page=3).
His 2011 Theorem 1 instead gives

$$
 O\big(2^{3^{D^2}}(D+H)\big).
 \tag{6}
$$

These estimates suffice for (2) and the second line of (1). We develop
a sharper bound in terms of the **product** of the degrees next.

## 3. Bad primes and a rank estimate

We claim that the Jacobian $J$ of the smooth projective model satisfies,
for some effective absolute $C$,

$$
 r=\operatorname{rank}J(\mathbb Q)
 \ll 2^{2g}(de)^C H .
 \tag{7}
$$

Only the exponential base and the linear dependence on $H$ matter here.

**Bad primes.** We can discard a set $S$ of primes including 2 with

$$
 \sum_{p\in S}\log p\ll (de)^C H
 \tag{8}
$$

so the curve and its Jacobian have good reduction elsewhere. To see this
take the leading coefficients, the degrees, the nonzero discriminants of
the two derivatives, and the leading coefficient and discriminant of the
primitive squarefree part of

$$
 R(z)=\operatorname{Res}_x(F'(x),F(x)-z)
       \operatorname{Res}_y(G_h'(y),G_h(y)-z).
$$

Include the content of $R$ as well as its leading coefficient, and
discard prime divisors of all these nonzero integers. The derivative
discriminants are nonzero by simplicity. The log coefficient norm of
each resultant is polynomial in $d+e$ times $H$ by its Sylvester
determinant, expanding with the coefficient 1-norm. A primitive factor
of an integral polynomial of degree $n$ has log coefficient norm at
most that of the polynomial plus $n\log 2$ by the multiplicativity
of Mahler measure and the elementary symmetric functions of its
roots. Applying the determinant bound again to the discriminants gives
(8).

Here are details of good reduction, to account for the singular plane
equation. Work over the strict henselization at a retained prime.
The critical points extend to disjoint sections by the derivative
tests. Their critical values can coincide on reduction only if already
equal, by the squarefree-part test. Thus the possible finite singularities
of the family are precisely the persistent pairs of critical points
with equal value. Each is an ordinary double point, with two distinct
tangent directions in each fiber, because 2 and both second derivatives
are units. Blow up each such section. In coordinates centered there the
equation has the form $u^2 A(u)=v^2 B(v)$ with both constant terms
units. Substituting $v=uw$ and cancelling $u^2$ gives simple roots in
$w$ on the exceptional divisor. This resolves the node over the base.

In $\mathbb P^1\times\mathbb P^1$ there is only the point
$(\infty,\infty)$ left to consider. In reciprocal coordinates its
equation is of the form $u^d A(u,v)=v^e B(u,v)$ with unit factors
near the origin. For $d>e$ substitute $v=uw$ and cancel $u^e$. The
new exponents are $d-e,e$, and only the origin of this chart can still
be singular over the original section. For $e>d$ interchange coordinates.
Equal exponents give simple roots on the exceptional divisor since the
common exponent divides the original degrees and is a unit. Exponent
1 already gives smoothness. This is the Euclidean algorithm. Each
blowup is along a section or a union of conjugate sections, so the
construction descends (the finite centers form a finite étale
subscheme). The strict transforms give a proper smooth model. Its
relative degree-zero Picard variety gives good reduction of $J$.

**Kummer estimate.** We give the detail that keeps the dimension
cost to $2^{2g}$ times a polynomial. This uses the classical descent
approach to rank bounds, as in [Ooe and Top](https://doi.org/10.1016/0022-4049(89)90041-8).
Let $V=J[2](\overline{\mathbb Q})$, of dimension $2g$ over
$\mathbb F_2$, and let $\Gamma$ be the Galois group of the maximal
extension of $\mathbb Q$ unramified at finite primes outside $S$.
Both $V$ and the Kummer classes of rational points are unramified
there. At a good odd prime, properness extends the point to a section
and its halves form a finite étale scheme under multiplication by 2.
The Kummer injection gives $r\le\dim H^1(\Gamma,V)$.

Embed $V$ by evaluation into the permutation module
$M=\operatorname{Map}(V^*\setminus\{0\},\mathbb F_2)$. The kernel of
$H^1(\Gamma,V)\to H^1(\Gamma,M)$ has dimension at most
$\dim(M/V)<2^{2g}$ by the long exact sequence. For each orbit take the
field $K_i$ fixed by one stabilizer, of degree $n_i$. Thus
$\sum_i n_i=2^{2g}-1$. By Shapiro's lemma each orbit contributes to
$H^1(\Gamma,M)$ a space of quadratic characters of $K_i$ unramified
outside the primes above $S$. In particular one uses the fields of
individual covectors and need never pass to the full splitting field.

For any such $K$ of degree $n$ the space of these characters has dimension
at most

$$
 n+n|S|+\log_2|\mathrm{Cl}(K)|.
$$

Indeed by Kummer theory the representative squareclass has even
valuation away from $S$. The kernel of taking the half-divisor
class in the localized class group modulo principal divisors comes
from the $S$-units modulo squares, of dimension at most $n+n|S|$.
The image is in the 2-torsion of a quotient of the ordinary class
group. By Minkowski every ideal class contains an integral ideal
of norm at most $2^n\sqrt{|\Delta_K|}$. Counting these ideals by
$\zeta_K(2)\le\zeta(2)^n$ gives $\log|\mathrm{Cl}(K)|\ll n+\log|\Delta_K|$.
The elementary local different bound
$v_{\mathfrak p}(\mathfrak D)\le e_{\mathfrak p}-1+e_{\mathfrak p}v_p(e_{\mathfrak p})$ gives

$$
 \log|\Delta_K|\le n\sum_{p\in S}(\log p+\log n).
$$

For the local bound one can first pass to the maximal unramified
subfield, then differentiate an Eisenstein polynomial of a uniformizer.
The derivative terms have distinct valuations modulo the ramification
index, and the leading term gives the stated bound. Since
$\log n\le2g\log2$, (8), (3) and the sum of the orbit degrees prove (7).

**Rational points.** [Yu, Yuan and Zhou, Theorem 1.3](https://arxiv.org/pdf/2602.01820#page=4)
give, in particular, the upper bound
$10^{13}g^8(1+3\log(g)/g)^r$ for rational points on the smooth
projective curve. It follows from (7) and $2g\le(d-1)(e-1)$ that the
logarithm of one plus our number of solutions on these two rows for
one $h$ is at most

$$
 C_1\,2^{de}(de)^{C_2} H
 \tag{9}
$$

for effective absolute constants $C_1,C_2$.

## 4. A rectangular determinant estimate

We need the complementary bound

$$
 \#\{(x,y): F(x)=G_h(y),\ F(x),G(y)\le X\}
  \ll L^{C_3} X^{1/(de)}
 \tag{10}
$$

in the integer parameter ranges of the two different rows, with
an effective absolute $C_3$. Here is the short argument using the
[Heath-Brown determinant method](https://annals.math.princeton.edu/2002/155-2/p06).
Use only $X$ sufficiently large. Because $d,e\ll L$ and the parameters
are at most $4X^{1/d},4X^{1/e}$, the nonzero integer $F'(x)$ has log
absolute value $O(L)$ by the coefficient estimate above. Choose
$O(L)$ distinct primes larger than $C_4 X^{1/(de)}$, enough that every
point has $F'(x)$ invertible modulo at least one of them. All can be
taken $\ll L^{C_5} X^{1/(de)}$ by the elementary Chebyshev bounds for
primes (for instance take an upper endpoint $L^3$ times the lower one).
The constant $C_4$ will be fixed below.

For one prime, one residue pair, and only points with this derivative
a unit, put $K=\lceil L\rceil$ and use $s=dK$ monomials

$$
 x^a y^b,\qquad 0\le a<d,\quad 0\le b<K.
$$

Any $s$-row evaluation determinant is divisible by $p^{s(s-1)/2}$.
Indeed at one of the points the equation expresses $x$ as a formal
power series over $\mathbb Z_p$ in the change of $y$ since the derivative
is a unit. The series converges for all those points and gives the
correct root by uniqueness in the residue class. Expanding columns
in powers of the change of $y$, only distinct exponents can contribute,
and each power contributes its exponent to the valuation at least.
Equivalently truncate modulo any required power of $p$ before expansion.

The archimedean absolute value is bounded by

$$
 s!\,(4X^{1/d})^{s(d-1)/2}(4X^{1/e})^{s(K-1)/2}.
$$

Raising this bound to $2/(s(s-1))$ gives at most $C_6 X^{1/(de)}$.
Indeed $((d-1)/d+(K-1)/e)/(dK-1)=1/(de)+O(1/(dK))$ and the factors
from 4 and $s!$ stay bounded. Choose $C_4>C_6$. The determinant must
vanish. This also gives an auxiliary polynomial if fewer than $s$
points are present, by linear algebra. It cannot contain the curve
because its $x$ degree is less than $d$ and the curve is irreducible.
Bézout bounds the number in this residue pair by $D(d+K)$. There are
at most $dp$ such pairs since $F$ retains degree $d$ at odd primes.
Summation over the primes gives (10).

## 5. Choice of cutoff

For the first line of (1), use (9) when
$de\le T=(B-\sqrt B)/\log 2$. The logarithm in (9) is
$O(L e^{-\sqrt B} B^{C_2})=o(L/B)$. For $de>T$, (10) gives a
logarithmic bound $L/T+O(\log L)$. There are $O(L^2)$ ordered row
pairs and $2W+1$ shifts, costing only $O(\log L+H)=o(L/B)$
on the log scale. The same-row and isolated cases in section 1 fit
as well. This proves the first estimate.

For (2) instead use (5) for
$D\le ((B'-\sqrt{B'})/\log 5)^{1/4}$. There the log bound is
$O(L e^{-\sqrt{B'}}(1+B')^C)$ for an absolute $C$. For larger $D$
count parameters in the higher degree row, at most $4X^{1/D}$, each
giving at most one other parameter for a fixed shift. Sum as above.
Finally use (6) with $D\le\sqrt{(\log B-\log 2)/\log 3}$, so
$2^{3^{D^2}}\le2^{B/2}$. This proves the second line of (1).
All estimates are uniform as their indicated log parameter tends to
infinity. In particular, even (6) suffices for an effective subpower
bound with every subpower window.

This is a mathematical argument. Shannon (OpenAI Codex, GPT-6) developed
it and checked the small critical-value calculations. The major external
theorems have not been formalized or independently reproved here.
Base `ae847ab`. Drift check `git diff ae847ab..HEAD -- evidence/crystals`.
