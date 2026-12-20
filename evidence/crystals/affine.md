# Fixed gaps and rational affine relations between biharmonic crystals

Alexander Richard Towell · 20 December 2026 UTC

Fix $a\in\mathbb Q_{>0}$ and $b\in\mathbb Q$. How often can two
biharmonic crystal products satisfy $n=am+b$? Count ordered pairs of
representations and omit the identical representation when $(a,b)=(1,0)$.
A representation is an unordered pair of components, each greater than 1.

**Theorem.** For every $\epsilon>0$ the number with $n,m\le X$ is
$O_{a,b,\epsilon}(X^\epsilon)$. For any **fixed finite collection** of the
rows defined below, only finitely many such pairs occur, with exactly one
possible source of infinite families. Both products must be on the quartic
row, $a=c^2$ for a positive rational $c\ne1$ that is not a rational square,
and $b=2(a-1)$. The remaining test is a generalized Pell equation with
congruences. If soluble it gives $C_c\log X+O_c(1)$ ordered pairs on
that row, for an effectively computable $C_c>0$.

In particular this treats every fixed nonzero difference. For a contrasting
example there are infinitely many pairs with $n+2=169(m+2)$, starting
with $(20447,119)$ as one seed. The argument gives no uniform last
intersection and leaves the [component uniqueness conjecture](https://arxiv.org/pdf/1601.03081#page=14)
open.

## What was already known

[Abrate, Barbero, Cerruti and Murru, section 3](https://arxiv.org/pdf/1601.03081#page=9)
give the recurrence classification. [JaviSoto, *Almost every biharmonic
crystal has unique components*](https://github.com/JaviSoto/open-math-agents/blob/86c211dba5330589a0797de20d0b11f20a01ed89/crystal-density.md)
already proved the subpower bound for **ambiguous products** by studying
critical values, monodromy and integral points. His row estimates also imply
the counting expansion below. On the [problem board](https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique),
notes 1623697 and 1623765 by magnusbjorklof give an effective method when
two odd degrees share a factor and five explicit disjointness results.
Here we give a short alternative proof of the fixed-row finiteness using
classical criteria on the top two coefficients, and extend the analysis to
all rational affine relations of positive slope. I found no treatment of this
classification in the crystal sources checked. Priority is uncertain.

## Rows without repeated representations

For odd $n=uv$ with $1<u\le v$ the crystal condition is
$(u+1)(v+1)\mid(u+v)^2$. Indeed $uv+1=(u+1)(v+1)-(u+v)$
and the denominator factor $(u+1)(v+1)$ is even. Write
$x=(u+1)/2,\ y=(v+1)/2$, so $(x+y-1)^2=qxy$.
Replacing $y$ by $(x-1)^2/y=(q-2)x+2-y$ gives a positive integer strictly
smaller than $x$ while $1<x\le y$. After swapping and repeating we reach
$(1,q)$. Reversing gives consecutive terms of

$$
 U_0=0,\qquad U_1=1,\qquad U_{i+1}=(q-2)U_i+2-U_{i-1}.
$$

For $q=1,2,3$, direct iteration up to the first non-increase gives only
$(u,v)=(5,7)$. No later index can be needed since the reverse of strict
descent increases the smaller coordinate. For $q\ge4$ the positive
differences obey $\Delta_{i+1}=\Delta_i+(q-4)U_i+2$ with
$\Delta_i=U_i-U_{i-1}$. This also proves strict increase of each $U_i$
in $q$ for $i\ge2$. The quotient and the index are uniquely determined by
the sorted pair. Thus use one isolated entry 35, one quartic row
($q=4,\ U_i=i^2$) and the odd-degree rows

$$
 B(t)=(2t(t+1)-1)^2-2,\quad t\ge2,\qquad
 P_i(q)=(2U_i-1)(2U_{i+1}-1),\quad i\ge2,\quad q\ge5.
$$

In particular 119 occurs only as $B(2)$ in this convention. Each row
is strictly increasing. The [earlier search](README.md) included $q=4$
also in its cubic target table, where this duplicate was harmless.

## The two leading coefficients

Put $d=2i-1$. The cubic is $P_2=4q^3-10q^2+6q-1$. For $i\ge3$
induction from $U_2=q,\ U_3=(q-1)^2$ gives

$$
 U_i=q^{i-1}-2(i-2)q^{i-2}+\cdots,\qquad
 P_i=4q^d-8(d-2)q^{d-1}+\cdots.
$$

In both cases the second coefficient is coprime to the degree.
Consequently [Dujella and Gusić, Corollaries 1 and 3(i)](https://web.math.pmf.unizg.hr/~duje/pdf/gusicd2a.pdf#page=3)
give indecomposability over $\mathbb Q$ and, in degree at least 5, exclude
linear transformations on either side of any Dickson polynomial. This
includes pure powers (also immediate from the leading coefficients as
in [their section 5](https://web.math.pmf.unizg.hr/~duje/pdf/gusicd2a.pdf#page=9)).
The cubic derivative has discriminant 112 and thus two irrational roots,
excluding a pure power. These properties persist after scaling and
translation of the **value**. For unscaled distinct odd rows with any
integer shift one can directly invoke [Theorem 7(a)](https://doi.org/10.1093/qmath/hai007).

For the general assertion use the necessary direction of
[Bilu and Tichy, Theorem 1.1 and the five standard pairs](https://matwbn.icm.edu.pl/ksiazki/aa/aa95/aa9534.pdf#page=2),
also stated as [Theorem 1 here](https://web.math.pmf.unizg.hr/~duje/pdf/gusicd2a.pdf#page=2).
Infinitely many integer solutions to $F(x)=G(y)$ force a common polynomial
on the outside and a standard pair on the inside up to rational affine
input changes. Take $F$ to be the first row polynomial and $G$ the
second scaled by $a$ and shifted by $b$.

* With two different odd degrees the outer factor is linear by
  indecomposability. With degrees 4 and odd it is linear by coprimality.
  The quartic has three distinct critical points, as one sees by centering
  at $-1/2$, so neither side is a pure power up to affine changes.
  This excludes type I. No degree is 2, the gcd is odd, and the degrees are
  not 4 and 6, excluding II, IV and V. Type III requires Dickson
  polynomials on both sides. The only remaining degree pair, 3 and 4,
  would have a cubic obtained from $D_3(z,h^4)=z^3-3h^4z$ with
  $h\in\mathbb Q^\times$. Its critical points are rational, which is
  impossible for our cubic.
* With equal odd degrees $d\ge3$ the same exclusions apply, now
  using $\gcd(d,d)>1$ for type III. The only other possible outer
  degree is $d$. This yields $P_i(\gamma y+\delta)=aP_i(y)+b$.
  After centering to remove the next-to-leading term, comparison in
  degree $d-1$ removes the translation. Then $\gamma^d=a>0$.
  Some lower positive degree $j$ has a nonzero coefficient, since a
  pure power up to translation is impossible. Hence $\gamma^j=a$
  and $\gamma=1$, forcing the identity. Strict increase leaves only
  identical representations on this row.
* With two quartics a linear outer factor is impossible by the same
  type list (gcd 4). For outer degree 4 the centered polynomial is
  $4z^4-6z^2+1/4$, so the same argument gives $\gamma=\pm1$
  and the value transformation is the identity. For outer degree 2
  complete its square. Each row polynomial must be of the form
  $A H^2+C$ for a quadratic $H$ over $\mathbb Q$ and the **same**
  $A,C$. The constant is forced. In centered coordinates the cubic
  coefficient forces the linear term of $H$ to vanish. Comparing
  the quartic, quadratic and constant terms then gives $C=-2$ for
  $B$ and $C=b-2a$ for $aB+b$. Leading coefficients force $a$
  to be a rational square.

## The remaining Pell equation

Let $a=c^2,\ b=2(a-1)$. Put $c=u/v>0$ in lowest terms. The two
positive square roots in $B(t)+2$ and $B(w)+2$ give exactly

$$
 U^2-3=c(V^2-3),\qquad U=2t+1,\quad V=2w+1.
$$

The case $c=1$ is the omitted diagonal. If $c\ne1$ is a rational square,
factoring the difference of squares after clearing denominators gives
finitely many solutions. Otherwise $D=uv$ is nonsquare. We require

$$
 x^2-Dy^2=3v(v-u),\qquad
 x\equiv v\pmod{2v},\quad y\equiv1\pmod2,\quad x\ge5v,\quad y\ge5
$$

with $x=vU,\ y=V$. Choose a norm-one unit $\eta>1$ in
$\mathbb Z[\sqrt D]$ congruent to 1 modulo $2v$. Such a power of a
Pell unit exists by finiteness of the unit group modulo $2v$. Multiplication
by $\eta^{\pm1}$ preserves the equation and congruences.
For completeness, reduce $z=x+y\sqrt D>0$ by a unique power to
$1\le z<\eta$. Since the conjugate equals $3v(v-u)/z$, both coordinates
of each representative are effectively bounded. Keep all representatives
in that interval satisfying the equation and congruences, without lower
bounds on the coordinates. Each yields admissible coordinates for all
sufficiently large forward powers, and none sufficiently far backwards.
In the forward direction both products grow as positive constants times
$\eta^{4k}$. Thus $C_c$ equals the number of representatives divided by
$4\log\eta$. See also [B. Conrad on generalized Pell equations](https://virtualmath1.stanford.edu/~conrad/154Page/handouts/genpell.pdf).
For $c=13$ one may take $(x,y)=(17,5)$ and $\eta=649+180\sqrt{13}$.

## Summing the rows

For $q\ge5$, $U_{i+1}>(q-3)U_i$ by the recurrence and strict increase,
so $P_i(q)>(q-3)^{2i-1}$ for $i\ge2$. There are $O(\log X)$ active rows
and at most that many representations of one number. After index $I\ge2$,
the first omitted row has $O(X^{1/(2I+1)})$ entries, the rest together
$O(X^{1/(2I+3)}\log X)$. Each omitted entry on either side can match
at most $O(\log X)$ entries on the other side. Taking $1/(2I+1)<\epsilon$
proves the claim, even with any fixed additional powers of the multiplicities.

In particular let $r(n)$ count representations. For fixed $k\ge0$, with
$k=0$ meaning the indicator of $r(n)>0$, we have for every fixed $I\ge2$

$$
 \sum_{n\le X,\ r(n)>0}r(n)^k
 = (X/4)^{1/4}+\sum_{i=2}^I (X/4)^{1/(2i-1)}
   +O_{I,k}(X^{1/(2I+1)}).
$$

Indeed first count representations by inverting each fixed polynomial
with leading coefficient 4, to within $O_I(1)$, and use the tail estimate
without the matching factor. Any change of weight at a multiply
represented number costs $O_{k,\epsilon}(X^\epsilon)$ in total by the
identity case. The constants in these finiteness arguments are ineffective.

Written with Shannon (OpenAI Codex, GPT-6), who developed the argument,
checked the cited criteria and drafted this note. This is a mathematical
argument without a Lean verification of the Diophantine theorems.
Base `684f7d5`. Drift check `git diff 684f7d5..HEAD -- evidence/crystals`.
