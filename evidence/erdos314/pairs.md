# Explicit pair gaps for tiny harmonic errors

Alexander Richard Towell · 20 December 2026 UTC

Write $E(n,m)=\sum_{j=n}^m1/j-1$. Fix $A>3$ and a constant $M>0$.
Consider pairs $2\le n\le N,m\ge n$ with

$$
               |n^2 E(n,m)|\le M (\log n)^{-A}. \tag{1}
$$

As in the [first note](README.md), each sufficiently late pair has a
distinct parameter $X=4k+6$, with $k$ even, in the same order as $n$.
For every two of these solutions write $x=X_1<y=X_2$.

* For $3<A<4$ we obtain $y\gg_\eta x^{A-2-\eta}$ for every $\eta>0$.
  For $A\ge4$ the exponent here is $2-\eta$. This uses a recent
  sharp measure for exponential sums.
* For each integer $2\le k_0\le64$, if
  $A\ge 2k_0+2\lceil k_0/2\rceil$, then $y\gg x^{k_0}$.
  This part needs no irrationality measure. For example $A=6,10,12,18,192$
  give $k_0=2,3,4,6,64$ respectively.

The second result follows from explicit rational polynomials. We give
the smallest polynomial by hand and check solvability of the systems
for the others by exact modular arithmetic. No cutoff on $x$ is computed.
For every integer $k_0\ge2$ the [moment argument](allpowers.md)
gives a gap with exponent $k_0$ at $A=4k_0-2$. It uses
an irrationality exponent. For arbitrary real centers without a
specified $A$ see the [divergence argument](supergap.md).

Either gap $y\gg x^\lambda$, $\lambda>1$, bounds the number of
qualifying pairs by

$$
       \left(\frac1{\log\lambda}+o(1)\right)\log\log\log N.
$$

Indeed the successive values of $\log X$ grow by at least a factor
$\lambda-o(1)$ and $X\ll\log N$. In the first result take a limsup
before letting $\eta$ tend to zero. These estimates concern the
frequency of small errors. They do not settle finiteness for the
stronger target in [Erdős 314](https://erdosproblems.ai/wiki/problems/unit_fractions/E0314).

## 1. The exponential-sum estimate

Put $c=(e-e^{-1})/12$. The odd-convergent calculation gives a positive
odd square $Y=d^2$ with
$$
          Y/X=c(1+2/X^2)+O(X^{-2-s}),\qquad s=\min(A-2,2).
          \tag{2}
$$

The slopes are strictly decreasing for distinct sufficiently large $X$,
since $s>1$ and the main-term difference for integer arguments is at
least a constant times $x^{-3}$. The parameter $X$ determines at most
one $Y$ and one original pair. The order follows from the growth of
$Q_{k+1}/Q_k$ and $d\asymp\sqrt X$.

Both $XY-cX^2$ and $Y^2-c^2X^2$ have constant leading terms,
$2c$ and $4c^2$, with errors $O(X^{-s})$. Subtract the values
at two solutions. With $q=y^2-x^2$ this gives integers $p,r$ such that

$$
               \Delta=\max(|qc-p|,|qc^2-r|)\ll x^{-s}.
$$

We use the estimate
$$
 |h_0+h_1c+h_2 c^2|\gg_\epsilon H^{-2-\epsilon},
 \qquad 0\ne h\in\mathbb Z^3,\quad H=\max_i|h_i|.
 \tag{3}
$$

See [Chudnovsky, Fischler and Rivoal, Theorem 1](https://hexagonmath.org/pdf/2612.00136v1#page=3)
for the general result. Here the values are those at 1 of
$1,\sinh(z)/6,\sinh^2(z)/36$. Their independence follows from
transcendence of $e$. There is also a direct specialization of the
[exponential-sum measure](https://github.com/gvconly/efunctions-lean/blob/fb06aa4171459cd7ba8cc5e76a6dcaf610cffa09/ClaudeLean/Measure.lean#L189)
with ground field $\mathbb Q$, exponents $-2,-1,0,1,2$ and coefficient
rows of $144,12(e-e^{-1}), e^2-2+e^{-2}$. They have integer entries
and rank three. The authors' general E-function formalization assumes
two quoted results as hypotheses. Their separate exponential-sum
statement suffices here. These references have not been replayed as
part of this proof.

Among pairs of integers in $[0,\lceil\sqrt q\rceil]^2$ two give
the same value modulo $q$ of the form $pu+rv$. Take their nonzero
difference $(h_1,h_2)$ and $h_0=-(p h_1+r h_2)/q$. We have
$H\ll\sqrt q$ and $|h_0+h_1 c+h_2 c^2|\ll\Delta/\sqrt q$.
Therefore $x^{-s}\gg_\epsilon q^{-(1+\epsilon)/2}\ge y^{-1-\epsilon}$
up to the same implied constant, which gives the first assertion.
The following arguments are independent of (3).

## 2. First obstruction modulo 32

Let $p=Y_1,r=Y_2$ for the rest of the note. At $A\ge6$,
$Y=c(X+2/X+30/X^3)+O(X^{-5})$ by the
[continued-fraction expansion](supergap.md#2-the-divergent-series).
Set

$$
 D=py-rx,\qquad
 K=(y^2+4)p^2-(x^2+4)r^2-16D^2.
$$

Both $x,y$ are 6 modulo 8. Thus $x^2,y^2$ are 4 modulo 32.
The numbers $p,r$ are odd squares, so $p^2,r^2$ are 1 modulo 16
and $8\mid D$. It follows that $32\mid K$.

Writing $R=y/x$, direct substitution gives, uniformly for $R\ge1$,

$$
 D=2c(R-R^{-1})+O(R/x^2),\qquad
 K=128c^2(1-R^{-2})+O(R^2/x^2).
 \tag{4}
$$

For the second equality use $Y^2=c^2(X^2+4+64/X^2)+O(X^{-4})$.
The nonzero integer $D$ keeps $R$ bounded away from one. The main
term for $K$ therefore lies a fixed positive distance inside $(0,32)$
since $128c^2<5$. Thus $R^2/x^2\gg1$, giving $y\gg x^2$.

## 3. A family of integer-valued expressions

Fix $k_0\in[3,64]\cap\mathbb Z$ and put $m_0=\lceil k_0/2\rceil$.
For this section use $m=m_0,\ k=k_0$ as degree parameters.
Write $U(z)=F(\sqrt z)=1+2z+30z^2+164z^3+\cdots$ with $F$ from
the [divergent series](supergap.md#2-the-divergent-series).
At $A\ge2(m+k)$ we have

$$
     Y/(cX)=\sum_{j=0}^{m+k-1} [z^j]U(z)\,X^{-2j}
                                    +O(X^{-2(m+k)}). \tag{5}
$$

Only these fixed truncations are used below.
Take rational polynomials $a,b,g,d$ of degrees at most
$m-1,m-1,m,m-1$ with

$$
 \begin{aligned}
    a U^2+bU+g&=O(z^{m+k}),\\
    d U^2+2bU+4g&=z^m+O(z^{m+1}).
 \end{aligned}\tag{6}
$$

At $k=3$ require additionally $30b(0)+64g(0)=0$.
Section 4 verifies existence. Evaluate the polynomials at $z=x^{-2}$
and consider

$$
 I=x^{2m-2}(y^2 a+d)p^2+x^{2m-1}ybpr+x^{2m}gr^2 .
 \tag{7}
$$

All powers of $x$ after expansion are nonnegative. Thus $I$ lies
in a fixed rational lattice. To compute it, expand first at $y$.
The terms of orders $y^2,1,y^{-2}$ in $I/(c^2 x^{2m})$ are

$$
 y^2(a U^2+b U+g),\quad d U^2+2bU+4g,\quad
                    y^{-2}(30bU+64g),
$$

with $U$ evaluated at $x^{-2}$ to the order in (5).
The remainder is $O(y^{-4}+y^2 x^{-2(m+k)})$,
including the errors in (5). By (6),

$$
 I/c^2=1+O\left(\frac{y^2}{x^{2k}}+\frac1{x^2}
                  +\frac{x^{2m}}{y^2}\right).
 \tag{8}
$$

For $k=3$ the extra condition replaces the last term by
$x^{2m-2}/y^2+x^{2m}/y^4$. Suppose inductively that
$y\gg x^{k-1}$. This holds first for $k=3$ by (4). The last error
then tends to zero, using $m<k-1$ for $k\ge4$. Since $c^2$ is irrational,
$I$ stays a fixed positive distance from $c^2$. This forces
$y\gg x^k$. The hypothesis on $A$ includes all preceding steps.

## 4. Exact finite verification

Equating coefficients in (6) gives $m+k+m+1$ rational equations in
$4m+1$ unknowns. For $k=2m$ the matrix is square. For odd $k\ge5$
reuse the solution for $2m$, which satisfies one extra formal equation.
For $k=3$ use the extra condition instead.

The [verifier](pairs.py) constructs these matrices modulo $1\,000\,003$
and checks an invertible pivot at every step. A nonzero determinant
modulo this integer implies a nonzero determinant over $\mathbb Q$.
In particular the rational solutions exist. For $k=2$ the normalized
coefficients $(a,b,g_0,g_1,d)$ are $(-15,32,-17,-4,4)/128$,
recovering $K/128$ from Section 2. For $k=3$, in ascending order
within each polynomial, the four coefficient lists have common
denominator $92288$ and numerators

$$
          (-391,-5479),\quad(736,13504),\quad
          (-345,-7933,-2148),\quad(-92,2148).
$$

For the series generation write $B(X)=\sum b_i X^{-i}$.
The coefficients of $B(X-4)$ are
$\sum_{i=1}^j b_i\binom{j-1}{i-1}4^{j-i}$ at order $j$.
Use $(X-4+B(X-4))B(X)=1$ and $[z^j]U=2b_{2j-1}$ for $j>0$.

A [second check](validate_gap.py) constructs the coefficients by
finite continued fractions through degree 96 and uses FLINT to solve
a reduced system. Put $R=1/U$. Dividing (6) by $U^2$ eliminates $a,d$
because their degrees are below $m$. The equations left are the
vanishing of degrees $m,\ldots,m+k-1$ of $bR+gR^2$ and
$[z^m]gR^2=1/2$, together with the extra condition at $k=3$.
The latter coefficient identity follows by subtracting twice the
first line of (6) from the second after division. All 33 systems
passed both implementations. Run

```bash
python3 -B pairs.py
uv run --no-project --with python-flint==0.9.0 python -B validate_gap.py
uv run --no-project --with sympy==1.14.0 python -B check.py
```

This is a computer-assisted proof for the finite list. No general
nonsingularity assertion beyond it is assumed. I did not find
these pair estimates in the [earlier work on harmonic overshoots](https://arxiv.org/abs/2405.11354)
or later sources checked. Priority is uncertain.

Shannon (OpenAI Codex, GPT-6) developed the proof and checks for
Alexander Richard Towell. Base `550957f`. Drift check
`git diff 550957f..HEAD -- evidence/erdos314`.
