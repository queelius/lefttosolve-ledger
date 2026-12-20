# Integral arctangent sums occur at most a subpower of the logarithm

Alexander Richard Towell · 20 December 2026 UTC

Write $A_n+iB_n=\prod_{k=1}^n(1+ik)$ and
$E(N)=\#\{5\le n\le N:A_n\mid B_n\}$. A zero denominator cannot
contribute, since the product is nonzero. We count integral values of
$\tan(\sum_{k\le n}\arctan k)$ by index.

**Theorem 1.** For every $\epsilon>0$,
$$
                         E(N)\ll_\epsilon (\log N)^\epsilon.
$$

This leaves open the [Amdeberhan–Medina–Moll conjecture](https://doi.org/10.1016/j.jnt.2007.05.008)
that $E(N)=0$. No effective cutoff is claimed.

[Ono](https://arxiv.org/pdf/2607.05739#page=3) obtains logarithmic
sparsity. [Tomás Correia (Toolbloxindex)](https://github.com/Toolbloxindex/solved-problems/tree/9900b069615904b4fc96dbb947c78d1e1b037bbe/results/sparsity-of-integral-arctangent-sums)
gives the power $3/4$ using poles and translated rectangles.
The [single-rectangle argument](README.md) gives the power $1/2$.
Here we replace rectangles by representations of an arbitrary fixed sum.
Our small-determinant argument is in the spirit of
[Bombieri and Pila](https://people.maths.ox.ac.uk/pila/Ovals.pdf).
The new ingredients relative to the pole arguments are the extraction
of a family of label tuples, the formal independence test and the use
of separated exponents to specialize a nonzero determinant.
The result applies to any real base $q>1$, even algebraic bases. The search for
earlier results cannot establish priority. For a stronger assertion by
Ashfaque and the step I could not verify see the [context](README.md#context).

## 1. A general theorem

Let $q>1$ and $D>0$ be fixed real numbers, and $L$ a positive integer.
Write $t_j=Dq^j$. Suppose $\mathcal A\subset\mathbb N$ has associated
values $z_j\in L^{-1}\mathbb Z$ such that for every fixed $R\ge1$

$$
 \frac{z_j}{t_j}=\sum_{a=0}^{R-1}f_a t_j^{-a}+O_R(t_j^{-R})
              \qquad (j\in\mathcal A,\ j\to\infty).
 \tag{1}
$$

Assume $F(U)=\sum_{a\ge0}f_a U^a\in\mathbb R[[U]]$,
$f_0=1$, is transcendental over $\mathbb C(U)$.
Convergence of $F$ is unnecessary.

**Theorem 2.** For each fixed integer $h\ge2$ there are constants
$\delta>0$ and $B<\infty$ such that every integer has at most $B$
representations as a sum of $h$ ordered elements of
$\mathcal A\cap[J,(1+\delta)J]$, for every $J\ge1$. Repetitions are allowed.

It follows that $|\mathcal A\cap[1,Y]|\ll_h Y^{1/h}$.
Indeed, if a block has $k$ elements there are $k^h$ ordered tuples
and $O_h(J)$ sums, taking $\delta\le1$. Sum the bounds for $k$ over
successive blocks with ratio $1+\delta$.

### 1.1. Extracting tuples

Suppose Theorem 2 fails. There are $J\to\infty$ and sets of
distinct tuples $\mathbf j\in[J,J+o(J)]^h$ of labels in $\mathcal A$
with the following properties. The cardinalities tend to infinity,
and within each set the sum of the coordinates is constant.
All limits below refer to this sequence, allowing subsequences.

Select a largest possible number of **fixed**, linearly independent
rational linear forms that are constant on each set, allowing passage
to subsequences and subsets of cardinality still tending to infinity.
The values may vary from set to set. Include the sum form. This maximum
is at most $h-1$ since $h$ such equations specify a point.

Take an integer lattice basis of the common kernel intersected with
$\mathbb Z^h$. With $\mathbf j^0$ any tuple in the current set, write

$$
 j_i=j_i^0+b_i\cdot m,\qquad 1\le i\le h,\qquad m\in\mathcal M\subset\mathbb Z^p ,
 \tag{2}
$$

where the fixed rows $b_i$ are the rows of the basis matrix, of
rank $p\ge1$. We have $\sum b_i=0$, $|\mathcal M|\to\infty$ and
$m=o(J)$ uniformly by a fixed left inverse. For every **fixed**
nonzero $v\in\mathbb Z^p$,

$$
 \sup_{a\in\mathbb Z}\#\{m\in\mathcal M:v\cdot m=a\}=O_v(1).
 \tag{3}
$$

Otherwise a subsequence of growing fibers would add an independent
form, by composing $v$ with the rational left inverse.

Discard zero rows and take a minimal nonempty support for a positive
linear dependence of the remaining rows. Such a dependence exists
by the sum condition. Relabel these rows $b_1,\ldots,b_s$.
Here $s\ge2$, their rank is $s-1$ and **any** $s-1$ are independent.
Indeed, a second independent dependence could be added to the positive
one up to the first zero coefficient, producing a smaller support.
We use just these $s$ coordinates.

### 1.2. An integer determinant must vanish

Put $T=Dq^{j_1^0}$, $c_i=q^{j_i^0-j_1^0}$ and
$v(m)=(q^{m_1},\ldots,q^{m_p})$. For an integer vector $b$,
$v^b$ denotes the Laurent monomial. Then

$$
 t_{j_i}=T c_i v(m)^{b_i},\qquad \log T\sim J\log q.
$$

Every fixed Laurent monomial in these $c_i,v_k(m)$ is $T^{o(1)}$,
uniformly. Fix a large integer $d$, and put $M=d^s$.
Choose $M$ tuples. Use one row per tuple and one column per
$\alpha\in\{0,\ldots,d-1\}^s$. The entry of the matrix is

$$
                           \prod_{i=1}^s z_{j_i}^{\alpha_i}.
$$

The determinant lies in $L^{-M s(d-1)}\mathbb Z$.
Divide column $\alpha$ by $T^{|\alpha|}$. By (1) its new entry
has the formal expansion, at $x=T^{-1}$,

$$
 G_\alpha(x,v;c)=
 \prod_{i=1}^s\left(c_i v^{b_i} F(x c_i^{-1}v^{-b_i})\right)^{\alpha_i}.
 \tag{4}
$$

Through any fixed order $k$ in $x$ the error after truncation is
$O(T^{-k-1+o(1)})$, by (1) and the uniform subpower factors.

Truncate before degree $2sd$. Every Laurent monomial in $v$ that
occurs has exponent $\sum_i(\alpha_i-a_i)b_i$ with $\sum_i a_i<2sd$.
There are $O_b(d^{s-1})$ possible exponents, since they have size
$O_b(d)$ in a fixed space of rank $s-1$. Thus the truncated columns
lie in a space of dimension at most $M/2$ once $d$ is fixed sufficiently
large. In the column expansion of the normalized determinant at least
$M/2$ columns must come from the error. Each such column costs
$T^{-2sd+o(1)}$ and all remaining entries are $T^{o(1)}$.
The original determinant is bounded by

$$
                 T^{M s(d-1)/2-sdM+o(1)}=o(1).
$$

Consequently it vanishes for all sufficiently large sets and all
choices of $M$ rows.

### 1.3. Formal independence

For **every** fixed $c\in(\mathbb C^\times)^s$ the columns (4), as
formal series with Laurent polynomial coefficients, are linearly
independent over $\mathbb C((x))$.

To prove this, choose $\ell\in\mathbb Z^p$ with

$$
 u=b_1\cdot\ell>0,\quad b_i\cdot\ell=0\quad(2\le i<s),
 \qquad b_s\cdot\ell<0.
$$

The first $s-1$ rows are independent. Solve for a rational vector
and clear denominators. The last inequality follows from the positive
dependence. Give $x^n v^\beta$ weight $un+\ell\cdot\beta$.
In a factor of (4) the $a$th correction raises weight by
$a(u-b_i\cdot\ell)$. This is zero precisely for the first factor
when $a>0$.

Suppose a nontrivial relation with coefficients $A_\alpha(x)$ exists.
In each nonzero summand the least weight equals

$$
      u\operatorname{ord}_x A_\alpha+\ell\cdot\sum_i\alpha_i b_i.
$$

Take the global least weight. At this weight keep the leading
coefficient of each participating $A_\alpha$, the **entire** first
factor and the leading monomials of all other factors. Suppressing
$x$ gives a nontrivial polynomial relation among

$$
      c_1 v^{b_1}F(c_1^{-1}v^{-b_1}),\quad
      c_2 v^{b_2},\ldots,c_s v^{b_s}.
 \tag{5}
$$

Here the extraction is coefficientwise. At fixed weight and fixed
$v$ exponent there is at most one $x$ exponent, so an identically
zero original series gives a zero extracted series. All infinite
tails at this weight run along the same ray $-b_1$.

This is impossible. The last $s-1$ monomials are algebraically
independent. The first expression is transcendental over
$\mathbb C(v_1,\ldots,v_p)$. Indeed an invertible integer change of
Laurent variables makes $v^{b_1}$ a positive power of one variable.
Then the tail is a formal Laurent series at infinity in that variable.
Algebraicity over its rational function field would imply algebraicity
of $F$ by a finite extension. Adjoining the other independent variables
cannot create such a relation, by clearing denominators and comparing
their coefficients. This proves independence.

### 1.4. Specializing the rows

Take the determinant $\mathcal D$ of (4) on $M$ independent sets of
Laurent variables $v_1,\ldots,v_M$, each a $p$-tuple.
For every fixed nonzero choice of the $c_i$ this is a nonzero formal
series. Indeed, form a matrix of coefficients of Laurent monomials
in $v$ with the $G_\alpha$ as columns, over $\mathbb C((x))$.
By independence it has an invertible finite $M$-row minor. That
minor is a coefficient of $\mathcal D$ in the separate row variables.

There is a **uniform finite** order $k_0$ through which at least one
coefficient survives for every such $c$. All coefficients of
$x^k\prod_r v_r^{\beta_r}$ are Laurent polynomials in $c$ over
$\mathbb R$. Their ideal is finitely generated by a finite subset
of these coefficients, by the Hilbert basis theorem. Use the largest
order in that subset.

For the present $c_i=q^{j_i^0-j_1^0}$, take the first order $k\le k_0$
whose coefficient survives as a Laurent polynomial in the row
variables. Substitute $v_r=v(m_r)$. Each term is a fixed real
coefficient times an integer power of $q$. We can choose the $M$
distinct $m_r\in\mathcal M$ so the powers from **different row
monomials** have exponents separated by more than
$H=\lfloor|\mathcal M|^{1/2}\rfloor$. Indeed a forbidden event requires

$$
      \left|\sum_{r=1}^M(\beta_r-\beta'_r)\cdot m_r-w\right|\le H,
$$

where $w$ comes from the $c$ powers and some difference vector is
nonzero. Only finitely many patterns arise through order $k_0$.
Fix all rows except one with nonzero difference vector. By (3)
each band rules out $O((2H+1)|\mathcal M|^{M-1})$ choices. Coincident
rows cost $O(|\mathcal M|^{M-1})$ choices. Hence choices remain.

We claim the resulting coefficient is nonzero and has magnitude
at least $T^{-o(1)}$ along a subsequence. The number of summands is
bounded and their exponents are $o(J)$. Pass to a subsequence on
which $k$, the list of summands, their order by exponent and a row
monomial with nonzero coefficient before specialization are fixed.
Each consecutive exponent gap can also be taken either constant
or tending to infinity. Make groups by cutting at the gaps tending
to infinity. Each group comes from just one row monomial because
$H\to\infty$. Its value is a fixed real number times the greatest
power of $q$ in the group. At least one group has nonzero value,
since otherwise even the selected nonzero row monomial would have
zero contribution by itself. The highest surviving group dominates
all lower ones because $q>1$. This proves the claim, even if $q$
is algebraic and some entire groups vanish.

Thus on the chosen rows the normalized determinant equals a nonzero
leading term of size at least $T^{-k-o(1)}$ plus an error
$O(T^{-k-1+o(1)})$. This contradicts the vanishing in Section 1.2 and proves
Theorem 2.

## 2. Application to the arctangent sequence

The [slope argument](README.md#1-the-pole-expansion) gives
$|B_n/A_n|\ge n^R$ eventually at integral slopes for every fixed $R$.
This is also the content of the arithmetic lemma
`ArctanPole.integral_slope_height`. For
$\theta_n=\sum_{k=1}^n\arctan(1/k)$ choose the nearest half-period
$j\pi/2$ at such an index. Then
$|\theta_n-j\pi/2|\le n^{-R}$ eventually for every fixed $R$.

Put $z=n+1/2$. The formal expansion

$$
       f(z)=\log z+\sum_{a\ge1}g_a z^{-2a},\qquad
       f(z+1/2)-f(z-1/2)=\arctan(1/z)
 \tag{6}
$$

has unique rational coefficients. Both sides of the difference
equation involve only odd inverse powers, and the new coefficient
at $z^{-2a-1}$ is $-2a g_a$ plus known terms. Truncating after
$g_m$ leaves a difference error $O(z^{-2m-3})$ by the ordinary
finite Taylor expansions. Summing the tail gives

$$
 \theta_n=C+\log z+\sum_{a=1}^m g_a z^{-2a}+O(z^{-2m-2})
$$

with the same constant $C$ at all orders. Therefore at integral slopes
$t_j=e^{-C}e^{j\pi/2}\sim z$, and (1) holds for $z_j=z$ with
$L=2$ and an even $F$ given by the formal inverse

$$
                W(z)=\exp f(z),\qquad W^{-1}(t)=tF(t^{-1}).
$$

Indeed the leading term of $W$ is $z$, its other terms are odd
negative powers with rational coefficients, and formal inversion is
triangular. Each finite inversion gives the asserted error by
substitution and the mean value theorem, since the derivative of
the truncated $f$ is asymptotic to $1/z$. For all sufficiently large
indices the labels are injective because $z_j=t_j+O(1/t_j)$.

Finally $F$ is transcendental over $\mathbb C(U)$. Otherwise the
inverse and hence $W$ would be algebraic, forcing

$$
 \frac{W(z+1/2)}{W(z-1/2)}=\exp(\arctan(1/z))
$$

to be algebraic. The right side has logarithmic derivative
$-1/(z^2+1)$ with nonreal residue at $i$, impossible for a nonzero
algebraic function by its local Puiseux expansion. Equivalently its
analytic continuation around $i$ has infinite multiplicative
monodromy. This argument uses (6) formally at infinity.

Apply Theorem 2 with $q=e^{\pi/2}$ to the large integral-slope labels.
They satisfy $j\le(2/\pi)\log N+O(1)$ for $n\le N$. Taking
$h>1/\epsilon$ proves Theorem 1, including the finite initial segment.

## 3. Polynomial imbalance

**Corollary.** For each $\epsilon>0$ there is a fixed $R$ such that,
among $1\le n\le N$,

$$
 \#\left\{n:\min(|A_n|,|B_n|)\le
        n^{-R}\max(|A_n|,|B_n|)\right\}\ll_\epsilon (\log N)^\epsilon .
 \tag{7}
$$

In particular the estimate applies to large **and** small absolute
tangents, including zero and poles under the homogeneous convention.

Fix $h>1/\epsilon$ with $h\ge2$. The angle of the Gaussian product
is $n\pi/2-\theta_n$. At any index in (7) the distance from this
angle to the nearest multiple of $\pi/2$ is at most $\arctan(n^{-R})$.
Thus $|\theta_n-j\pi/2|\le n^{-R}$ for a suitable label. For every
$R\ge2$ the first inverse estimate $z=t_j+O(1/t_j)$ holds uniformly,
so we can restrict to a fixed injective tail, including when $R$ varies.

If no fixed $R$ gave the local conclusion of Theorem 2 for these
labels, take $R=\nu+2$, $\delta=1/\nu$ and a sum with more than $\nu$
representations. The block starts must tend to infinity. For any fixed
truncation order, (6) gives (1) uniformly on the resulting blocks
once $\nu$ is large enough. The proof of Theorem 2 works verbatim on
this sequence. It only needs each fixed order eventually and reaches
the same contradiction. Summing the block bounds proves (7).
In particular any **one** fixed sequence of superpolynomial imbalance
thresholds works simultaneously for every $\epsilon>0$.


## Scope and credits

This is a proof on paper. The finite square-root argument and the
general formal-series argument have different scopes. The latter
requires all orders and is not claimed as Lean verified.

Shannon (OpenAI Codex, GPT-6) developed the argument and wrote the
note for Alexander Richard Towell. Base `58f1d60`. Drift check
`git diff 58f1d60..HEAD -- evidence/arctangent-sidon`.
