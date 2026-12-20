# Unique sums of pole labels of every fixed order

Alexander Richard Towell · 20 December 2026 UTC

Consider the exceptional indices of [the arctangent problem](README.md).
Their labels $j$ are the nearest integers to
$(2/\pi)\sum_{k\le n}\arctan(1/k)$.
For a fixed target and algebraic shift we obtain **uniqueness**
and allow any fixed ratio between the largest and smallest label.

**Theorem.** Fix $h\ge2$ and $\lambda>1$. For all sufficiently large
$J$, every integer has at most one representation as an unordered sum
of $h$ exceptional labels from $[J,\lambda J]$, allowing repetition.
The same statement holds for the labels of indices with

$$
 \min(|A_n|,|B_n|)\le n^{-R}\max(|A_n|,|B_n|)
$$

for some fixed $R=R(h,\lambda)$. More generally the conclusion holds
for the [shrinking targets](targets.md) with fixed real
$\tau>0,\alpha$ and fixed algebraic $a\ge0,b>-1$, for a sufficiently
large fixed exponent depending on these parameters and $h,\lambda$.
Here the label is the nearest integer to $(S_n(a,b)-\alpha)/\tau$.
The large labels correspond to unique indices.

This gives an alternative proof of the subpower count for these fixed
parameters. The [determinant proof](subpower.md) gives uniformity in
the target center and lattice translation with real parameters, at
the cost of a multiplicity constant. The present proof uses just one
putative equality. It leaves the original all-index conjecture open.

## 1. Size of the inverse coefficients

Use the central difference and formal inverse of [the target note](targets.md).
With $u=1/z$ write

$$
 f_a(z)=\log z+G(u),\qquad
 G(u)=\sum_{n\ge2}g_n u^n,\qquad
 (\exp f_a)^{-1}(t)=t F(1/t),\quad F(x)=\sum_{n\ge0}f_nx^n .
$$

Both $G$ and $F$ are even. All coefficients belong to $\mathbb Q(a^2)$.
We claim, for even $n\to\infty$,

$$
  f_n=-g_n\bigl(1+O_a(1/n)\bigr),\qquad
  -g_n\sim 2\,\frac{\sinh(2\pi a)}{2\pi a}
                     (-1)^{n/2}(2\pi)^{-n}(n-1)! .
  \tag{1}
$$

Use the limiting value one for a hyperbolic sine quotient at zero.
To see this, send $z^{-k}$ to $w^{k-1}/(k-1)!$ for $k\ge1$.
Shifts by $c$ multiply this formal transform by $e^{-cw}$.
The derivative of the central difference has right side
$-1/(z^2+a^2)$. Thus

$$
 1-\sum_{n\ge2}\frac{g_n w^n}{(n-1)!}
     =\frac{\sin(aw)}{2a\sinh(w/2)} .
$$

At $a=0$ the numerator divided by $a$ is $w$.
The nearest singularities are the simple poles at $\pm 2\pi i$.
Subtract their principal parts and use any circle of radius strictly
between $2\pi$ and $4\pi$. The two residues give (1) for $-g_n$.

Put $x=u\exp(-G(u))$. Then $F(x)=\exp(-G(u))$. Lagrange inversion gives

$$
 f_n=-\frac{1}{n-1}[u^n]\exp((n-1)G(u)),\qquad n\ge2 .
$$

The linear term is $-g_n$. By convolution,
$|[u^n]G^k|\le C^k(2\pi)^{-n}(n-2k+1)!$ for $1\le k\le n/2$.
Indeed $\sum_{j=1}^{m-1}j!(m-j)!\le C_0(m-1)!$ for $m\ge2$,
by separating the two endpoints and bounding interior terms by
$2!(m-2)!$. Induction gives the convolution estimate after enlarging
$C$. The geometric mean of the largest $2k-2$ integers up to $n-1$
is at least $((n-1)!)^{1/(n-1)}\gg n$. Dividing by
$(2\pi)^{-n}(n-1)!$, the contribution of $k\ge2$ is therefore
bounded by $\sum_{k\ge2} C_1^k n^{1-k}/k!=O(1/n)$, as required.

## 2. Independence at different scales

For any fixed real $a\ge0$, let $(d_i,c_i)$ be distinct pairs with
positive integer $d_i$ and positive real $c_i$. Then

$$
                       F(w^{d_i}/c_i)\qquad(1\le i\le s)
                       \tag{2}
$$

are algebraically independent over $\mathbb C(w)$.

Suppose that a nonzero polynomial $P(w,Y_1,\ldots,Y_s)$ vanishes on
(2), with the least possible total degree in $Y$. Discard unused
variables. Let the first pair $(d,c)$ be lexicographically smallest,
and set $Y_i=F(w^{d_i}/c_i)$. The series
$P_{Y_1}(w,Y_1,\ldots,Y_s)$ is nonzero by minimality. Denote its
order by $r$. Put

$$
  B=(2\pi c d)^{-1/d},\qquad U(m)=B^m(m!)^{1/d}.
$$

By (1) and Stirling's formula all coefficients at degree $m$ are
$O(U(m))$. For $N$ tending to infinity through multiples of $2d$,
$|[w^N]Y_1|\asymp N^{-1/2-1/(2d)}U(N)$. Every other variable has
coefficients exponentially smaller than $U(m)$, since it has either
a larger $d_i$ or the same $d_i$ and a larger $c_i$.

Consider degree $n=N+r$ in the relation. Choose a fixed
$L>r+d(\deg_Y P+3)$. If one factor in a monomial contributes degree
$n-k$ with $0\le k<L$, it is unique for large $n$. The exact total
of all such terms is

$$
   \sum_i\sum_{0\le k<L}
        ([w^{n-k}]Y_i)\,([w^k]P_{Y_i}(w,Y_1,\ldots,Y_s)).
$$

Dividing by $[w^N]Y_1$ leaves in the limit the nonzero coefficient
of $w^r$ in $P_{Y_1}$. The terms with $i=1,k<r$ vanish exactly.
Those with $i=1,k>r$ have ratio $O(N^{-(k-r)/d})$ or are zero by
the support restriction. The other variables are negligible even
after a fixed shift.

For all remaining terms, regard the power of $w$ in the polynomial
coefficient as one more factor of bounded degree. The largest
degree in the product lies between $L$ and $n-L$ for large $n$.
Hence its multinomial coefficient is at least $\binom nL$.
There are $O(n^{\deg_Y P})$ choices, so their total is

$$
      O\left(n^{\deg_Y P} U(n)\binom nL^{-1/d}\right)
      = o(|[w^N]Y_1|).
$$

The asserted zero relation is impossible. This coefficient argument
also applies to fixed nonzero Laurent multiples of (2).


## 3. A fixed polynomial cannot vanish

Fix $q>1,D>0$ and let $t_i=Dq^{j_i}$ with distinct integer labels in
$[J,\lambda J]$ along a sequence $J\to\infty$. Suppose that for every
fixed $m$ and all sufficiently late tuples,

$$
   z_i=t_i\sum_{k=0}^{m} f_k t_i^{-k}+O_m(t_i^{-m}).
   \tag{3}
$$

**Lemma.** For every nonzero polynomial $P\in\mathbb C[Z_1,\ldots,Z_s]$,
$P(z_1,\ldots,z_s)\ne0$ eventually.

If there are infinitely many zeros, pass to a subsequence of them with
$\mathbf j/J\to\rho\in[1,\lambda]^s$. By a countable diagonal selection,
each form $v\cdot\mathbf j$ for $v\in\mathbb Z^s$ is eventually constant
or tends to positive or negative infinity. The forms of the first kind
constitute a subgroup $V$. Choose a tuple $\mathbf j^0$ on which a
finite generating set takes its eventual values. Then every element
of $V$ takes its eventual value on $\mathbf j^0$. Also
$\rho\in V^\perp$, so this rational space contains a positive integer
vector $d$ by rational approximation and scaling.

Form the Laurent expansion

$$
 P\big((t_i F(1/t_i))_{i=1}^s\big)=\sum_\nu p_\nu t^\nu.
$$

Every coordinate of $\nu$ is bounded above. Group indices modulo
$V$. Each class is finite within the support since $d\cdot\nu$ is
constant on that class. Write $c_i=Dq^{j_i^0}$. Some class has
$\sum_{\nu\text{ in class}}p_\nu c^\nu\ne0$, for otherwise setting
$t_i=c_i w^{-d_i}$ would give the zero series, contrary to (2).
Here the $c_i$ are distinct, and only finitely many terms enter
each coefficient of this specialization.

Among such nonzero classes take the greatest value of $\rho\cdot\nu$,
say $\sigma$. It exists since every upper level set in the support is
finite. In any finite truncation containing complete classes, each
class contributes its fixed sum times
$q^{\nu\cdot(\mathbf j-\mathbf j^0)}$ eventually. At level $\sigma$
the differences in exponents for different classes tend to signed
infinity. Thus one nonzero class dominates with magnitude
$q^{\sigma J+o(J)}$. All higher classes vanish exactly.

For precision, first keep $|\nu|_1^-=\sum_i\max(0,-\nu_i)\le M$.
Since $\rho_i\ge1$, a sufficiently large fixed $M$ includes every
term at levels $\ge\sigma$. The finitely many lower terms are
exponentially smaller, whether their classes are complete or not.
Expanding (3) to sufficiently high fixed order, the omitted terms
and errors are $O(q^{(\lambda\deg P-M)J})$. Indeed positive exponents
total at most $\deg P$, and negative powers each cost at least $q^{-J}$
up to fixed factors. Choose $M>\lambda\deg P-\sigma+1$.
This proves the lemma.

## 4. An exact label relation forces polynomial vanishing

Assume $a,b$ are algebraic and $z_i\in b+1/2+\mathbb Z$. Suppose
for a fixed nonzero $v\in\mathbb Z^s$ we have
$\sum v_i=0$ and $\sum v_i j_i=0$ along a sequence as in (3).
Thus $t^v=1$ exactly.

Choose a large fixed $m$ and a polynomial $Q$ over $\mathbb Q$ of
degree $\le m$ in $s$ variables with initially unknown coefficients.
Expand $Q((t_i F(1/t_i)-b-1/2)_i)$ in monomials $t^\nu$. Keep the
terms with $|\nu|_1^-\le\lceil(\lambda+1)m\rceil$. Group them modulo
$\mathbb Z v$ and require the coefficient sum in each group to vanish.
There are $O_{v,\lambda}(m^{s-1})$ equations over the fixed number
field $\mathbb Q(a^2,b)$. To count groups, reduce one coordinate
modulo a nonzero $|v_i|$ by adding a multiple of $v$. Every other
coordinate is still $O_{v,\lambda}(m)$. Each field equation requires
at most a fixed number of rational equations. Since there are
$\binom{m+s}s$ unknowns, a nonzero solution exists. Clear denominators.

Now $Q((z_i-b-1/2)_i)$ is an integer. By $t^v=1$ and (3) its retained
expansion vanishes and the rest is $O(q^{-mJ})$ as in Section 3.
It therefore vanishes eventually. This contradicts the lemma with
$P(Z)=Q((Z_i-b-1/2)_i)$.

To finish, cancel all common labels from two different multisets
of size $h$ and group repeated labels. Only finitely many nonzero
multiplicity differences $v$ can result. If no fixed exponent worked,
take radius $n^{-\ell-2}$ and a failure at $J\ge\ell$ for every
$\ell$. Pass to one pattern $v$. The [inverse estimate](targets.md)
gives (3) at every fixed order eventually with
$q=e^\tau,D=e^{\alpha-C(a,b)}$. For polynomial imbalance use
$a=1,b=0,\alpha=0,\tau=\pi/2$. Integral slopes satisfy every fixed
power threshold eventually by [the height estimate](height.md).
This proves the theorem.

## Context and checks

The closest arctangent results found were [Ono's logarithmic bound](https://arxiv.org/abs/2607.05739)
and [Correia's translated rectangles](https://doi.org/10.5281/zenodo.24877021).
For the calculus of factorially divergent series compare
[Michael Borinsky](https://arxiv.org/abs/1603.01236). The argument
above proves the particular estimates needed here directly. I found
no earlier all-orders uniqueness assertion for these labels. Priority
remains uncertain. The proof is on paper. No effective threshold in
$J$ or explicit exponent $R$ is claimed.

Run `python3 -B growth.py`. It checks all 96 even phase and inverse
coefficients at degrees 2 through 64 for $a=0,1/2,1$. The phase
comes from both the finite difference and the transform. Direct
composition checks the Lagrange coefficients. The printed ratios
are illustrations only.

Shannon (OpenAI Codex, GPT-6) developed this argument for Alexander
Richard Towell. Base `bca93e4`. Drift check
`git diff bca93e4..HEAD -- evidence/arctangent-sidon`.
