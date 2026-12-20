# The exceptional centers of the harmonic interval distribution

Alexander Richard Towell · 20 December 2026 UTC

Use $E(n,m)=\sum_{j=n}^m1/j-1$ and $c=(e-e^{-1})/12$.
The [limiting count](counts.md) for bounded $n^2 E(n,m)$ has
a square-root singularity at $-c/(2e)$. There is a discrete law
at a finer resolution there. In fact we can classify a whole
family of centers.

For $h\in4\mathbb Z$ put $t_h=(h-2c)/(4e)$. As $n\to\infty$
with $m\ge n$ arbitrary, the **finite subsequential limits** of

$$
     \frac{\log n}{\log\log n}
              \left(n^2 E(n,m)-t_h\right)
 \tag{1}
$$

form the following union. The first family consists of

$$
 \frac{\sigma(a^2-b^2)}{8e},
 \quad a,b\in\mathbb Z,\quad a\ge1,\quad a+b\ \text{odd},
 \quad \sigma=\pm1,\qquad -2\sigma ab=h.
 \tag{2}
$$

For $h\ne0$ add a second family. Set $\sigma=\operatorname{sgn}h$
and take $X_0=6$ for $\sigma=1$ or $X_0=10$ for $\sigma=-1$.
Include $\sigma j/(8e)$ for every odd integer $j$ for which

$$
           a^2\equiv j+|h|X_0/2\pmod{4|h|}
$$

is soluble. None of these limits is zero. In particular for $h=0$ we get the signed odd
squares divided by $8e$, and

$$
 \liminf_{n\to\infty}\frac{\log n}{\log\log n}
   \min_{m\ge n}\left| n^2 E(n,m)+\frac{c}{2e}\right|
     =\frac1{8e}.
$$

The shift matters. This does not give the conjectured pointwise
bound at the unshifted target of Erdős and Graham.

## The two-column decomposition

Use [the odd convergents and notation](README.md#1-the-relevant-convergents).
We have $v=2n-1$ and $u=2m+1$. Put $W=v(u-ev)$. Along any
sequence with (1) bounded, (4) in [the counting argument](counts.md)
gives $W\to h$. We first describe **all** pairs with bounded $W$.

Choose $k$ so $Q_k\le v<Q_{k+1}$. Consecutive selected columns
$C_k=(P_k,Q_k)$ and $C_{k-1}$ form a basis of
$\{(x,y)\in\mathbb Z^2:x\equiv y\bmod2\}$. Indeed both are in it
and the absolute determinant is two. Write

$$
        (u,v)=aC_k+bC_{k-1},\quad a+b\text{ odd},\quad
        U=v/Q_k=a+bB,\quad B=Q_{k-1}/Q_k.
$$

The determinant with $C_k$ gives
$2|b|\le Q_k|u-ev|+v w_k=O(1)$ since $Q_{k+1} w_k<2$.
For $\sigma=(-1)^k$ we have the exact identity

$$
             W=\sigma U(U r_k-2b).
 \tag{3}
$$

Indeed $P_k-eQ_k=\sigma w_k$ and
$Q_k w_{k-1}+Q_{k-1}w_k=2$. Here
$1\le U<X+B$ with $X=4k+6$, $B=X^{-1}+O(X^{-2})$,
$r_k=2/X+O(X^{-3})$.

If $b=0$ this is a multiple $a C_k$ with $a>0$ odd and
$a=O(\sqrt X)$. For $b\ne0,1$, bounded $W$ forces bounded $U$
because $0<U r_k<2$. For $b=1$, either $U\le X/2$ and the same
conclusion holds, or $U>X/2$ and $U r_k=2+O(1/X)$. In the latter
case $U=X+O(1)$ and the recurrence rewrites the pair as
$C_{k+1}+(a-X) C_k$ with bounded coefficients.

Thus besides the single-column multiples we need only finitely many
fixed combinations $aC_k+bC_{k-1}$ with $a\ge1$ and nonzero $b$,
renumbering $k$ if necessary. They satisfy

$$
       W=\sigma\left(-2ab+\frac{2(a^2-b^2)}{X}\right)+O(X^{-2})
 \tag{4}
$$

by (3). Every constant term here is a multiple of four as one
coefficient is even. Formula (4) also applies to fixed odd multiples
with $b=0$.

## Which multiples contribute

For every pair in the decomposition,
$\log n/\log\log n\sim X/4$. A bounded value in (1) forces
$W=h+O(1/X)$. On a single-column multiple this says

$$
               a^2=\sigma h X/2+O(1).
$$

When $h=0$, $a$ is bounded. For nonzero $h$ we have $\sigma=\operatorname{sgn}h$.
Write $j=a^2-\sigma hX/2$.
It is an odd bounded integer. Such a multiple gives

$$
           W=h+\frac{2\sigma j}{X}+O(X^{-2}).
 \tag{5}
$$

Consequently one must include the additional limits
$\sigma j/(8e)$ for every odd $j$ satisfying the congruence
$a^2\equiv j+\sigma h X_0/2\bmod 4|h|$ with
$\sigma=\operatorname{sgn}h$ and $X_0=6$ for $\sigma=1$ or
$X_0=10$ for $\sigma=-1$. Conversely, repeat any solution for
arbitrarily large odd $a$ in its residue class and set
$X=2(a^2-j)/|h|$. This gives the desired parity of $k$ and
positive columns for all sufficiently large $a$.

Every fixed combination in (2) occurs by letting $k$ tend to
infinity on the prescribed parity. The lower-order column cannot
prevent positivity or $m\ge n$ since the coordinates grow and
$u/v\to e>1$. Formula (4) gives (2) after scaling, and (5) accounts
for all extra limits. The gap from zero follows because every
numerator is odd. For $h=0$, $a=1,b=0$ attains the smallest magnitude.

Shannon (OpenAI Codex, GPT-6) developed this argument for Alexander
Richard Towell. Base `4b52978`. Drift check
`git diff 4b52978..HEAD -- evidence/erdos314`.
