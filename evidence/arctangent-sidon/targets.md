# Shrinking targets for harmonic and arctangent sums

Alexander Richard Towell · 20 December 2026 UTC

Let $a\ge0$ be fixed and put

$$
 d_a(x)=
 \begin{cases}
  a^{-1}\arctan(a/x),&a>0,\\
  1/x,&a=0,
 \end{cases}
 \qquad S_n(a,b)=\sum_{k=1}^n d_a(k+b).
$$

**Theorem.** Fix $\tau>0$ and a compact interval $I\subset(-1,\infty)$.
For every $\epsilon>0$ there are $R,C>0$, depending only on
$a,\tau,I,\epsilon$, such that for all $N\ge2$,

$$
 \sup_{b\in I,\,\alpha\in\mathbb R}
 \#\{1\le n\le N:\operatorname{dist}(S_n(a,b)-\alpha,\tau\mathbb Z)
                 \le n^{-R}\}
 \le C(\log N)^\epsilon.
 \tag{1}
$$

In particular the center of the target can be chosen **after** seeing
the list of harmonic numbers $H_1,\ldots,H_N$. Taking $a=b=0$,
$\tau=1$ covers their fractional parts. Another consequence is that
for any fixed real $c>0,d>-c$ and any fixed angle $\phi$, the count of

$$
  \operatorname{dist}\left(\sum_{k=1}^n\arctan(ck+d)-\phi,\pi\mathbb Z\right)
     \le n^{-R}
$$

satisfies the same bound for some $R$, uniformly in $\phi$. Use
$a=1/c$, $b=d/c$ and the complementary angle formula, splitting by
the parity of $n$. A fixed factor in the radius can be absorbed by
increasing $R$ by one and enlarging the count constant.

This is a small-target bound with an unspecified large exponent.
It leaves open stronger questions for much wider targets.
The usual [harmonic expansion](https://mathworld.wolfram.com/HarmonicNumber.html)
and the [arctangent pole method](https://doi.org/10.5281/zenodo.24877021)
are the closest inputs here. For any fixed left endpoint $m$, the choice $\alpha=H_{m-1}$
bounds the number of right endpoints $n\le N$ for which
$\sum_{k=m}^n 1/k$ comes within $n^{-R}$ of an integer, uniformly
in $m$. [Lim and Steinerberger](https://arxiv.org/abs/2405.11354)
allow both endpoints to vary and obtain infinitely many approximations
to one with error $o(m^{-2})$. Results on [averages of fractional parts](https://doi.org/10.3390/math12233731)
concern a different scale. I did not establish priority for (1).

## Translation and scaling

In [Theorem 2 and its proof](subpower.md#1-a-general-theorem) one may
replace $L^{-1}\mathbb Z$ by a translate $\eta+L^{-1}\mathbb Z$.
Indeed each coordinate may have its own common translation across the
rows of one determinant. Subtracting it changes the columns by a
triangular matrix with diagonal one. The column set is a full box of
multiindices, so every monomial in the binomial expansion is present.
The original determinant still has exactly the same lattice bound.

Moreover $D$ may vary from block to block in a fixed compact subset of
$(0,\infty)$. To see this, use the proof by contradiction there, with
the $D$ of the particular block included in $T$. It cancels from all
ratios $c_i$. The property $\log T\sim J\log q$ and every ensuing
argument persist. The coefficients of $F$ and the base $q$ must
remain fixed in this argument.

## Proof

For $z=n+b+1/2$ there is a formal expansion
$f_a(z)=\log z+\sum_{j\ge1}g_{a,j}z^{-2j}$ with

$$
          f_a(z+1/2)-f_a(z-1/2)=d_a(z).
$$

The coefficient recursion is triangular because the difference of
$z^{-2j}$ starts with $-2j z^{-2j-1}$ and both expansions are odd.
As in [the unshifted proof](subpower.md#2-application-to-the-arctangent-sequence),
at every fixed order $m$ this gives

$$
 S_n(a,b)=C(a,b)+\log z+\sum_{j=1}^m g_{a,j}z^{-2j}
               +O_{a,I,m}(z^{-2m-2}).
$$

The bound is uniform by summation of the uniform tail
$O_{a,I,m}((k+b)^{-2m-3})$. In particular $C(a,b)$ is bounded on
$I$, by uniform convergence after subtracting the logarithm.

The formal inverse of $\exp f_a(z)$ has the form $tF_a(1/t)$
with $F_a(0)=1$. It is transcendental. Otherwise $\exp f_a$ would
be algebraic, as would the quotient of its two half-shifts,
$\exp d_a(z)$. The logarithmic derivative of the latter is
$-1/(z^2+a^2)$. For $a>0$ it has nonreal residues and for $a=0$
a double pole. Neither is possible for the logarithmic derivative
of a nonzero algebraic function. This also treats the harmonic case
without a limit in $a$.

Choose $0\le\alpha<\tau$. At a hit in (1) use the label $j$ with
$|S_n-\alpha-j\tau|\le n^{-R}$. Put

$$
 q=e^\tau,\qquad D=\exp(\alpha-C(a,b)),\qquad t_j=Dq^j .
$$

Then $D$ stays in a compact positive interval. For $R\ge2$ the
estimate $z=t_j+O(t_j^{-1})$ makes labels injective on a fixed
tail, uniformly in $b,\alpha$. Also $j\le \tau^{-1}\log N+O(1)$
and $z$ belongs to the translated integer lattice treated above.

Fix $h>1/\epsilon$, $h\ge2$. If no fixed $R$ yields a uniform local
bound on representations as sums of $h$ such labels, choose for
each $\nu$ a block of relative width $1/\nu$, more than $\nu$
representations and $R=\nu+2$. The parameters $b,\alpha$
are the same for all tuples within the block. The starting labels
tend to infinity. For each fixed order, inversion now gives the
required approximation (1) of [the general theorem](subpower.md)
eventually along the sequence, with the same $F_a$ and uniform
constants. The determinant contradiction survives both changes
above. This proves a uniform local bound. Summing over geometric
blocks gives (1).

## Rational arithmetic progressions

Suppose $c=d_1/f>0$ and $d=d_0/f$ with integers $d_1,f>0$,
$d_0>-d_1$. Write
$Z_n=\prod_{k=1}^n(f+i(d_1 k+d_0))$. For every $\epsilon>0$,
except for $O_\epsilon((\log N)^\epsilon)$ indices $n\le N$,
**both** primitive coordinates of $Z_n$ have absolute value

$$
                      \exp\bigl(\tfrac12n\log n+O(n)\bigr).
$$

Here the constants may depend on the progression. In particular the
same exception count bounds all integral slopes and all poles together,
and includes the rational tangent sequence of the original problem.

To check the arithmetic, $\log|Z_n|=n\log n+O(n)$.
For $p\nmid 2d_1 f$, a prime dividing a norm splits. For every
$p\equiv1\bmod4$ in this range both conjugate root classes occur at
least $\lfloor n/p\rfloor$ times. Their contribution to the rational
content is therefore at least that power of $p$. Conversely a prime
larger than $2(d_1 n+|d_0|)$ outside the fixed exceptions cannot divide
the content since at most one factor can be noninvertible modulo $p$.
The norm congruence has two roots modulo each power of a split
nonexceptional prime. Thus the upper bound on the log content, apart
from the fixed primes, is

$$
 n\sum_{\substack{p\le 2(d_1 n+|d_0|)\\p\equiv1\bmod4}}
           \frac{\log p}{p-1}+O(\pi(2(d_1n+|d_0|))\log n).
$$

For a fixed exceptional $p$ put $e=v_p(f)$. For levels $m>2e$,
the norm congruence implies $p^e\mid d_1k+d_0$ and the quotient
modulo $p^{m-2e}$ must be a root of
$X^2\equiv-(f/p^e)^2$. There are at most two such roots for odd $p$.
For $p=2$ there are no solutions at levels $m-2e\ge2$.
The resulting linear congruences in $k$ give $O_{p,d_1,f}(n/p^m+1)$
solutions at each level. This costs only $O(n)$ in total.
Partial summation of the fixed-progression prime number theorem
now gives log content $\tfrac12 n\log n+O(n)$ by the matching bounds.
Apply (1) to the two coordinate axes to finish.

Shannon (OpenAI Codex, GPT-6) developed this argument for Alexander
Richard Towell. Base `0ddfc7f`. Drift check
`git diff 0ddfc7f..HEAD -- evidence/arctangent-sidon`.
