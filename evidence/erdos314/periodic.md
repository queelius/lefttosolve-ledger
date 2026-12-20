# A prime-period gap for consecutive harmonic sums

Alexander Richard Towell · 20 December 2026 UTC

Let $L_j(n)$ denote the $j$-fold iterated natural logarithm, and define
$$
 E(n,l)=\sum_{k=n}^l\frac1k-1,\qquad
 \Psi(v)=\frac{v^2}{\log v}.
$$
We restrict statements with logarithms to a sufficiently large domain.

**Theorem.** Fix any real $t$ and any $a>0$. The number of pairs
$2\le n\le N,\ l\ge n$ with
$$
                |n^2 E(n,l)-t|\le \exp(-a\Psi(L_2(n)))                    \tag{1}
$$
is at most
$$
                        \frac{L_4(N)}{\log 2}+O_{t,a}(1).                 \tag{2}
$$
In particular this bounds the number of $n$ with
$n^{2+\delta}\epsilon_n\le 1$ for any fixed $\delta>0$ in
[Erdős 314](https://erdosproblems.ai/wiki/problems/unit_fractions/E0314).
Whether there are only finitely many such $n$ remains open.

At $t=0$ and the latter threshold, the
[earlier estimate of Branch and OpenAI Codex](https://github.com/oakplank/mathematics/blob/0a131c500412d1ffd0878d2a0f374f0c3261b808/erdos/295/harmonic-crossing/proof.md)
has order $O(L_3(N))$. Their theorem also holds for wider windows
than (1). This proof gives a stronger count within (1).

Here is the more general **gap theorem**. Fix $0<\lambda<3/10$.
There are $A_0,c_0>0$, depending on $t,\lambda$, such that if both
members of a pair of distinct solutions, ordered by $n_1\le n_2$,
have sufficiently large starting indices and
$$
          H_i=-\log|n_i^2 E(n_i,l_i)-t|\ge A_0 L_2(n_i)
$$
(with value $+\infty$ at zero error), then
$$
        L_2(n_2)\ \ge\ \min\{\lambda H_1,\ c_0\Psi(L_2(n_1))\}.           \tag{3}
$$
No algebraicity or Diophantine assumption on the center is imposed.
In particular (1) with $\Psi(v)$ replaced by $v^\gamma$, $1<\gamma<2$,
gives $L_4(N)/\log\gamma+O_{t,a,\gamma}(1)$. Applying this for each $\gamma<3/2$ also recovers the
leading coefficient of the [earlier four-logarithm estimate](fourlogs.md)
at its wider window, now for every fixed real center.

To deduce (2), put $B_i=L_3(n_i)$. Then
$B_2\ge 2B_1-\log B_1-C$ with a fixed $C>0$. For large $b$,
$h(b)=b-\log b-C-\log 2$ is positive and increasing and satisfies
$h(2b-\log b-C)\ge2h(b)$. Iteration proves (2).
For the smaller exponent use $B_2\ge\gamma B_1-C$ and subtract a constant.

We prove (3) by finding four independent combinations of
$1,T,T^2,w$ with small integer polynomial coefficients. The parameters
$T,w$ are rational at two solutions. Their expansions give high
orders of cancellation in two coefficient equations. A prime-period
calculation supplies full row rank, even though the orders in these
equations differ. This lets a pigeonhole argument give **four**
independent small vectors. A single integer equation would not suffice.

## 1. The series in characteristic zero and modulo a prime

For the selected columns of $e$ let $X=4j+6$ and put
$r_j=Q_j|P_j-eQ_j|$. Use the formal series
$$
 R(X^{-2})=\frac{X}{X+t_1+t_{-1}},\qquad U=1/R,\qquad
 t_i=\frac1{X-4i+t_{i+\operatorname{sgn}i}}\quad(i\ne0).
$$
The two tails are formal Laurent series starting with $1/X$.
Then $R(z)=1-2z-26z^2+\cdots$ and $U(z)=1+2z+30z^2+\cdots$.
The [walk expansion](allpowers.md#5-a-moment-calculation-modulo-64)
shows integrality. These series describe $Xr_j/2$ and its reciprocal.
We only use finite truncations, with precision justified in Section 5.

For an odd prime $p$ put $h=(p-1)/2$, $A=1-z^h$ and
$F=A^2+4z^p$. Over $\mathbb F_p[[z]]$ we have
$$
              R=D/\sqrt F,\quad D(0)=1,\quad\deg D\le h.                 \tag{4}
$$
Here the square root has constant term one. Furthermore
$$
          \deg\gcd(D,A)+\deg\gcd(D^2,F)=O(p^{2/3}).                       \tag{5}
$$

**Proof of (4).** Form
$$
   M_i=\begin{pmatrix}X-4i&1\\1&0\end{pmatrix},\qquad
   P=M_0 M_1\cdots M_{p-1}.
$$
The determinant is $-1$. The trace is monic of degree $p$, invariant
under $X\mapsto X+4$ by cyclic permutation. Thus it is $X^p-X$ plus
a constant. To show this constant is zero put $J=\operatorname{diag}(1,-1)$.
Then $J M_i(-X) J=-M_{-i}(X)$. Taking the product and using cyclicity
of the trace, the symmetry of the factors and invariance of trace
under transpose proves that the trace is odd. The lower left entry
$P_{21}$ is the top left entry of $M_1\cdots M_{p-1}$. Reflection now
reverses this shorter product exactly, which makes $P_{21}$ even.
It is monic of degree $p-1$ by the continuant recurrence.
Write $P_{21}=X^{p-1}D(X^{-2})$.

The larger Laurent root $\rho$ of the characteristic polynomial
has leading term $X^p$, and the other root $\rho'$ has negative
degree. By periodicity the right eigenvector for $\rho$ is
$(1,t_0)^t$ where $t_0=1/(X+t_1)$. Indeed
$M_i(1,t_{i+1})^t=t_i^{-1}(1,t_i)^t$ on the forward half-line,
and $t_p=t_0$. The left eigenvector is $(1,t_{-1})$ by the
reversed product. In particular
$$
 P_{21}=(\rho-\rho')\frac{t_0}{1+t_0t_{-1}}
       =\frac{\sqrt{(X^p-X)^2+4}}{X+t_1+t_{-1}}.
$$
Dividing by $X^{p-1}$ gives (4).

**Proof of (5).** Each relevant nonzero $X$ in the algebraic closure
has $X^p-X=b$ for one of the three constants $0,\pm2\sqrt{-1}$.
For each $b$ this is one orbit of length $p$ under translation by
four. These polynomials and their product have simple roots.
The map $z=X^{-2}$ is unramified at all of them except the excluded
zero. In particular $A,F$ are squarefree. It is enough to bound
the number of zeros of $P_{21}$ in each orbit.

Fix a representative and use the $p$ cyclic products
$P_i=M_i\cdots M_{i+p-1}$. Their lower left entries are evaluations
at the translates. They satisfy $P_{i+1}=M_i^{-1}P_iM_i$. Each
product has at most two eigenlines. A scalar matrix at a repeated
eigenvalue is impossible. At such a product $P_i=\rho I$ the
derivative of its determinant would be
$\rho(\operatorname{tr}P_i)'=-\rho\ne0$, contrary to its constancy.

Transport each eigenline by $M_i^{-1}$ from phase $i$ to $i+1$.
After a period it returns to itself. A zero of the lower left entry
means that at least one transported line is the first coordinate line.
If the same line is there at phases $i,i+d$, then
$(M_i\cdots M_{i+d-1})_{21}=0$. This entry is a monic polynomial
of degree $d-1$ in $X-4i$, giving at most $d-1$ initial phases for
that distance. For one line, consecutive cyclic gaps larger than
$s$ number at most $p/s$, and the others number at most
$\sum_{d\le s}(d-1)$. Taking $s=\lceil p^{1/3}\rceil$ proves (5).

## 2. Full row rank

Choose a real $\sigma\in(2/3,1)$ with $2(1+\sigma)\lambda<1$.
For a positive integer $M$ tending to infinity, choose integers
$s_0<s<L<M$ and a prime $p<s_0$, all close to $\sigma M$,
with consecutive differences bounded below by positive multiples of
$M$. More precisely, choose $p/M,s_0/M,s/M,L/M$ in four increasing
disjoint closed subintervals of a small neighborhood of $\sigma$.
The prime number theorem gives such $p$. Take the neighborhood small
enough that
$$
 \begin{gathered}
 M<2p<M+L,\qquad M+L-s_0-p<p/2-\eta M,\\
         4s_0>M+2L,\qquad 2(M+L)\lambda<(1-\eta)M
 \end{gathered}                                                         \tag{6}
$$
for a fixed $\eta>0$. This is possible since $1-\sigma<\sigma/2$.
Use $J=M+L$. For $d=s_0,s$ consider the map on four polynomials
of degrees $<d$
$$
 (a,b,g,e)\longmapsto
 \left(
 (a+bR+gR^2)\bmod z^J,\quad
 (e+2bR+4gR^2)\bmod z^L
 \right).                                                             \tag{7}
$$
Its $J+L$ rows are independent over $\mathbb Q$.

We prove this modulo $p$. A row dependence can be written by
multiplying the two components by $P,Q$ of degrees $<J,<L$
and extracting the coefficients of $z^{J-1},z^{L-1}$ respectively,
then adding. Testing $a,e$ shows $\deg P<J-d,\deg Q<L-d$.
Testing $b,g$ gives polynomials $P_1,P_2$ of degrees $<J-d$ with
$$
 P_1\equiv (P+2z^M Q) R,\qquad
 P_2\equiv (P+4z^M Q) R^2\pmod{z^J}.                                   \tag{8}
$$
We show $P=Q=0$.

Put $G=\gcd(F,D^2)$ of degree $u=o(M)$. Multiplying the second
congruence by $F$ gives equality, since the degrees on both sides
are below $J-d+p<J$. Consequently
$$
          P+4z^M Q=(F/G)V,\qquad \deg V<J-d+u-p.
$$
Substitute in the first congruence to get
$$
          GP_1\equiv D(FV-2z^M GQ)/\sqrt F\pmod{z^J}.                    \tag{9}
$$
Reduce temporarily modulo $z^{2p}$. Since $M>p$ and
$\sqrt F=A+2z^p/A+O(z^{2p})$, we have
$$
        GP_1-DAV\equiv 2z^p D B/A\pmod{z^{2p}},\qquad
        B=V-z^{M-p}GQ.
$$
Thus $W=(GP_1-DAV)/z^p$ is a polynomial. Both $W,B$ have degree
$<J-d+u-p<p/2-\eta M/2$ by (5) and (6). This makes
$AW=2DB$ exact, since it holds modulo $z^p$. But $A/\gcd(A,D)$
has degree $p/2-o(M)$ and divides $B$. Therefore $B=W=0$.

It follows that $GP_1=DAV$ and $V=z^{M-p}GQ$. Return to the full
precision in (9). The order at zero of
$(F-2z^p)-A\sqrt F$ is exactly $2p$ since
$$
        (F-2z^p)^2-A^2 F=4 z^{2p}.
$$
Thus a nonzero $V$ must have order at least $J-2p$. Its degree
is strictly smaller since $p+u<d$. We conclude $V=Q=P=0$, proving
the rank assertion.

## 3. Four small independent vectors

Let $K_d$ be the rational kernel in (7) and $k_d=4d-J-L$ its
dimension. Its matrix has integer entries of absolute value
at most $\exp(O(M\log M))$ by the walk expansion. Indeed length
$2j$ uses at most $3^{2j}$ walks of weights at most $(8j)^{2j}$,
and squaring the series preserves the stated bound.

There are four elements of $K_s$, independent over $\mathbb Q(z)$,
with **integer coefficients** bounded by $\exp(O(M\log M))$.
For clarity, put $r=J+L$, let $H$ bound the entries, and send
the box $\{0,\ldots,B\}^{4s}$ through (7). Some fiber has size
at least
$$
                (B+1)^{4s}/(8sHB+1)^r.
$$
For $B=\lceil\exp(C M\log M)\rceil$ with a sufficiently large
fixed $C$ this exceeds $(B+1)^{k_s-(s-s_0)}$, since
$s-s_0\gg M$. An affine space of dimension $b$ contains at most
$(B+1)^b$ such points, by projection onto $b$ suitable coordinates.
Taking differences from one point in the fiber gives vectors whose
rational span has dimension greater than $k_s-(s-s_0)$.

If their rank over $\mathbb Q(z)$ were at most three, each degree
layer of this span could contribute at most three dimensions.
Indeed four leading coefficient vectors independent at the same
degree would give a nonzero leading determinant. Filtering by
degree from $s_0$ to $s-1$ would give total dimension at most
$k_{s_0}+3(s-s_0)=k_s-(s-s_0)$. This proves the claim.

In particular, along any sequence of positive integers $x\to\infty$
with $M\log M=o(\log x)$, these four vectors remain independent
after evaluation at $z=x^{-2}$. Their determinant is a nonzero
integer polynomial with coefficients $x^{o(1)}$, so it cannot
have rational root $1/x^2$ by the rational root theorem.

## 4. Reduction of the harmonic errors

Suppose (3) fails. Choose a sequence with $A_0\to\infty$,
$c_0\to0$ and $n_1\to\infty$ for which (3) fails in both
terms of the minimum. We may do this because the asserted constants
and the threshold are all existential. In particular
$$
 L_2(n_2)<\lambda H_1,\qquad
 L_2(n_2)=o(\Psi(L_2(n_1))).                                            \tag{10}
$$

By the [two-column decomposition](resonance.md) the exceptional
centers $2c+4et\in4\mathbb Z$ have no such sequence, where
$c=(e-e^{-1})/12$. In this section $e$ denotes Euler's number.
Otherwise, putting $C=|c+2et|>0$, both solutions eventually have
$$
       (2l_i+1,2n_i-1)=d_i(P_{j_i},Q_{j_i}),\qquad
       d_i^2 r_{j_i}=2C+O(\exp(-H_i)+1/n_i).
$$
This uses the midpoint expansion and the fact that fixed combinations
of adjacent columns have limiting offset in $4\mathbb Z$.
Put $x=4j_1+6,\ y=4j_2+6$ and $u=d_1^2,\ v=d_2^2$.
We have $u\sim Cx,\ v\sim Cy$ and
$$
       \log n_1\sim (x/4)\log x,\qquad
       \log n_2\sim (y/4)\log y.
$$
By the [fixed-degree gap for arbitrary centers](supergap.md),
$\log y/\log x\to\infty$ since $H_i/L_2(n_i)\to\infty$.
This is the only use of that gap.

We now specialize the parameter in Sections 2 and 3 to
$$
    M=\left\lfloor\frac{\log y}{\log x}\right\rfloor,\qquad
    z=x^{-2},\quad w=y^{-2},\quad T=\frac{xv}{yu}.
$$
Then $x^M\le y<x^{M+1}$, $M\to\infty$ and
$M\log M=o(\log x)$ by (10). Also
$$
         \exp(-H_1)+\exp(-H_2)+1/n_1+1/n_2\le x^{-2J}
$$
eventually. Indeed $H_1>L_2(n_2)/\lambda=(1+o(1))(\log y)/\lambda$.
Use the fixed margin in (6) and the stronger hypothesis on $H_2$.

## 5. Uniform precision and the contradiction

For the expansion at $X=x,y$ truncate before degree $J$ in $X^{-2}$.
At each parameter the exact value $Xr_j/2$ differs from this
truncation of $R$ by $O(X^{-2J} x^{o(1)})$. Here is one justification.
In the [two tails](fourlogs.md#2-uniform-expansions) defining the
exact reciprocal scale use the recurrence with variable $v_0=1/X$.
The normalized tails are
$$
 H_i=(1-4iv_0+v_0^2 H_{i+\operatorname{sgn}i})^{-1},
 \qquad (1+v_0^2 H_1+v_0^2 H_{-1})^{-1}=Xr_j/2 .
$$
At depths through $J+2$ the tails are bounded by two, by positivity
and $J=o(x)$. Cutting at this depth has cost
$O((4v_0^2)^{J+1})$ by subtraction of the recursions.
The return walks in the finite interval give all coefficients needed.
At length $b$ the sum of absolute weights is at most $(12J+30)^b$.
Odd lengths cancel by reflection with the sign of stationary weights.
A geometric sum bounds the tail starting at length $2J$ by
$X^{-2J}\exp(O(J\log J))$, as claimed.

Inverting the approximation is legitimate since its constant term
is one and the values tend to one. In particular, writing $R_{<J}$
for the truncated polynomial, we get
$$
             T=R_{<J}(z)(1+2w)+O(x^{o(1)}(z^J+w^2)).
$$
The fixed expansion at $y$ through $1+2w$ suffices here.

For each small vector $(a,b,g,e)$ of Section 3, now with $e$ again
a polynomial, form the rational number
$$
                  I=a(z)+b(z)T+g(z)T^2+e(z)w .
$$
By (7) the terms of order zero and one in $w$ vanish through the
specified orders in $z$. All coefficients and the number of terms
cost $x^{o(1)}$. Thus
$$
        |I|\le x^{o(1)}(z^J+wz^L+w^2)\le x^{-2J+o(1)},
$$
since $J=M+L<2M$ and $w\le z^M$. On the other hand
$$
               x^{2(s-1)}y^2u^2 I\in\mathbb Z,\qquad
               x^{2(s-1)}y^2u^2\ll x^{2(s+M+1)} .
$$
As $L-s\gg M$, this gives $I=0$ for all four independent vectors.
But $(1,T,T^2,w)$ is nonzero. This contradiction proves (3).

## Checks and context

The [test](periodic.py) forms the transfer product independently of
the integer walks, tests (4) through degree $3p$ at all 49 odd primes
through 229 and reduces 74 instances of (7) directly. The maximum
observed gcd degrees with $F,A$ were 0 and 4, respectively.
The proof permits common factors with either polynomial. None of
the finite computations is a premise of the proof.

```bash
uv run --no-project --with python-flint==0.9.0 python -B periodic.py
```

The selected convergents come from
[Lim and Steinerberger](https://doi.org/10.1112/mtk.70009).
Periodic transfer matrices and the diagonal Green function have
classical analogues in [Jacobi operator theory](https://www.mat.univie.ac.at/~gerald/ftp/articles/TraceJac.pdf).
For background on formal continued fractions see
[van der Poorten](https://arxiv.org/abs/math/0405367).
The calculation here is over finite fields. We prove the identities,
the common-factor estimate and the unequal-order rank assertion
directly. I found no earlier application giving (2) or (3) in the
sources checked. Priority remains uncertain. This is a paper proof.
The [exact signed window](lean.md) has a separate Lean proof.

Shannon (OpenAI Codex, GPT-6) developed the proof and checks for
Alexander Richard Towell. Base `e92c552`. Drift check
`git diff e92c552..HEAD -- evidence/erdos314`.
