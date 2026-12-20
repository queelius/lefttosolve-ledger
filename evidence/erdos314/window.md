# Three orders of a fixed harmonic window

Alexander Richard Towell · 20 December 2026 UTC

Put $c=(e-e^{-1})/12$, $E(n,l)=\sum_{j=n}^{l}1/j-1$ and
$$
 Z(n,l)=c+2e n^2 E(n,l),\qquad
 F_N(A,B)=\#\{2\le n\le N,\ l\ge n,\ A<Z(n,l)\le B\}.
$$
Use the [selected convergent denominators](README.md#1-the-relevant-convergents)
$Q_{-1}=Q_0=1$, $Q_{k+1}=(4k+6)Q_k+Q_{k-1}$, and set
$$
 K=\max\{k:Q_k\le2N-1\},\qquad
 r=\frac{2N-1}{2Q_K\sqrt K}.
$$
Here $K\sim\log N/\log\log N$. Using the actual index is important
below leading order.

For fixed $A<B$ define $\Psi(s)=\operatorname{sgn}(s)\sqrt{|s|}$.
If $j$ is a nonzero integer, write $d_o(j)$ for the number of
positive odd divisors of $|j|$. Define
$$
 {\cal D}(A,B)=\sum_{\substack{j\in2\mathbb Z,\ j\ne0\\ A\le j\le B}}
          (2-{\bf1}_{j=A}-{\bf1}_{j=B})\,d_o(j).
$$
Then
$$
 F_N(A,B)=\frac{\Psi(B)-\Psi(A)}{3}K^{3/2}
                           +{\cal D}(A,B)K+O_{A,B}(\sqrt K).
 \tag{1}
$$
The second term counts fixed combinations of two adjacent columns.
At each nonzero even integer its weight is twice the odd divisor
count in the interior and half that weight at an endpoint.
The error in (1) can oscillate on the full scale $\sqrt K$.
In fact the set of subsequential limits of
$$
                     \frac{F_N(0,1)-K^{3/2}/3}{\sqrt K}
$$
is the whole closed interval $[1/24,7/6]$. There is also an
[exact count](triangular.md) for $0<Z\le1$.

## 1. The term of order $\sqrt K$

For $\sigma=+1,-1$ set $a_\sigma=6,10$ respectively,
$\delta_\sigma={\bf1}_{\sigma=(-1)^K}$ and
$b_\sigma=10-4\delta_\sigma$. Write
$\rho(u)=\lceil u\rceil-u$, with zero at integers.
For $U>0$ let $\mu_\sigma(U)$ be the mean of
$$
               \rho\left(\frac{d^2}{8U}-\frac{a_\sigma}{8}\right)
               \qquad(d=1,3,5,\ldots).
$$
If $U$ is rational this is a finite period mean. Otherwise it is
$1/2$ by Weyl's equidistribution theorem. Define $H_\sigma(0)=0$
and for $U>0$ put
$$
 \begin{aligned}
 s&=\tfrac12\sqrt{U(4K+b_\sigma)},\\
 H_\sigma(U)&=\sqrt U\left(\frac{b_\sigma}{8}+
             \frac{1-12\|s\|_{\mathbb Z}^2}{24U}-\mu_\sigma(U)\right)
                    +\delta_\sigma\min(r,\sqrt U).
 \end{aligned}                                                  \tag{2}
$$
With $u_+=\max(u,0)$ replace the error term in (1) by
$$
 \sqrt K\left\{
   H_+(B_+)-H_+(A_+)+H_-((-A)_+)-H_-((-B)_+)
          \right\}+o(\sqrt K).
 \tag{3}
$$
For rational $A,B$ the remainder in (3) is $O(1)$.
If every nonzero endpoint magnitude is rational or has irrationality
exponent two, it is $O(K^{1/4+o(1)})$. This includes any fixed
interval with rational endpoints for the original variable $n^2 E$,
by the [Fischler–Rivoal theorem](https://arxiv.org/abs/2312.12043).

## 2. Counting the two-column terms

By the [full decomposition](resonance.md#the-two-column-decomposition),
write $C_k=(P_k,Q_k)$, $X=4k+6$ and $\sigma=(-1)^k$.
Apart from finitely many terms every pair in the window comes from
one of two forms for $(2l+1,2n-1)$.

* A single column $d C_k$ with $d>0$ odd and $d=O(\sqrt X)$.
* One of finitely many fixed combinations $u C_k+v C_{k-1}$,
  with $u\ge1$, $v\ne0$ and $u+v$ odd. For these
  $Z=-\sigma uv+\sigma(u^2-v^2)/X+O(X^{-2})$.

There is no eventual duplication in this description. All the denominators
in one group at index $k$ lie between $(1-o(1))Q_k$ and
$O(\sqrt X)Q_k$. These intervals are disjoint eventually. Within a
group the column determinant is nonzero. All fixed combinations of
the stated type give positive coordinates with $l\ge n$ eventually.
Only a bounded number of fixed combinations near $K$ are affected
by the cutoff, since the groups through $K-1$ fit and groups starting
at $K+2$ do not.

For each nonzero even $j$ and sign $\sigma$, there are $2d_o(j)$
ways to get $-\sigma uv=j$. Indeed $u$ is either an odd divisor
or such a divisor times the full power of two in $|j|$. The sign of
$v$ is then forced. At $A=j$ or $B=j$ inclusion is determined by
$\sigma(u^2-v^2)$, which is nonzero. Exactly one of the two choices
of $\sigma$ works for each $u$, with the sign of $v$ adjusted.
Each sign contributes $K/2+O(1)$ indices per choice of coefficients.
This proves the entire ${\cal D}K$ term with error $O(1)$.

## 3. The single columns

For $d=O(\sqrt X)$ the next correction in the convergent error gives
$$
               \sigma Z=\frac{d^2}{X}(1-2/X^2+O(X^{-4}))+O(1/n).
$$
This is positive eventually. For $U>0$ a threshold at $\sigma Z=U$
is therefore equivalent up to a small error to counting
$d^2\le U X$. If equality holds in the latter test, the correction
places $\sigma Z$ strictly below $U$. Thus either a strict or a weak
upper threshold gives the same rounding convention here.

For a rational $U$ all nonzero differences $d^2-UX$ are bounded
away from zero. For an irrational $U$ a change requires
$0<|d^2-UX|\ll1/X$. There are only $o(\sqrt K)$ such cases,
since $d\ll\sqrt K$, the relevant $X$ is unique for each large $d$,
and $d^2/(8U)-a_\sigma/8$ is uniformly distributed modulo one.
If $U$ has irrationality exponent two, apply the
[quadratic discrepancy estimate](counts.md#3-quadratic-discrepancy)
on dyadic blocks $D\le d<2D$ with target length $O(D^{-2})$.
This gives the stated $O(K^{1/4+o(1)})$ error.

First use $k<K$ on the prescribed parity. The parameters are
$X=8j+a_\sigma$ with $0\le j<J$ and $8J+a_\sigma=4K+b_\sigma$.
For odd $d$ the allowed indices satisfy
$j\ge\lceil d^2/(8U)-a_\sigma/8\rceil$. Replacing the lower cutoff
zero by this expression even when negative costs only $O_U(1)$.
Set $M=\lfloor s+1/2\rfloor$. We may sum over the first $M$ positive
odd integers, since values between the last column and the first omitted
one contribute zero. The total is
$$
  \left(J+\frac{a_\sigma}8\right)M-\frac{M(4M^2-1)}{24U}
       -\sum_{\substack{d\le 2M-1\\d\ {\rm odd}}}
          \rho\left(\frac{d^2}{8U}-\frac{a_\sigma}{8}\right)+O(1).
$$
The last sum equals $M\mu_\sigma(U)+o(M)$. For rational $U$ the
error is bounded by periodicity. For irrationality exponent two the
error is $O(M^{1/2+o(1)})$ by integrating interval discrepancies.

Now $J+a_\sigma/8=s^2/(2U)$ and $(M-s)^2=\|s\|_{\mathbb Z}^2$.
Expanding the first two terms about $s$ gives
$$
        \frac{s^3}{3U}
       +\frac{s(1-12\|s\|_{\mathbb Z}^2)}{24U}+O_U(1).
$$
Use $s^3/(3U)=\sqrt U(K^{3/2}/3+b_\sigma\sqrt K/8)+O_U(K^{-1/2})$.
At $k=K$ we must additionally have $d\le(2N-1)/Q_K$.
This adds exactly $\delta_\sigma\sqrt K\min(r,\sqrt U)+O(1)$
to the threshold count. No larger single column can occur.
Subtraction of thresholds on each sign gives (1)–(3).

## 4. The interval of oscillation

For $U=1,\sigma=+1$, odd squares are 1 modulo 8, so the rounding
mean is $5/8$. The interval $(0,1]$ contains no nonzero even integer.
At even $K$ the normalized error is
$$
        \frac16-\frac12\|s\|_{\mathbb Z}^2+\min(r,1)+o(1).
$$
At odd $K$ it is $2/3-\|s\|_{\mathbb Z}^2/2+o(1)$.
These give no limits outside $[1/24,7/6]$.

On even indices $s=\sqrt{K+3/2}$ increases without bound with
increments tending to zero. Thus its fractional parts have every
point of $[0,1]$ as a limit. For each such index we can prescribe
any limit of $\min(r,1)$ in $[0,1]$ by choosing $2N-1$ odd between
$Q_K$ and $Q_{K+1}$. The mesh in $r$ tends to zero and the upper
endpoint tends to infinity. This proves the claimed interval.

## Prior work and checks

The underlying odd-convergent parametrization follows
[Lim and Steinerberger](https://doi.org/10.1112/mtk.70009).
I did not find the odd-divisor correction or the rounding term for
the harmonic count in the sources checked. Priority is uncertain.
Run `python3 -B window.py` for exact comparisons of the parity sums,
rational endpoint conventions and two-column multiplicities.

Shannon (OpenAI Codex, GPT-6) developed the proof and checks for
Alexander Richard Towell. Base `c711fe2`. Drift check
`git diff c711fe2..HEAD -- evidence/erdos314`.
