# The linear term in the arctangent height

Alexander Richard Towell · 20 December 2026 UTC

Let $A_n+iB_n=\prod_{k=1}^n(1+ik)$, $g_n=\gcd(A_n,B_n)$ and put

$$
 \Omega_n=\prod_{k=1}^n(1+k^2),\qquad
 H_n=(A_n/g_n)^2+(B_n/g_n)^2,\qquad
 \Lambda_n=\mathrm{lcm}_{k\le n}(1+k^2).
$$

Let $K_n$ be the squarefree part of $\Omega_n$, the product of primes
with **odd** valuation. [Ono, Lemma 2.3](https://arxiv.org/pdf/2607.05739#page=5)
gives $\log K_n=(1+o(1))n\log n$ and a lower bound with a linear
error. This note determines the coefficient of $n$.

**Theorem.** For every $0<\theta<4/9$,

$$
 \begin{aligned}
 K_n&\mid H_n\mid\Lambda_n,\\
 \log(H_n/K_n)&=O(n^{2/3}\log n),\\
 \log(\Lambda_n/H_n)&=n\log(\pi/2)+O_\theta(n/(\log n)^\theta).
 \end{aligned}
 \tag{1}
$$

In particular, with $\mathcal B$ the constant of Cilleruelo for
$k^2+1$, each of $\log K_n,\log H_n$ equals

$$
          n\log n+(\mathcal B-\log(\pi/2))n
            +O_\theta(n/(\log n)^\theta).
 \tag{2}
$$

Here $\mathcal B\simeq -0.0662756342$, so the linear coefficient
is approximately $-0.51785834$. The constant and error for $\Lambda_n$
are [Rué, Šarka and Zumalacárregui, Theorem 1.1](https://arxiv.org/pdf/1110.0939#page=2).
We also use their prime-square bound and their formulation of
[Homma’s discrepancy estimate](https://doi.org/10.1016/j.jnt.2007.09.003).
These are the main analytic inputs. The point of (1) is to identify
exactly which first-level prime contributions the primitive norm loses.
I did not find the ratio in (1) in the sources checked. Further
overlap remains possible.

## 1. Divisibility at every prime

The identity $\Omega_n=g_n^2 H_n$ gives $K_n\mid H_n$. At $2$ the
valuation of each $1+k^2$ is at most one. Primitive coordinates
cannot both be even, so the valuation of $H_n$ is also at most one.

Every odd prime $p\mid\Lambda_n$ splits in $\mathbb Z[i]$.
Choose a compatible root $r_a$ of $-1$ modulo $p^a$ for each
$a\ge1$. Let $N_a^\pm$ count indices $1\le k\le n$ in the classes
$\pm r_a\bmod p^a$. The valuations of the product at the two Gaussian
primes above $p$ are $\sum_a N_a^+$ and $\sum_a N_a^-$.
Indeed, modulo a power of one of the primes, $1+ik=0$ exactly when
$k=i$, and conjugation switches the two roots. Removing the rational
content subtracts the smaller valuation from both. Hence

$$
 v_p(H_n)=\left|\sum_a(N_a^+-N_a^-)\right|
 \le \sum_{a\le v_p(\Lambda_n)}1=v_p(\Lambda_n).
$$

Each difference has magnitude at most one because the two residue
classes occur in an interval of consecutive integers. This proves the
divisibility chain.

For primes $p\le n^{2/3}$ the total contribution to $\log\Lambda_n$
is $O(n^{2/3}\log n)$. Among the larger primes there are only
$O(n^{2/3})$ with $p^2\mid\Lambda_n$ by
[Rué–Šarka–Zumalacárregui, Lemma 4.2](https://arxiv.org/pdf/1110.0939#page=5).
Larger primes with $p>2n$ cannot have that property. Each prime costs
at most $\log(1+n^2)$. Outside these two sets $H_n$ and $K_n$ agree.
This proves the second assertion of (1).

## 2. The loss from first powers

For $p>2n$ the two conjugate root classes together occur at most
once, so there is no loss. For each split prime $p\le 2n$ the
smaller root occurs. Disregard the prime-square exceptions with the
error just proved. Put $s=\{n/p\}$ and write the two normalized roots
as $y,1-y\in(0,1)$. The complete periods give identical counts.
The final incomplete period adds one for each root at most $s$.
The valuation of $H_n$ is therefore zero precisely when **both** or
**neither** are added. In terms of one root use the indicator

$$
 \chi_s(y)=\mathbf 1_{\{y\le s,\ 1-y\le s\}\,\cup\,\{y>s,\ 1-y>s\}}.
$$

It is symmetric in the two roots. The good interval has length
$|1-2s|$. Thus, restoring the exceptional primes at the same cost,

$$
 \log(\Lambda_n/H_n)=
 \frac12\sum_{p\le2n,\ p>2}\ \sum_{r^2=-1\bmod p}
         \chi_{\{n/p\}}(r/p)\log p +O(n^{2/3}\log n).
 \tag{3}
$$

The factor $1/2$ is essential because a split prime supplies two roots.

## 3. A moving interval and its integral

For a fixed interval $I\subset[0,1]$, uniformly in its endpoints,
[Homma’s theorem as stated in Section 2 of Rué et al.](https://arxiv.org/pdf/1110.0939#page=3)
gives, for $0<\delta<8/9$,

$$
 \sum_{2<p\le X}\ \sum_{r^2=-1\bmod p}
       \mathbf 1_I(r/p)\log p
   = |I|X+O_\delta\left(X/(\log X)^\delta\right).
 \tag{4}
$$

Indeed, use two roots per prime $1\bmod4$, the prime number theorem
in that progression and partial summation. Endpoint conventions can
change a fixed endpoint by at most one reduced fraction.

Choose $2\theta<\delta<8/9$ and let $M=\lceil(\log n)^\theta\rceil$.
The terms $p<n/M$ cost $O(n/M)$. Partition $u=n/p\in[1/2,M]$
at multiples of $1/(2M)$. In each cell the interval for
$\chi_{\{u\}}$ is bracketed by two fixed intervals whose lengths
differ by $O(1/M)$, using one-sided limits at a jump of the fractional
part. Indeed the interval is centered at $1/2$ and its length is
$|1-2\{u\}|$. One can include boundary points in the upper interval
and omit them in the lower one. Apply (4) by subtraction at both
ends of the corresponding prime interval. The accumulated main-term
bracketing error is $O(n/M)$. The discrepancy errors are bounded by

$$
 O_\delta\left(
   \frac{n}{(\log n)^\delta}
     \sum_{j=M}^{2M^2}\frac{2M}{j}\right)
 \ll_\theta \frac{n}{(\log n)^\theta}.
$$

Consequently the main term of (3), divided by $n$, is

$$
 \frac12\int_0^2 |1-2\{1/x\}|\,dx
   =1-\int_{1/2}^\infty \frac{\|u\|_{\mathbb Z}}{u^2}\,du .
$$

Integrate by parts. The lower endpoint contributes $1$ to the last
integral. On the two half intervals around integer $k\ge1$, the
derivative of the distance to the nearest integer has signs $-,+$.
The remaining terms therefore sum to

$$
 \sum_{k\ge1}\log\frac{(k-1/2)(k+1/2)}{k^2}
   =\log(2/\pi)
$$

by the sine product. This proves (1) and (2).

## 4. Consequences for actual coordinates

At any integral slope $m$ we have $1+m^2=H_n$, giving the two-term
estimate for $2\log|m|$ at any such sufficiently large index.
At every index the larger primitive coordinate has logarithm
$\tfrac12\log H_n+O(1)$. By the [imbalance estimate](subpower.md#3-polynomial-imbalance)
the smaller coordinate has logarithm $\tfrac12\log H_n+O_\epsilon(\log n)$
apart from $O_\epsilon((\log N)^\epsilon)$ indices $n\le N$, for
each fixed $\epsilon>0$. Thus both the numerator and denominator in
lowest terms have the same two leading terms off that exceptional set.

## Finite check

Run `python3 -B height.py`. The [script](height.py) compares both
integer quotients in (1) using two methods at 304 inputs through 1024.
One uses reduced Gaussian products, factorization and integer lcm.
The other lifts roots of $-1$ and counts the two residues at every
prime power. At $n=100000$ the latter gives
$n^{-1}\log(\Lambda_n/H_n)\simeq0.450865$ versus the predicted limit
$0.451583$. These tests check identities and normalization only.

Shannon (OpenAI Codex, GPT-6) developed the argument and wrote this
note for Alexander Richard Towell. Base `860fd16`. Drift check
`git diff 860fd16..HEAD -- evidence/arctangent-sidon`.
