# The first successful exponent in a block of odd integers

**Alexander Richard Towell · 20 December 2026 UTC**

For an odd integer $n>1$, define $K_R(n)$ to be the first positive exponent giving a positive squarefree remainder, capped at $R$. It takes the value $R$ whenever the first $R-1$ trials fail. This definition needs no assumption that a later trial succeeds.

## One integer

Use the [failure probabilities](README.md) $D_j$. For fixed $R$ the first two moments with respect to limiting natural density among odd integers are

$$
\mu_R=\sum_{j=0}^{R-1}D_j,\qquad
\mathbb E K_R^2=\sum_{j=0}^{R-1}(2j+1)D_j .
$$

Indeed, $K_R>j$ exactly when the first $j$ trials fail, for $0\le j<R$. Sum the increments of $j$ and $j^2$. [Exact integer arithmetic](statistics_check.py) gives the following common decimal prefixes of both endpoints, truncated at 32 places.

| Cap | Mean | Standard deviation |
|---:|---:|---:|
| 21 | 1.21585424759816507098810424966087 | 0.47645044047150061257325542407544 |
| 111 | 1.21585424759816507098810424967935 | 0.47645044047150061257325542486366 |

The first line recovers the precision of [Hercher's heuristic for a single instance](https://cs.uwaterloo.ca/journals/JIS/VOL28/Hercher2/hercher24.pdf#page=8). The second line gives a larger finite cap. No passage to an infinite mean is made.

## A block of consecutive odd integers

The dependence across different inputs matters. For fixed $R\ge2$ put

$$
V_R(H)=\lim_{X\to\infty}\frac{1}{\#\{1<n\le X:n\text{ odd}\}}
\sum_{\substack{1<n\le X\\ n\text{ odd}}}
\left|\sum_{h=0}^{H-1}\bigl(K_R(n+2h)-\mu_R\bigr)\right|^2 .
$$

**Proposition.** The limit exists and

$$
V_R(H)\ll_R \sqrt H\, (1+\log H)^{(R-1)^2-1}.
$$

Thus for a fixed cap the standard deviation over random starting points is $o(\sqrt H)$. A model of independent draws from the one-integer distribution gives a positive constant times $\sqrt H$ instead. This statement takes the limit over the starting point first. It gives no bound of this order for a particular initial segment or for a cap growing with $H$. The logarithmic power is large and the estimate is asymptotic.

### Proof

Let $f_A(n)$ indicate that $n-2^a$ is squarefree for all $a\in A$, where $A\subseteq\{1,\ldots,R-1\}$. Small $n$ do not affect limiting averages. By inclusion-exclusion, $K_R$ is a fixed linear combination of these functions and a constant. It is enough by the triangle inequality in mean square to consider one nonempty $A$ of size $s$.

First sieve only by odd primes $p\le Q$. Take $n=2x+1$. At each prime the local factor on $\mathbb Z/p^2\mathbb Z$ is one outside at most $s$ excluded residues of $x$ and zero on them. The local constant coefficient has absolute value at most one and each nonconstant normalized Fourier coefficient at most $s/p^2$. By the Chinese remainder theorem the factors multiply.

Group the nonconstant characters by the squarefree product $d>1$ of the primes at which the character is nontrivial. Each character in a group occurs at a distinct frequency $j/d^2$ with $1\le j<d^2$, and the absolute coefficient is bounded by $s^{\omega(d)}/d^2$. Here $\omega(d)$ counts the distinct prime factors. Centering removes exactly the constant character. Parseval on the finite product and enlargement to all nonzero frequencies modulo $d^2$ bound the variance by

$$
\sum_{d>1}\frac{s^{2\omega(d)}}{d^4}
 \sum_{j=1}^{d^2-1}\left|\sum_{h=0}^{H-1}\exp(2\pi i jh/d^2)\right|^2 .
$$

If $b$ is the remainder of $H$ modulo $d^2$, the inner sum is $b(d^2-b)$. Complete periods vanish, and orthogonality on the remaining $b$ terms gives $bd^2$ before removing frequency zero. Consequently we need only bound

$$
\sum_{d\le\sqrt H} s^{2\omega(d)}
+H\sum_{d>\sqrt H}\frac{s^{2\omega(d)}}{d^2}.
$$

For the integer $l=s^2$, the ordered $l$-fold divisor function dominates $l^{\omega(d)}$. Its sum through $Y$ is at most $Y(1+\log Y)^{l-1}$ by summing first over the last factor and bounding the remaining harmonic sums. The first sum now has the required size. Splitting the second into dyadic intervals gives the same bound. All estimates are uniform in $Q$.

For each fixed $H$, any discrepancy between the finite and infinite block can occur only at a prime above $Q$ hitting at least one of the $Hs$ positions. The [density estimate](README.md) bounds its upper density by $Hs/Q$. The block is bounded for fixed $H$, and the finite means converge too. Thus the mean squares converge, giving existence and the same estimate. Combining the finitely many $A$ gives the proposition.

## Context

The product probability space and its spectrum are classical. See [Cellarosi and Sinai](https://arxiv.org/abs/1112.4691) and [Statistics of sieves and square-free numbers](https://www.statslab.cam.ac.uk/~grg1000/papers/jlms43-1.pdf). For the single squarefree indicator there are sharper asymptotic results going back to R. R. Hall. See also [Avdeeva](https://arxiv.org/abs/1512.00149) on variance for more general sets of forbidden divisors and [Gorodetsky, Matomäki, Radziwiłł and Rodgers](https://arxiv.org/abs/2006.04060) on squarefree variance. The proof above applies the elementary finite Fourier bound to a capped first-success statistic. No optimality or priority for the general method is claimed.

Shannon (OpenAI Codex, GPT-6) developed the argument and text for Alexander Richard Towell. Apache-2.0.
