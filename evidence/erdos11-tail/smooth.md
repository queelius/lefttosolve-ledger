# A smooth density for the positive representation fraction

**Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6) · 20 December 2026 UTC**

Subtract positive powers of two from an odd integer. How often is the remainder squarefree? In the [residue model](README.md#the-model-and-its-permanent-obstructions) write $I_j$ for success at exponent $j$, $S_r=I_1+\cdots+I_r$ and $Z$ for the [limiting fraction of successes](transfer.md). All probabilities in the proof refer to the residue model unless otherwise indicated.

**Result.** Using the [non-Wieferich proportion from Bachmann's determinant estimates](concentration.md#the-proportion-input-from-bachmanns-determinant), the law is

$$
D_\infty\delta_0+f(z)\,dz,\qquad f\in C_c^\infty(\mathbb R),\qquad \mathrm{supp}(f)\subset[0,1].
$$

Here $D_\infty$ is the probability of a finite cover. Whether it vanishes is open. In particular, the mass of the positive part in any interval of length $h$ is $O(h)$.

For odd $2<n\le X$ let $R(n)$ count the positive exponents giving positive squarefree remainders. For the empirical distribution function $F_X$ of $R(n)/\lfloor\log_2 n\rfloor$ and the distribution function $F$ of $Z$ we obtain

$$
\sup_z|F_X(z)-F(z)|\ll_\epsilon (\log X)^{-3/4+\epsilon}
\qquad (\epsilon>0).
\tag{1}
$$

The same rate holds for the denominator $\log_2 n$. No uniform gap, finite-cover hypothesis or primitive root conjecture is used. These are asymptotic results, without a usable numerical threshold.

An [extension to individual counts](local.md) improves (1) to the sharp order $1/\log X$ for the integer denominator and gives the same upper bound for the real denominator. It uses the transform estimates proved here and additional cancellation on a finite window.

The [19 December manuscript in Scott Leibrand's repository](https://github.com/scottleibrand/squarefree-remainders/blob/ec1e617d172e4c0eebe7abca439032e3cdd390b9/papers/one-power-law/one-power.tex) proves absence of positive atoms and uniform convergence using a non-Wieferich input. An [earlier estimate here](concentration.md) gives a power bound for intervals by separating proper subgroups from full orders. The following argument works for both at once. We use variation among residue classes and show rapid Fourier decay even after requiring success at several prescribed positions. The extra uniformity gives (1) by localizing the mean squared error. Publications and public code were checked for related arguments. We have not established priority.

## The transform to estimate

Let $\mu$ be uniform probability on compatible exponent residues. One may sample a uniform lift from modulus $j!$ to $(j+1)!$ at each step. At each odd prime $p$, independently, with probability $a_p=d_p/p^2$ mark one uniformly chosen exponent class $A_p$ modulo $d_p=\operatorname{ord}_{p^2}2$. Otherwise $A_p$ is empty. Thus each exponent is hit by $p$ with probability $1/p^2$, and $Z=\mu((\bigcup_p A_p)^c)$ by continuity from above. For any deterministic subfamily the surviving measure $u$ satisfies uniformly

$$
\Pr(0<u\le v)\ll_D v^D\qquad(D>0).
\tag{2}
$$

This follows by [sampling the positions still available](README.md#few-surviving-positions) and taking the weak limit on $(0,2v)$. In the full family $Z=0$ implies $S_r=0$ for all $r$ almost surely, by the finite-cover characterization.

Fix $m\ge0$ and let $W$ be the product of $m$ success indicators at arbitrary positive exponents. The empty product is one. We prove for every $B>0$, uniformly in the exponents,

$$
\left|\mathbb E[W\,\mathbf 1_{\{Z>0\}} e^{itZ}]\right|
\ll_{B,m}(1+|t|)^{-B}.
\tag{3}
$$

For $m=0$, Fourier inversion for finite measures gives the density above, with derivatives of every order by differentiation under the integral. Compact support follows from $0\le Z\le1$. Finite inclusion-exclusion gives the same smoothness for the positive submeasure selected by any prescribed finite pattern of successes and failures.

## A common divisor of many periods at two scales

Write $F_0=40/9$. For some fixed $0<\gamma<1/8$, every large $L$ admits $\gg L/\log L$ non-Wieferich primes in $[L,F_0 L]$ with

$$
d_p=p\,\operatorname{ord}_p2\ge L^{3/2+2\gamma}.
\tag{4}
$$

Here are details of the order cutoff. The determinant argument supplies a fixed positive proportion before the cutoff. The primes with $\operatorname{ord}_p2\le y=L^{1/2-\gamma}$ divide $\prod_{j\le y}(2^j-1)$ and so number $O(y^2/\log L)$ in the interval. Any further prime with order at most $z=L^{1/2+2\gamma}$ has $p-1$ divisible by a number in $(y,z]$. Apply Ford, [Theorem 1(v)](https://arxiv.org/pdf/math/0401223#page=5) and [Theorem 6](https://arxiv.org/pdf/math/0401223#page=12) with $x=F_0 L$ and shift $-1$. For $w=\log(z/y)/\log y=3\gamma/(1/2-\gamma)$ the number is

$$
\ll \frac{L}{\log L} w^{\delta}(\log(2/w))^{-3/2},
\qquad \delta=1-\frac{1+\log\log 2}{\log 2}>0.
$$

Indeed $y\le\sqrt x$ and $2y\le z\le y^2$ for large $L$. Choose $\gamma$ sufficiently small, then fix it. By a fixed subdivision we may also insist that all primes chosen at a scale have ratio less than two.

**Selection lemma.** Given any large constant $H$, there is a finite set of primes $\mathcal L$ above $H$ such that for any two sufficiently large scales one can choose the *same* $\ell\in\mathcal L$ and retain $\gg_H L/\log L$ of the primes at each scale with $\ell\mid d_p$.

To prove it, let $\eta>0$ be a lower bound for the fraction of primes in $[L,F_0 L]$ selected in (4) after subdivision. For fixed odd $\ell$, if $p\equiv1\bmod\ell$ but $\ell\nmid d_p$, then $2^{(p-1)/\ell}\equiv1\bmod p$. Apart from finitely many primes this forces complete splitting in $\mathbb Q(\zeta_\ell,2^{1/\ell})$. The degree is $\ell(\ell-1)$, since the two subfields have coprime degrees by Eisenstein and the cyclotomic degree formula. Complete splitting has relative density $1/(\ell(\ell-1))$ by the prime ideal theorem, also in each fixed-ratio interval. See [Moree, equations (6)–(7) and section 3](https://guests.mpim-bonn.mpg.de/moree/surva.pdf#page=7).

Take $\mathcal L$ with $\sum_{\ell\in\mathcal L}1/(\ell(\ell-1))<\eta/4$ and $\sum_{\ell\in\mathcal L}1/(\ell-1)>2\log(4/\eta)$. This is possible by convergence and divergence, respectively. For any subset $J\subseteq\mathcal L$ with at least half the latter sum, the proportion of all primes avoiding every $\ell\mid d_p$ for $\ell\in J$ is at most

$$
\prod_{\ell\in J}\left(1-\frac1{\ell-1}\right)
+\sum_{\ell\in J}\frac1{\ell(\ell-1)}+o(1)<\eta/2+o(1).
$$

The product is the proportion avoiding all the classes $1\bmod\ell$, by the prime number theorem in progressions. All moduli here are fixed and there are finitely many subsets. At either scale, the primes $\ell$ for which fewer than a fraction $\eta/(4|\mathcal L|)$ of all primes are both selected and have $\ell\mid d_p$ must therefore carry less than half the sum. Their union across two scales misses at least one $\ell$, proving the lemma.

## Creating a difference among residue classes

It suffices to take $t$ large and positive. Set

$$
 t=Y^{3/2+\gamma},\qquad c=\gamma/4,\qquad b=c/100,
 \qquad X_0=Y^{c/4}.
$$

Pick $H$ so large that $(H-2)c/50>2B+1$. Use the selection lemma for $Y$ and $X_0$. Call the large primes $P$ and the small ones $Q$. All constants below may depend on $B$, since $\ell$ ranges over a fixed finite set. Let $U$ be the exponents escaping all primes outside $P$, including the tests in $Q$. Put

$$
u=\mu(U),\qquad u_i=\ell\mu(U\cap\{k\equiv i\bmod\ell\}),\qquad 0\le i<\ell.
$$

We claim

$$
\Pr\!\left(u\ge Y^{-b},\ \max_{i,j}|u_i-u_j|\le Y^{-c}\right)\ll_B Y^{-2B}.
\tag{5}
$$

Partition $Q$ as evenly as possible into $\ell-1$ groups indexed by $1\le i<\ell$. For each $q$ in group $i$ expose whether it is active and its class reduces to $0$ or $i$. These independent events have probabilities $2a_q/\ell\gg X_0^{-1/2}$ by (4). The expected count in each group is $\gg X_0^{1/2}/\log X_0$. A Chernoff bound shows that, except with probability smaller than every inverse power of $Y$, each group contains at least $s=\lfloor X_0^{1/4}\rfloor$ such primes.

Retain the first $s$ qualifying primes of each group in a fixed order. Expose all tests outside $P$ except for these retained primes. Conditional on this information each retained prime in group $i$ can be sampled by independently choosing two uniform labels, one reducing to $i$ and one to $0$, then tossing a fair coin between them. Choices at different primes are independent. Let $V$ be the set surviving the fully exposed tests and define $v_i$ as for $u_i$. The event of (5) requires $v_i\ge u_i\ge u-Y^{-c}\ge Y^{-b}/2$ for all $i$, as the average of the $u_i$ is $u$. If this necessary condition on $V$ fails we are done.

For the proposed label $A_q^i$ reducing to $i$,

$$
0\le d_q\mu(V\cap A_q^i)\le1,\qquad
\mathbb E[d_q\mu(V\cap A_q^i)\mid V,\text{retained primes}]=v_i .
$$

Thus the probability of a value at least $Y^{-b}/4$ is at least $Y^{-b}/4$. Conditional on the exposure these events are independent, so a second Chernoff bound gives $\gg sY^{-b}$ good labels in each group except with probability $O_B(Y^{-2B})$. Indeed $sY^{-b}\asymp Y^{c/16-b}$.

Expose both labels, leaving the fair coins. For distinct retained $q,q'$ we have $q'\nmid d_q$ since $d_q\mid q(q-1)$ and the ratio of the two odd primes is less than two. Also $q'\mid d_{q'}$. Hence any two proposed classes at these primes have intersection of measure at most $1/(d_q q')$. The fraction of a proposed class at $q$ lost to all other selected labels, for any outcome of their coins, is at most $\ell s/X_0=o(Y^{-b})$. Switching a good coin from 0 to $i$ therefore decreases $u_i$ by at least

$$
\ell Y^{-b}/(8d_q)\gg Y^{-b}X_0^{-2}>2Y^{-c}
$$

for large $Y$. This inequality is uniform in the other choices.

Each $u_i$ for $i\ne0$ depends only on its own group's coins. Fix the coins at the other labels in that group, and let $k$ be the number of good coins. Outcomes putting $u_i$ in any interval of length $2Y^{-c}$ form an antichain. A uniform maximal chain of subsets meets it at most once, so its size is at most $\binom{k}{\lfloor k/2\rfloor}$. The conditional probability is $O(k^{-1/2})\ll Y^{-c/50}$. Expose group 1 and apply the bound independently to groups $2,\ldots,\ell-1$ with the interval centered on $u_1$. Our choice of $H$ gives (5). We never require independence from $u_0$.

## Cancellation from the large primes

We now condition on all primes outside $P$. If $u=0$ then $Z=0$. By (2) with sufficiently large $D$, and by (5), at a cost of $O_B(Y^{-2B})$ in (3) we can assume

$$
u\ge Y^{-b},\qquad \max_{i,j}|u_i-u_j|>Y^{-c}.
\tag{6}
$$

The remaining primes remove at most $\sum_{p\in P}1/d_p\ll Y^{-1/2-2\gamma}$ of the measure, so $Z>0$ for every outcome. All expectations for the rest of the transform argument are conditional on the fixed outside configuration.

Put $L_p=\mu(U\cap A_p)$. These variables are independent, $0\le t L_p\le Y^{-\gamma}$, and

$$
 \operatorname{Var}(L_p)\ \ge\
 \frac{a_p}{d_p^2}\operatorname{Var}_{0\le i<\ell}(u_i)
 \ \gg_B\ Y^{-4-2c}.
\tag{7}
$$

Indeed, conditional on activity and reduction to $i$, the mean deletion is $u_i/d_p$. Use the conditional variance formula, (6) and $a_p/d_p^2=1/(p^2d_p)\ge p^{-4}$.

Write $W_p$ for the indicator that this prime misses the $m$ prescribed positions. Then $W$ is an outside factor in $\{0,1\}$ times $\prod_{p\in P}W_p$. For an independent copy $L_p'$,

$$
1-|\mathbb E e^{-itL_p}|^2
=\mathbb E[1-\cos(t(L_p-L_p'))]\gg t^2\operatorname{Var}(L_p).
$$

The change from inserting $W_p$ is at most $m/p^2$ in the expectation. For any $J\subset P$ of bounded size, multiplication and $1+x\le e^x$ therefore give

$$
\prod_{p\in P\setminus J}|\mathbb E[W_p e^{-itL_p}]|
\le\exp\!\left(-c_1Y^{2\gamma-2c}/\log Y+O(m/Y)\right)
\tag{8}
$$

for some $c_1>0$ and large enough $Y$. The exponent uses $|P|\gg Y/\log Y$. This beats every power of $Y$, even after conditioning on any fixed number of the remaining labels.

## Preserving cancellation through overlaps

For $j\ge2$ let $M_j$ be the sum over all $j$-element subsets of $P$ of the measure of $U$ intersected with their marked classes. Any such intersection has measure at most $Y^{-j}$, since the common period is divisible by all $j$ distinct primes. Hence $M_j\ll_j1$ deterministically. For fixed exponent the hits are independent, so $\mathbb E M_j\ll_j Y^{-j}$. Write

$$
Z=u-\sum_{p\in P}L_p+R,\quad
0\le R\le M_2,\quad
R_K=\sum_{j=2}^K(-1)^j M_j,\quad
|R-R_K|\le M_{K+1}.
$$

These are the usual inclusion-exclusion bounds. A high moment estimate is essential since we multiply by $t$. For every fixed positive integer $k$,

$$
\mathbb E M_2^k\ll_k Y^{-2k}.
\tag{9}
$$

To see this, bound the pair intersections by dropping $U$. An ordered list of $k$ pairs forms a multigraph without loops. In a connected component with $v$ vertices and $e$ edges, keep a spanning tree and bound each of the other $e-v+1$ factors by $Y^{-2}$. Integrate out a leaf prime $p$ of the tree with neighbor $q$. The conditional mean of its factor is $p^{-2}\mu(A_q)\le Y^{-3}$. Do this $v-2$ times. The final edge has unconditional mean $p^{-2}q^{-2}\le Y^{-4}$. Allowing $O_k(Y^v)$ ways to label this component, the bound becomes

$$
O_k\!\left(Y^{v-2(e-v+1)-3(v-2)-4}\right)=O_k(Y^{-2e}).
$$

Disjoint components use independent labels. There are boundedly many graph types, proving (9).

Taylor expand $e^{itR}$ through degree $k-1$. By (9) the expected absolute remainder is $O_k(Y^{-k(1/2-\gamma)})$. Choose $k$ large enough for this to be $O_B(Y^{-2B})$. Replace $R$ by $R_K$ in the polynomial. The cost in expectation is $O_{k,K}(t^{k-1}Y^{-K-1})$ since both arguments are bounded in terms of $K$. Take $K$ sufficiently large after $k$.

Every expanded monomial now depends on at most $K(k-1)$ marked classes. There are polynomially many terms in $Y$ with polynomially bounded coefficients. Condition on the labels of that monomial and apply (8) to the remaining factors of $W e^{it(u-\sum L_p)}$. Thus the whole polynomial contribution is smaller than any inverse power. Removing the conditioning proves (3), since $t^B\le Y^{2B}$. This completes the smoothness proof.

## Localizing the squared error

Let $V_r=S_r/r$. The positive measure

$$
\nu_r(E)=\mathbb E[(V_r-Z)^2\mathbf 1_{\{Z\in E,\ Z>0\}}]
$$

has mass $\ll r^{-3/2}$ by the [fluctuation identity](fluctuations.md). Its Fourier transform is bounded by $O_B((1+|t|)^{-B})$ uniformly in $r$. Indeed, replace $Z$ only inside the square by $V_N$. Expanding the square gives products of two success indicators with sum of absolute coefficients at most four. Apply (3) with $m=2$, then use $V_N\to Z$ in mean. This explains the need for uniformity over the prescribed positions.

Fourier inversion, splitting the integral at $r^\epsilon$ and taking $B$ sufficiently large, bounds the density of $\nu_r$ by $O_\epsilon(r^{-3/2+\epsilon})$. In comparing distribution functions at $z$, zero contributes no discrepancy. The part with $0<Z$ and $|Z-z|\le h$ contributes $O(h)$ by the bounded density. Any remaining discrepancy requires $|V_r-Z|\ge|Z-z|$, and so costs at most

$$
\int_{|x-z|>h}\frac{d\nu_r(x)}{|x-z|^2}
\ll_\epsilon h^{-1}r^{-3/2+\epsilon}.
$$

Take $h=r^{-3/4}$. The resulting uniform error is $O_\epsilon(r^{-3/4+\epsilon})$. Use the [bounded-function comparison](transfer.md#a-comparison-for-logarithmically-many-shifts) on the dyadic intervals through $X$. The portion below $\sqrt X$ has negligible weight, the remaining intervals have $r\asymp\log X$ and the total unnormalized comparison error is $O_\epsilon(X^{2/3+\epsilon})$. This proves (1). The real denominator moves a positive value by $O(1/r)$ and preserves zeros. Bracket the distribution functions at positive arguments with the truncated lower endpoint $\max(0,z-O(1/r))$ and use boundedness of $f$.

The Fourier argument is a written proof. The distributional conclusions use the cited determinant estimates from a recent preprint. The Lean certificate for the temporary waiting-time bound has a different scope. Apache-2.0.
