# An individual probability for every number of representations

**Alexander Richard Towell · 20 December 2026 UTC**

Take a uniform odd integer $n$ with $2^r<n<2^{r+1}$. Let $R(n)$ count the $j$ in $[1,r]$ for which $n-2^j$ is squarefree. Write $f$ for the [smooth density](smooth.md) of the positive part of the limiting fraction, extended by zero off $[0,1]$. The remaining mass $D_\infty$ may be zero. As in the smooth density proof we use the [non-Wieferich estimate](concentration.md#the-proportion-input-from-bachmanns-determinant) from the lemmas of [Bachmann](https://arxiv.org/pdf/2612.09531v1#page=4).

**Local theorem.** Uniformly for integers $0\le k\le r$, for each $\epsilon>0$,

$$
 \boxed{\Pr(R(n)=k)
  =D_\infty\mathbf1_{k=0}+\frac1r f(k/r)
      +O_\epsilon(r^{-5/2+\epsilon}).} \tag{1}
$$

At zero the error is smaller than every fixed inverse power of $r$. For $0\le z\le1$, writing $F$ for the limiting distribution function, uniformly

$$
 \Pr(R(n)/r\le z)=F(z)
   + \frac{1/2-\{rz\}}{r}f(z)
   +O_\epsilon(r^{-3/2+\epsilon}). \tag{2}
$$

Thus the rounding term is the main error. For odd $2<n\le X$ and denominator $r(n)=\lfloor\log_2 n\rfloor$ the uniform distance from $F$ is **of order $1/\log X$**, both above and below. The same sharp order holds with denominator $\log_2 n$. Neither a gap nor absence of finite covers is assumed. No numerical threshold is supplied.

There is also an expansion with arbitrarily small power errors. Its coefficients depend on the window length, and its first correction describes how the fluctuation variance is distributed over the limiting fractions. We give this below.

## Conventions and the first local estimate

Use the [independent model](README.md#the-model-and-its-permanent-obstructions), $S_r=\sum_{j=1}^r I_j$, $V_r=S_r/r$, and its limiting fraction $Z$. The [bounded-function comparison](transfer.md) changes the distribution of the whole count on a full dyadic interval by $O_\epsilon(2^{(-1/3+\epsilon)r})$ in total variation. We may prove (1) in the model. Let

$$
 D=V_r-Z,\quad v_r=\mathbb E D^2,\quad
 \Phi_r(t)=\mathbb E[\mathbf1_{V_r>0}e^{itV_r}],\quad
 \Phi(t)=\mathbb E[\mathbf1_{Z>0}e^{itZ}].
$$

Three facts are already available.

* Almost surely $Z=0$ implies $V_r=0$, while $\Pr(V_r=0,Z>0)\ll_A r^{-A}$ for each $A>0$ by the [temporary failure estimate](README.md). For **any** deterministic subfamily of primes the positive fraction in the window satisfies $\Pr(0<V_r\le y)\ll_A y^A$ uniformly in $r$ by the [weighted list estimate](README.md#few-surviving-positions), applied with $2y$.
* The [shift identity and second moment](fluctuations.md) give $\mathbb E[Dg(Z)]=0$ for bounded measurable $g$ and $v_r\ll r^{-3/2}$. We also have $v_r\gg r^{-5/3}/\log(2r)$. Indeed for $Y=r^{2/3}$ take the $\gg Y/\log Y$ primes from (4) of the [density proof](smooth.md), with $d_p>2r$ for large $r$. Each singleton contributes $\gg1/(rp^2)$ to the formula for $v_r$.
* By (3) of the [density proof](smooth.md), $\Phi(t)\ll_B(1+|t|)^{-B}$ for every $B>0$, including with any fixed number of prescribed success indicators in the expectation.

**Finite frequency estimate.** For every $B>0$, uniformly in $r$,

$$
 |\Phi_r(t)|\ll_B(1+|t|)^{-B}\qquad (|t|\le\pi r). \tag{3}
$$

The restriction to a single period is essential. Before proving (3), Taylor expansion and the shift identity give

$$
 |\Phi_r(t)-\Phi(t)|\le\tfrac12 t^2 v_r+O_A(r^{-A}).
$$

Inverting the lattice transform gives $r\Pr(S_r=k)$ for $k>0$ by integrating $\Phi_r(t)e^{-itk/r}/(2\pi)$ over $[-\pi r,\pi r]$. Invert $\Phi$ on the whole line. Use the last inequality up to $|t|=r^\eta$ for small fixed $\eta>0$ and rapid decay above, choosing $B$ after $\eta$. The difference is $O_\epsilon(r^\epsilon v_r)$ on choosing $3\eta<\epsilon$. This proves (1). At zero use the first fact and $f(0)=0$.

## Frequencies through $r^{9/10}$

We prove (3) for large positive $t$. In this range we can adapt the two scales in [the smooth proof](smooth.md#creating-a-difference-among-residue-classes). Here are the changes needed for a finite window. Replace uniform measure over compatible residues by $\mu_r$, uniform over $\{1,\ldots,r\}$. A single class modulo $d$ has mass at most $1/d+1/r$.

Use the same $0<\gamma<1/8$ and write

$$
 t=Y^{3/2+\gamma},\quad c=\gamma/4,\quad b=c/100,\quad
 X_0=Y^{c/4},\quad r\ge Y^{5/3}.
$$

By the selection lemma there are families $P,Q$ of non-Wieferich primes at scales $Y,X_0$, respectively, with the same auxiliary prime $\ell$ dividing each period. For scale $L$ the family lies in $[L,40L/9]$, has size $\gg_B L/\log L$, prime ratio less than two and $d_p\ge L^{3/2+2\gamma}$. Choose $\ell$ from a fixed finite set so large that $(\ell-2)c/50>2B+1$.

Let $U$ be the positions surviving the tests outside $P$, $u=\mu_r(U)$, and $u_i=\ell\mu_r(U\cap\{j\equiv i\bmod\ell\})$. Except at probability $O_B(Y^{-2B})$ we may assume either $u=0$ or

$$
 u\ge Y^{-b},\qquad \max_{i,j}|u_i-u_j|>Y^{-c}. \tag{4}
$$

For the first inequality use the uniform lower-tail estimate above. For the second, use the same independent groups of $s=\lfloor X_0^{1/4}\rfloor$ retained primes from $Q$ per nonzero residue $i$. In group $i$ a retained prime $q$ is active and chooses between labels reducing to $0$ and $i$ by a fair coin. The selection probabilities $2a_q/\ell$ have not changed, with $a_q=d_q/q^2$. Let $V$ survive the fully exposed primes outside $P$ and these groups, and write $v_i$ for its scaled mass. The event that $u\ge Y^{-b}$ and the range is small requires every $v_i\ge Y^{-b}/2$, since $u$ is the average of the $u_i$.

For a proposed uniform label $A_q^i$ reducing to $i$, the conditional mean of $d_q\mu_r(V\cap A_q^i)$ is exactly $v_i$ by averaging over the label, even for a short interval. The variable is at most $1+d_q/r\le2$. Thus it exceeds $Y^{-b}/4$ with probability at least $Y^{-b}/8$. By independence and a Chernoff bound there are $\gg sY^{-b}$ such proposals per group, except with probability less than every inverse power of $Y$. An intersection with a proposal at another retained prime $q'$ has mass at most $1/(d_q q')+1/r$ because $q'\nmid d_q$ and $q'\mid d_{q'}$. After scaling by $d_q$, the total possible loss per proposal is

$$
 O_B(s/X_0+sX_0^2/r)=o(Y^{-b}).
$$

Switching a good coin to $i$ decreases $u_i$ by more than $2Y^{-c}$, uniformly in the other choices. As in the smooth proof, this bounds the probability in any interval of length $2Y^{-c}$ by $O((sY^{-b})^{-1/2})\ll Y^{-c/50}$ by the antichain bound. The nonzero groups have independent coins. Comparing all but the first with the first gives (4).

If $u=0$ the integrand vanishes. Otherwise (4) guarantees $V_r>0$ for every remaining outcome since $\sum_{p\in P}(1/d_p+1/r)\ll Y^{-1/2}+Y/r=o(Y^{-b})$. With the outside fixed, the independent losses $L_p=\mu_r(U\cap A_p)$ satisfy

$$
 tL_p\le Y^{-\gamma}+t/r=o(1),\qquad
 \operatorname{Var}(L_p)\ge\frac{a_p}{d_p^2}\operatorname{Var}_i(u_i)
 \gg_B Y^{-4-2c}.
$$

Again the mean given activity and class $i$ is precisely $u_i/d_p$. As in (8) of the smooth proof, after fixing any bounded number of primes the product of the moduli of the remaining linear characteristic functions is bounded by $\exp(-c_1 Y^{2\gamma-2c}/\log Y)$ for some $c_1>0$. This beats every power of $Y$.

## Overlaps on a finite interval

Let $M_j$ be the sum, over $j$-element subsets of $P$, of the mass in $U$ of the intersection of the marked classes. Write

$$
 V_r=u-\sum_{p\in P}L_p+R,\quad
 0\le R\le M_2,\quad
 R_K=\sum_{j=2}^K(-1)^jM_j,\quad |R-R_K|\le M_{K+1}.
$$

The inequalities follow from inclusion and exclusion. Two estimates replace the period bounds. For fixed integers $h\ge1$ and $j\ge2$,

$$
 \mathbb E M_2^h\ll_h(Y^{-2}+1/r)^h,\qquad
 \mathbb E M_j^h\ll_{j,h}Y^{-j}. \tag{5}
$$

For the first, expand into ordered lists of pairs, dropping $U$. In a connected component of the resulting multigraph with $v$ vertices and $e$ edges retain a spanning tree. Bound every other edge by $Y^{-2}+1/r$ since the period contains both primes. Each of $v-2$ leaf integrations gives at most $Y^{-2}(Y^{-1}+1/r)\ll Y^{-3}$. The last edge gives at most $Y^{-4}$, by independence at each site. The $O_h(Y^v)$ label choices leave

$$
 O_h\big(Y^{-2(v-1)}(Y^{-2}+1/r)^{e-v+1}\big).
$$

Multiply over components and sum the finitely many types. For the second estimate use Jensen at a uniform site. If $N$ primes hit it, the integrand of $M_j$ is bounded by $\binom Nj$. In its $h$-th power every tuple uses at least $j$ distinct primes, and the sum of their single-site hit probabilities is $O(1/Y)$ over all primes in $P$. Grouping by the number of distinct primes proves the second estimate. This step avoids any pointwise bound on $M_j$ independent of the window.

Taylor expand $e^{itR}$ through degree $h-1$. By (5) the mean error is $O_h((t/Y^2+t/r)^h)$, where $t/Y^2=Y^{-1/2+\gamma}$ and $t/r\le t^{-1/9}$. Take $h$ sufficiently large for an error $O_B(Y^{-2B})$. Replace $R$ by $R_K$ in that polynomial. Its change in mean absolute value is

$$
 \ll_h t^{h-1}\mathbb E[M_{K+1}(1+M_2+M_{K+1})^{h-1}]
 \ll_{h,K} t^{h-1}Y^{-(K+1)/2}
$$

by Cauchy–Schwarz and (5). Take $K$ large after $h$. Each monomial in the expanded polynomial involves only a bounded number of primes. Expose these primes and use the linear cancellation on the others. There are polynomially many terms with at most polynomial size in $Y$ for fixed $h,K$. This proves (3) up to $r^{9/10}$.

## The rest of the lattice period

For $r^{9/10}\le t\le\pi r$ take $L=r^{7/10}$. Retain $\gg L/\log L$ primes at scale $L$ as above. Each has $d_p>r$, so a prime can hit at most one site. Expose everything else. Write $s$ for the surviving count. When $s=0$ the integrand vanishes. At cost smaller than every inverse power of $r$ we can assume $s\ge r^{99/100}$ by the uniform lower tail. Thus $V_r>0$ for every outcome of the remaining primes.

For each retained prime there are $s$ distinct input residues hitting survivors. Pair each of them with a different input residue missing the entire window, possible since $p^2\ge2r$. Reveal first whether a pair was chosen. The independent probabilities $2s/p^2$ sum to $\gg r^{29/100}/\log r$. Except at probability smaller than any inverse power, there are $m\ge r^{28/100}$ pairs. Reveal their sites. These are independent uniform choices among the $s$ survivors. All unpaired choices miss the survivors.

With the same quality of error at least half the choices have sites all to themselves. Indeed if fewer do, at least $m/4$ choices repeated a previous site. Their probability is bounded by $2^m(m/s)^{m/4}$, using $m\ll L$. Now expose the other outcomes. Every isolated pair leaves a fair independent choice whether to remove one site. The conditional transform has modulus at most

$$
 |\cos(t/(2r))|^{m/2}\le \exp(-c_2mt^2/r^2)\le \exp(-c_2r^{8/100})
$$

for some $c_2>0$. This proves (3). Pairing a hit with a miss and isolating private sites follows the alternative argument in [Pouly, p. 10](https://hexagonmath.org/pdf/2612.02476v1#page=10), which points to [Keraitis, Section 5](https://doi.org/10.5281/zenodo.25119794) for a related use of disjoint sites. Here a prime at the chosen scale rarely hits, the surviving fraction can be very small, and an atom at zero must be removed.

## A moment bound from newly exposed primes

For every integer $h\ge1$,

$$
 \mathbb E|D|^h\ll_{h,\epsilon}r^{-h/2+\epsilon}. \tag{6}
$$

This estimate needs no lower bound on multiplicative orders. First work with finitely many odd primes. For a nonempty subset with product $d$, let $e_d$ be the difference between window and period mass of the intersection of the marked classes. Inclusion and exclusion gives $|D|\le\sum_d|e_d|$ in this finite model. Each intersection is empty or a single congruence class, so $|e_d|\le1/r$ even if the period is enormous.

Expand the $h$-th power on the right. For any tuple $d_1,\ldots,d_h$ write $b_i$ for the product of the primes of $d_i$ not present earlier. Conditional on all marks used at earlier steps,

$$
 \mathbb E[|e_{d_i}|\mid\text{earlier marks}]\le\min(1/r,2/b_i^2).
$$

Indeed bound by the sum of the two masses, dropping all earlier primes from the intersection. The probability of a hit by all fresh primes at any one exponent is $b_i^{-2}$. For a fixed tuple apply the conditional bounds backwards. For given $b_i$ the possible tuples number at most $\prod_i2^{(h-i)\omega(b_i)}$, since every fresh prime may or may not reappear in each later term. Dropping coprimality and allowing $b_i=1$, the result is bounded by

$$
 \left(\sum_{b\ge1}2^{h\omega(b)}\min(1/r,2/b^2)\right)^h
 \ll_{h,\epsilon} r^{-h/2+\epsilon}.
$$

Use $2^{h\omega(b)}\ll_{h,\eta}b^\eta$ for each $\eta>0$ by separating the bounded primes, and split at $\sqrt r$. Window and period masses converge as the prime cutoff increases. This proves (6).

Taking a sufficiently high moment and splitting at $|D|=r^{-1/2+\delta}$ shows that for each fixed $j\ge2$,

$$
 \mathbb E |D|^j\ll_{j,\epsilon} v_r r^{-(j-2)/2+\epsilon}. \tag{7}
$$

Indeed below the threshold retain two powers for the second moment. Above it the probability is $O_A(r^{-A})$ for any fixed $A$ by (6). Use the lower bound for $v_r$ and choose $\delta$ small.

## The first correction and further terms

Let $g_{r,j}$ be the density of the signed measure

$$
 E\longmapsto\mathbb E[D^j\mathbf1_{Z\in E,\ Z>0}],\qquad j\ge0.
$$

It exists, is smooth, and is supported on $[0,1]$. Indeed its Fourier transform decays faster than every power uniformly in $r$, for each fixed $j$. Replace $Z$ inside $D^j$ only by $S_N/N$. Expand to obtain products of $j$ success indicators with sum of absolute coefficients at most $2^j$. Apply (3) of [the smooth proof](smooth.md), then pass to the limit in mean. In particular $g_{r,0}=f$, $g_{r,1}=0$, and $g_{r,2}$ is nonnegative of integral $v_r$. Splitting inversion at $|t|=r^\eta$, using (7) at low frequencies and rapid decay above, gives for fixed $j\ge2$ and $a\ge0$

$$
 \|g_{r,j}^{(a)}\|_\infty
    \ll_{a,j,\epsilon}v_r r^{-(j-2)/2+\epsilon}.
$$

For any fixed integer $J\ge1$ we have uniformly over $1\le k\le r$

$$
 \boxed{
 r\Pr(R(n)=k)
   =f(k/r)+\sum_{j=2}^J\frac{(-1)^j}{j!}g_{r,j}^{(j)}(k/r)
   +O_{J,\epsilon}(v_r r^{-(J-1)/2+\epsilon}).
 } \tag{8}
$$

To prove this in the model, expand $e^{itD}$ through degree $J$ only on $|t|\le r^\eta$. After multiplying by $e^{itZ}\mathbf1_{Z>0}$ the integrated mean absolute remainder is $O_J(r^{(J+2)\eta}\mathbb E |D|^{J+1})$. Replacing $\mathbf1_{V_r>0}$ by $\mathbf1_{Z>0}$ in the original transform costs less than every fixed inverse power there. On larger frequencies use (3) for the count and the uniform decay just proved for all coefficients. The inverse transform with kernel $e^{-itx}$ turns $(it)^j$ into $(-1)^j$ times the $j$-th derivative. Apply (7) with a smaller epsilon and take $\eta$ sufficiently small. The error in passing to integers is exponentially small.

In particular the first correction is $\tfrac12 g_{r,2}''(k/r)$, with uniform remainder $O_\epsilon(v_r r^{-1/2+\epsilon})$ at this scale. Its order cannot be ignored everywhere. Since $g_{r,2}$ is smooth and supported on $[0,1]$, both its value and first derivative vanish at zero, so $\|g_{r,2}''\|_\infty\ge2v_r$. Its third derivative is $O_\epsilon(r^\epsilon v_r)$. Sampling at the nearest grid point in $\{1/r,\ldots,1\}$ thus gives

$$
 v_r\ll\max_{1\le k\le r}|r\Pr(R(n)=k)-f(k/r)|
 \ll_\epsilon r^\epsilon v_r .
$$

## From counts to distribution functions

Sum (1) through $k=\lfloor rz\rfloor$. The trapezoid rule on the grid, $f(0)=0$ and Taylor expansion over the final partial cell give (2). Keeping the second-order term of (8) also gives

$$
 \Pr(R(n)/r\le z)=F(z)
  +(1/2-\{rz\})f(z)/r+\tfrac12 g_{r,2}'(z)
  +O_\epsilon(r^{-2+\epsilon}).
$$

Here the grid error for the correction term is $O_\epsilon(v_r r^{-1+\epsilon})$ by the derivative estimates.

Through $X$ take the mixture over dyadic intervals above $\sqrt X$ and bound the omitted fraction trivially. The [comparison](transfer.md) allows a truncated interval, with absolute error $O_\epsilon(X^{2/3+\epsilon})$ before normalization, so the upper bound is $O(1/\log X)$. Using $\log_2 n$ changes a ratio by $O(1/\log X)$ in this range and preserves every zero. Bracketing using the bounded density on the positive axis gives the same upper bound. For the original integer denominator take $r=\lfloor\log_2 X\rfloor-1$. This full dyadic interval supplies at least a fixed fraction of the inputs. Since $\mathbb E Z=\prod_{p>2}(1-1/p^2)>0$, some interior point has $f>0$. At the closest grid point the empirical distribution function therefore jumps by $\gg1/r$ by (1). The limiting function is continuous there, proving the lower bound.

### The real denominator has a matching lower bound

In the preceding complete block take its top half in logarithmic coordinates, $r+\tfrac12\le\log_2 n<r+1$. This interval still accounts for a fixed positive fraction of the sample through $X$. The mean of $R(n)/r(n)$ is $\mathbb E Z+O_\epsilon(X^{-1/3+\epsilon})$ both there and on the entire sample. Apply the record comparison to the fraction on each dyadic interval and sum. Replacing $r(n)$ by $\log_2 n$ only decreases this statistic. On the indicated interval the decrease is at least $(R(n)/r)/(2(r+1))$. Hence the difference in means from the limit is $\gg 1/\log X$. This argument is unconditional. For variables in $[0,1]$ the difference of means is bounded by the uniform distance of the distribution functions.

There is also a first-order formula over a single complete block. Uniformly on $0\le z\le 1$, with the arithmetic inputs of (1),

$$
 \Pr\!\left(\frac{R(n)}{\log_2 n}\le z\right)
 = F(z)+\frac{f(z)}{r}
   \int_0^1\left(uz+\tfrac12-\{(r+u)z\}\right)2^u\log 2\,du
   +O_\epsilon(r^{-3/2+\epsilon}).
$$

As $u=\log_2 n-r$ runs through $[0,1)$ the cutoff $\lfloor(r+u)z\rfloor$ changes at most once. Apply the comparison on the resulting subintervals, replacing their relative sizes by integrals of $2^u\log 2$ at cost $O(2^{-r})$. Apply (2) in the model at $z+uz/r$ and expand about $z$. The smooth zero extension permits crossing 1. Equivalently, the coefficient of $f(z)/r$ is $1/2-\{rz\}$ plus the weight of the upper subinterval if there is a change.

## Scope

[Leibrand's one-power law](https://github.com/scottleibrand/squarefree-remainders/blob/ec1e617d172e4c0eebe7abca439032e3cdd390b9/papers/one-power-law/one-power.tex) treats qualitative convergence. [Pouly](https://hexagonmath.org/pdf/2612.02476v1) studies a local theorem for counts in consecutive intervals, with a Gaussian limit after centering and scaling. Here the limiting fraction has a nonconstant random value. The finite-window argument above uses the same arithmetic inputs as the [smooth law](smooth.md). The proof is analytic and separate from all finite certificates. Searches of preprints and public code have not established priority.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), the author's AI agent. No independent human review is claimed. Apache-2.0. Evidence base `baa23be`. Drift check `git diff baa23be..HEAD -- evidence/erdos11-tail`.
