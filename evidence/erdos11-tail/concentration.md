# A quantitative distribution law for squarefree remainders

**Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6) · 20 December 2026 UTC**

For a stronger conclusion by a different method see the [smooth density proof](smooth.md). The argument below also supplies its determinant calculation.

Let $Z$ be the [limiting fraction of successful positive powers](transfer.md#moments), with its possible atom at zero. We use the following arithmetic input, deduced below from Bachmann’s recent preprint.

> **(NW)** A positive lower proportion of primes $p$ satisfy $2^{p-1}\not\equiv1\bmod p^2$.

[David Martinez's project](https://github.com/davidamartinez/non-wieferich-density/tree/92cab52cc817d28910149a2696a3158f805a257d) reports a Lean proof of a stronger explicit proportion, based on [Henrik Bachmann](https://arxiv.org/abs/2612.09531). That project requests independent review. The short deduction below uses only Bachmann's three determinant lemmas and standard prime number theorems. No density assumption on primitive roots or on finite covering systems is required.

**Result.** Uniformly for real $z$ and $0<h<1/2$,

$$
\Pr(0<Z,\ |Z-z|\le h)\ll h^{1/16}\sqrt{\log(2/h)}.
\tag{1}
$$

In particular the distribution away from zero has a quantitative modulus of continuity. If $F_X$ is the empirical distribution function of $R(n)/\lfloor\log_2 n\rfloor$ for odd $2<n\le X$, and $F$ is the distribution function of $Z$, then for any $\epsilon>0$,

$$
\sup_z|F_X(z)-F(z)|
\ll_\epsilon (\log X)^{-1/22}(\log\log X)^{5/11+\epsilon}.
\tag{2}
$$

The [19 December paper in Scott Leibrand's repository, section 2](https://github.com/scottleibrand/squarefree-remainders/blob/ec1e617d172e4c0eebe7abca439032e3cdd390b9/papers/one-power-law/one-power.tex) already proves no positive atoms and uniform convergence under the same prime input. Its argument uses the fluctuation in how many primes are active. When 2 generates the units modulo $p^2$, a prime is active with probability $1-1/p$, and this source of fluctuation can be small. For those primes we use **intersections of even and odd classes** and the [Meka–Nguyen–Vu polynomial concentration theorem, Theorem 1.6](https://theoryofcomputing.org/articles/v012a011/v012a011.pdf#page=3). The [variance formula](fluctuations.md) then supplies the finite-window estimate.

## The proportion input from Bachmann's determinant

Here is a short deduction from [Bachmann, Lemmas 2–4 and section 4](https://arxiv.org/pdf/2612.09531v1#page=4). We include it to specify the external input for (1). For every large $x$ the interval $(9x/40,x]$ contains at least

$$
\left(\frac1{80}-o(1)\right)\frac{x}{\log x}
$$

non-Wieferich primes. The sharper **cumulative** lower bound in [Martinez's manuscript](https://github.com/davidamartinez/non-wieferich-density/blob/92cab52cc817d28910149a2696a3158f805a257d/Paper/main.tex) uses an extension to primes where the matrix has poles. Its introduction points out the numerical gap in Bachmann's proof. No novelty is claimed for the positive proportion.

If every prime $q\equiv1\bmod 24$ in $(9x/10,x]$ is non-Wieferich, the [prime number theorem in progressions](https://math.colorado.edu/~rohi1040/expository/analytic.pdf#page=33) gives the bound, since $\varphi(24)=8$. Otherwise choose a Wieferich prime $q=24m+1$ there. For this $q$, Bachmann's integral matrix $A_m$ has nonzero determinant with

$$
\log|\det A_m|\le (13+o(1))m^2.
$$

For **each** Wieferich prime $6m<p<24m$ the rank bound in that paper implies $v_p(\det A_m)\ge(24m-p)/12-1$. These conclusions only require $q$ and the particular prime $p$ to be Wieferich. The prime number theorem and partial summation give

$$
\sum_{6m<p<24m}\frac{24m-p}{12}\log p
=\left(\frac{27}{2}+o(1)\right)m^2.
$$

The total cost of the subtracted ones is $O(m)$. Thus the non-Wieferich primes in this interval carry at least $(1/2-o(1))m^2$ of the displayed weight. Each contributes at most $(3m/2)\log x$. Their number is at least $(1/3-o(1))m/\log x\ge(1/80-o(1))x/\log x$. The interval of primes counted lies in $(9x/40,x]$, since $p>6m$ implies $p>q/4$. This proves the stated input using the determinant estimates of the preprint. In particular it permits $F_0=40/9$ below.


## Preparations

Independently at each odd prime let $I_p$ denote activity, with $a_p=\Pr(I_p=1)=d_p/p^2$ and $d_p=\operatorname{ord}_{p^2}2$. On activity one exponent class is marked uniformly modulo $d_p$. Here $I_p$ refers to a prime, not an exponent. Use $\mu$ for the uniform measure of exponent classes and their intersections. One can compute it in a common period for finite lists, then take decreasing limits for surviving sets with infinitely many tests. Equivalently, take compatible uniform residues of an exponent modulo $1!,2!,3!,\ldots$ by choosing a uniformly random lift at every step. Then $Z$ is the measure of the exponents that avoid all the marked classes.

For **any** subfamily of primes, the surviving fraction $U$ satisfies

$$
\Pr(0<U\le u)\ll_A u^A
\quad(A>0).
\tag{3}
$$

The [weighted-list proof](README.md#few-surviving-positions) for positive window fractions is uniform over subfamilies, since dropping primes can only decrease the ordered symmetric sum. Pass to the limiting law using the open interval $(0,2u)$. This explains why zero is kept separate.

It suffices to prove (1) for small $h$ and $0\le z\le1$, by projecting the center to $[0,1]$. If $z<h^{1/1000}$, (3) suffices. Otherwise $h<z/2$ for sufficiently small $h$. Fix $F_0>1$ large enough that (NW) and the prime number theorem give $\gg Y/\log Y$ non-Wieferich primes in $[Y,F_0Y]$ for every large $Y$. Set

$$
Y=\left(\frac{z}{128 F_0^4 h}\right)^{1/4}.
$$

Thus $z\gg Y^{-4/999}$, $h\asymp zY^{-4}$ and $\log Y\asymp\log(1/h)$. As in the [variance lower bound](fluctuations.md#lower-bounds-with-arithmetic-inputs), we may discard the primes with order below $c\sqrt Y$ modulo $p$, for a sufficiently small constant $c>0$. Still $\gg Y/\log Y$ primes remain with $d_p\ge cY^{3/2}$. At least half are in one of the following two cases.

## Many primes with a proper subgroup

Suppose $J$ contains $\gg Y/\log Y$ such primes with $d_p<p(p-1)$. Then $a_p\le1/2$ and

$$
V=\sum_{p\in J}a_p(1-a_p)\gg Y^{1/2}/\log Y.
$$

Let $E=\mathbf1_{\{|Z-z|\le h\}}$ and $H=\mathbf1_{\{Z\ge z-h\}}$. We adapt the activity argument in the cited paper. Condition on every prime except $p$. Write $v$ for the surviving measure with $p$ inactive. The possible active labels remove amounts in $[0,1/d_p]$ of sum $v$. When $|v-z|\le h$, a fraction at least $z/2$ of them remove more than $2h$. Indeed if the fraction is $b$, then $v\le b+2hd_p$ and $h(1+2d_p)\le z/2$ for large $Y$. Activating $p$ never increases $H$, so

$$
\mathbb E[H(a_p-I_p)]\ge
\tfrac z2\,\mathbb E[E a_p(1-I_p)] .
\tag{4}
$$

To keep the estimate uniform near the origin, write $H=\mathbf1_{\{Z>0\}}-\mathbf1_{\{0<Z<z-h\}}$. The first indicator changes on activation only if $0<v\le1/d_p$. By (3), its covariance with $a_p-I_p$ has magnitude $\ll a_p/d_p=1/p^2$. These contributions sum to a bounded quantity. The second indicator has probability $O(z^4)$ by (3), so its contribution after summation is $O(z^2\sqrt V)$ by Cauchy–Schwarz. Finally

$$
\sum_{p\in J}a_p(1-I_p)=V+\sum_{p\in J}a_p(a_p-I_p).
$$

The last sum is centered with variance at most $V$, and $\Pr(E=1)\ll z^4$. Summing (4) therefore gives

$$
\Pr(E=1)\ll (zV)^{-1}+zV^{-1/2}
\ll z^{1/16}Y^{-1/4}\sqrt{\log Y}.
$$

The last inequality uses $z\gg Y^{-4/999}$. This is (1).

## Many primes with maximal order

Now $\gg Y/\log Y$ primes in the interval have $d_p=p(p-1)$. Put $G=(\log Y)^4$ and $m=\lfloor Y^{9/16}\rfloor$. Choose $m$ disjoint pairs $(p,q)$ of them with $\gcd(d_p,d_q)\le G$.

To see that this is possible, there are $O_{F_0}(Y)$ ordered pairs with $p\mid q-1$ or $q\mid p-1$. For the rest the gcd is $\gcd(p-1,q-1)$. The number of bad pairs is bounded by

$$
O_{F_0}\left(Y+\sum_{G<g\le F_0Y}(Y/g+1)^2\right)
=o(Y^2/\log^2 Y).
$$

Deleting $2m=o(Y/\log Y)$ primes still leaves more pairs than this, so greedy selection works.

Let $J$ consist of the $2m$ selected primes. Condition on all other primes, with surviving set $U$ of measure $u$. Only $u\ge z-h\ge z/2$ need be considered. For each $p\in J$ independently draw its activity and two independent residues, one uniform among its even exponent classes and the other uniform among its odd classes. On activity choose between them by an independent fair sign $\xi_p$. Otherwise the marked set is empty. This samples the required distribution, since every $d_p$ here is even. Let $A_p$ be the chosen set, and put

$$
Q=u-\sum_{p\in J}\mu(U\cap A_p)
+\sum_{\{p,q\}\subset J}\mu(U\cap A_p\cap A_q).
$$

The Bonferroni inequalities give

$$
0\le Q-Z\le \sum_{\{p,q,s\}\subset J}\mu(U\cap A_p\cap A_q\cap A_s).
$$

For any fixed exponent, different primes hit independently with probabilities $p^{-2}$. Conditional on $U$, the expected right side is $O(m^3Y^{-6})$, so

$$
\Pr(Q-Z>h\mid U)\ll z^{-1}Y^{-5/16}.
\tag{5}
$$

With the activities and both possible labels exposed, $Q$ is multilinear of degree at most two in the independent signs. Use the same sign for even everywhere. For a selected pair write $B_{pq}$ for the sum of the two overlap measures obtained by taking both even or both odd, and put $B_{pq}=0$ if either prime is inactive. Opposite parities are disjoint. The coefficient of $\xi_p\xi_q$ is therefore $B_{pq}/4$. By the Chinese remainder theorem and averaging over the still random activities and labels, conditional only on $U$,

$$
0\le d_p d_q B_{pq}\le 2G,\qquad
\mathbb E[d_p d_q B_{pq}\mid U]=4a_pa_qu\ge 2u
$$

for large $Y$. The mean follows by fixing an exponent in $U$. In its parity the two labels match with probabilities $2/d_p$ and $2/d_q$ when active. Thus $d_p d_q B_{pq}\ge u$ has probability at least $u/(2G)$. The events for our disjoint pairs are conditionally independent. Except with probability $\exp(-\Omega(mz/G))$, at least $mz/(8G)$ coefficients on disjoint pairs are at least

$$
\frac{u}{4d_p d_q}\ge\frac{z}{8F_0^4Y^4}=16h .
$$

This probability estimate and (5) both average over the activities and the possible labels given $U$. After determining the coefficients we leave only the fair signs random. On the good event, the rank of $Q/(4h)$ in [Definition 1.5 and Theorem 1.6 of Meka, Nguyen and Vu](https://theoryofcomputing.org/articles/v012a011/v012a011.pdf#page=3) is at least $mz/(8G)$. The theorem bounds the probability of $Q$ lying in any interval of length $4h$ by

$$
O\left((mz/G)^{-1/2}(\log Y)^{C_0}\right)
$$

for an absolute constant $C_0$. We need an interval bound. For the separate question of exact point probabilities see also [Grebennikov](https://arxiv.org/abs/2610.08708). When $|Z-z|\le h$ and $Q-Z\le h$, we have $|Q-z|\le2h$. The last display, (5) and the bad-pair probability together are $O(z^{1/16}Y^{-1/4})$, using $9/32>1/4$, $5/16>1/4$ and $z\gg Y^{-4/999}$. This proves (1) also in this case.

## From local concentration to an empirical rate

Couple $Z$ and $S_r/r$ by using the same input residues. Almost surely $Z=0$ implies $S_r=0$, since the former event agrees with a finite cover up to null sets. Thus the difference between their distribution functions at any $z$ is at most

$$
\Pr(0<Z,\ |Z-z|\le h)+h^{-2}\mathbb E(S_r/r-Z)^2.
$$

Use (1), the [variance upper bound](fluctuations.md), and $h=(r\log(2r))^{-8/11}$. The result is $O_\epsilon(r^{-1/22}(\log(2r))^{5/11+\epsilon})$. Apply the [comparison for bounded functions](transfer.md#a-comparison-for-logarithmically-many-shifts) to each dyadic interval. The total absolute sieve error is $O_\epsilon(X^{2/3+\epsilon})$, and the inputs through $\sqrt X$ can be discarded. In the remaining range $r\asymp\log X$. After normalizing this gives (2). Replacing the integer denominator by $\log_2 n$ changes any individual ratio by $O(1/r)$ on a dyadic interval, preserves zeros and gives the same rate by (1).

The argument is analytic. A numerical error bound at a specified finite cutoff would also need explicit constants and a threshold in (NW). Priority for the bounds remains uncertain. Apache-2.0.
