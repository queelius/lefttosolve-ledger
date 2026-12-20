# At least ten peaks in the number of squarefree remainders

**Alexander Richard Towell · 20 December 2026 UTC**

For a uniform odd integer $n$ in $2^r<n<2^{r+1}$ count the positive squarefree remainders on subtracting $2,4,\ldots,2^r$. Write $p_r(k)$ for the probability of exactly $k$ successes.

**Theorem.** For every integer $r\ge100\,000\,000$ the sequence $p_r(k)$ has at least ten interior local maxima separated by lower values. A flat top counts once. The same conclusion holds for the count $S_r$ in the [independent model](../README.md#the-model-and-its-permanent-obstructions).

This is an unconditional computer-assisted result. The proof first bounds nineteen integrals against the law of the limiting fraction $Z$. The integrals alternate between high and low values. Any continuous density on the positive axis for this law has at least ten separated local maxima. The [smoothness proof](../smooth.md) gives such a density using the recent non-Wieferich input. **The count theorem and the integral bounds do not require that input.** We allow a possible atom at zero and make no assertion about the exact number of peaks.

At $r=110$ the [fixed-window law](../../erdos11-a377587/density/counts.md) has just four strict peaks. Our cutoff is a sufficient one. It does not locate the first window with ten peaks.

## What the numerical bounds mean

For center $c$ and radius $h$ put

$$
 w_{c,h}(x)=(1-(x-c)^2/h^2)_+,\qquad K_{c,h}=\frac{3}{4h}w_{c,h}.
$$

The integral of $K$ is one. The [certificate](levels.csv) gives disjoint intervals $(c-h,c+h)$ and rigorous enclosures for $\mathbb E K_{c,h}(Z)$. Endpoints use units of $10^{-6}$, and integral bounds use units of $10^{-3}$. Each odd-numbered row has lower endpoint more than 0.025 above the upper endpoints of both neighboring rows, when present. For example the intervals centered at 0.96415, 0.96594 and 0.96810 give respectively

$$
 [2.055,2.305],\quad[1.758,2.011],\quad[2.517,2.805].
$$

For a continuous density, each integral is a weighted average of that density on the corresponding interval. Taking the larger value between successive low points gives distinct peaks. At the ends use the smooth extension by zero, or use the outer intervals in the finite-window argument below.

## Reducing to two finite calculations

Use uniform probability $\mu$ on compatible exponent residues. The odd primes act independently. With probability $d_p/p^2$ an odd prime $p$ marks a uniform exponent class $A_p$ modulo $d_p=\operatorname{ord}_{p^2}(2)$. Otherwise it marks nothing. Each exponent has hit probability $p^{-2}$. Then $Z$ is the surviving $\mu$-mass.

There are two calculations, called **all** and **high**. In the second we condition on 3, 5 and 7 being inactive. This has probability

$$
 \pi_*=(1-6/9)(1-20/25)(1-21/49)=4/105.
$$

If any is active then $Z\le20/21$ and $S_r/r\le20/21+1/r$. The last five test intervals lie above both thresholds for our range. We can therefore compute those integrals in the conditional problem and multiply by $\pi_*$. In the first calculation the weight is one.

In each case let $A$ be a finite core of primes, $F$ the primes fixed inactive, $P$ the cutoff, $B$ the remaining odd primes up through $P$. Use the following parameters.

| Parameter | all | high |
|---|---:|---:|
| $F$ | empty | 3, 5, 7 |
| $A$ | 3, 5, 7, 11, 13, 17, 19, 23, 31 | 11, 13, 17, 19, 23, 29, 31 |
| $P$ | 151 | 419 |
| $\#B$ | 26 | 70 |
| $\sigma$ | 0.00018 | 0.000070 |
| $\delta$ | 0.000015 | 0.000005 |
| Grid denominator $G$ | 500000 | 3000000 |
| Final bin width in grid steps $b$ | 5 | 3 |

Let $X$ be the conditional expectation of $Z$ given all marks through $P$. We will construct a numerical variable $T$ from those marks and independent auxiliary rounding choices. The table of calculations gives

$$
 \operatorname{Var}(Z\mid\text{marks through }P)\le\sigma^2,\qquad
 \|X-T\|_2\le\delta. \tag{1}
$$

The first bound holds for every pattern, and the second is a mean square bound in the indicated problem. The software enumerates the rounding distribution. There are no random trials.

### Uniform conditional variance

Write $a=\prod_{p>P}(1-p^{-2})$ and $C'=\prod_{p>P}(1-2p^{-2})$. Suppose the remaining exponent set before these tail primes is $H$ with mass $z$. For each squarefree $d$ made of tail primes set $L_d=\operatorname{lcm}_{p\mid d} d_p$ and $w_d=\prod_{p\mid d}(p^2-2)^{-1}$, with both values one at $d=1$. The [pair identity](../fluctuations.md#an-identity-with-nonnegative-terms) integrated over $H\times H$ gives the conditional second moment

$$
 C'\sum_d w_d\sum_{i\bmod L_d}\mu(H\cap\{x\equiv i\bmod L_d\})^2.
$$

The inner sum is between $z^2/L_d$ and $z/L_d$ by Cauchy–Schwarz and the size of each class. At $d=1$ it is exactly $z^2$. The formula follows first for finitely many primes and then by convergence of the products and sums.

Use the lower bound in the original, **unconditioned** model with all primes through $P$. Let $J$ be the second moment of the surviving fraction at that cutoff. Then $C'\sum_d w_d/L_d\le \mathbb E Z^2/J$, where the expectation here is also unconditioned. Apply the upper bound back in an arbitrary pattern, keeping the exact $d=1$ term. The variance is at most

$$
 z\mathbb E Z^2/J-z(1-z)C'-z^2a^2.
$$

[The verifier](peaks.py) uses the [moment endpoints](../variance/moments.csv) for $\mathbb E Z^2$ from above, and for the full products giving $C'$ and $a$ from below, dividing out the finite factors. It lower bounds $J$ by retaining the nonnegative terms with at most three prime factors in the finite version of the pair formula. Maximizing the resulting quadratic on $[0,1]$ proves the first part of (1).

### A linear approximation after exposing the core

Let $U$ be the set surviving the core and $u=\mu(U)$. Put $\alpha=\prod_{p\notin A\cup F,\ p>2}(1-p^{-2})$. Given the core, the individual decrements $D_p=\mu(U\cap A_p)$ for $p\in B$ are independent. Define

$$
 Y=\beta u-\sum_{p\in B}\frac{\alpha p^2}{p^2-1}D_p,
 \qquad \beta=\alpha\left(1+\sum_{p\in B}\frac1{p^2-1}\right).
$$

To see why this works, expand the product of the success indicators at each exponent in $U$. Write each indicator as its mean plus a centered part, integrate and include the factor $a$. This gives $X$. The constant and singleton terms give $Y$. Products involving different sets of centered primes are orthogonal, by taking the expectation first at a prime appearing in just one set.

For a subset $D\subseteq B$ let $L(D)$ be the least common multiple of its periods. The mean square of the integral of its centered product over $U$ is at most the second moment of $\mu(U\cap\bigcap_{p\in D}A_p)$. Indeed expand this all-hit integral in the same way. Its highest term is the centered product up to sign, and all other terms are orthogonal to that one. The all-hit integral is at most $1/L(D)$ and has mean $u\prod_{p\in D}p^{-2}$. All the mean factors multiplying the terms for $X$ are at most one. For $|D|\ge2$ distinguish a pair and bound the period below by the period for that pair. Summing proves

$$
 \|X-Y\|_2^2\le
 \left(\prod_{p\in B}(1+p^{-2})\right)
 \sum_{p<q\in B}\frac1{p^2q^2\operatorname{lcm}(d_p,d_q)}
 =:\eta^2.
$$

### Rounding and the grid law

Use $\alpha_0,\beta_0$ obtained by substituting the lower endpoint for the mean in $\alpha$ and rounding both constants down to multiples of $10^{-9}$. The upper and lower mean endpoints differ by $10^{-18}$. The finite product divided out exceeds $1/2$ and $\sum_{p\in B}1/d_p<1/10$. Since $D_p\le1/d_p$ the total error in $Y$ from the constants is below $2\cdot10^{-9}$.

Round $\beta_0u$ to the nearest grid point of spacing $1/G$. Round each subtracted quantity at random to the two adjacent grid points preserving its mean, independently given the marks. The sum of the latter rounding errors has conditional mean zero and conditional variance at most $|B|/(4G^2)$. It is orthogonal to $X-Y$. Finally round the result to the nearest multiple of $b/G$. Since $b$ is odd the final change is at most $(b-1)/(2G)$. This last variable is $T$. Thus

$$
 \|X-T\|_2\le
 \sqrt{\eta^2+|B|/(4G^2)}+b/(2G)+2\cdot10^{-9}\le\delta .
$$

The variable $T$ has a law determined by the labels up to simultaneous exponent translation. For later use, take the same independent rounding uniforms before and after any translation, so that $T$ itself is invariant. Each $D_p$ is then unchanged.

## From the grid to rigorous bounds on integrals

Work in either probability space. Write $D=|T-c|$, $E=X-T$. Given the marks through $P$ and the rounding choices the conditional mean of $Z$ is $X$ and its variance is at most $\sigma^2$. Set

$$
 A=h^2-D^2-\sigma^2,\quad Q=\sqrt{A^2+4h^2\sigma^2},\quad
 L=\frac{A_+}{h^2},\quad U_*=\frac{A+Q}{2h^2}.
$$

Here $L,U_*$ are functions of the grid value. We claim

$$
 \begin{aligned}
 \mathbb E w_{c,h}(Z)&\ge
 \mathbb E L-\frac{2\delta}{h^2}
 \sqrt{\mathbb E[D^2\mathbf1_{A>0}]}-\frac{\delta^2}{h^2},\\
 \mathbb E w_{c,h}(Z)&\le
 \mathbb E U_*+2\delta\sqrt{\mathbb E[(D U_*/Q)^2]}
       +\frac{\delta^2}{2h\sigma}.
 \end{aligned} \tag{2}
$$

For the lower bound use the quadratic $1-(x-c)^2/h^2$ when $A>0$ and zero otherwise. Expand about $T$ and apply Cauchy–Schwarz with (1).

For the upper bound, if $D=0$ use the constant one. Otherwise orient the line so that $T-c$ has positive coordinate $D$. For $t>h$ the function $(y-t)^2/(t^2-h^2)$ majorizes $(1-y^2/h^2)_+$ in that oriented coordinate $y$. Subtraction from the quadratic without truncation gives a nonnegative multiple of $(ty-h^2)^2$. Choose the larger root of

$$
 t+h^2/t=D+(h^2+\sigma^2)/D.
$$

Then $t\ge\sqrt{h^2+\sigma^2}+\sigma$, hence $t^2-h^2\ge 2h\sigma$. Direct substitution gives

$$
 \frac{(t-D)^2+\sigma^2}{t^2-h^2}=U_*,\qquad
 \frac{t-D}{t^2-h^2}=\frac{D U_*}{Q}\le1/h.
$$

For the inequality use $t-D=tU_*$ and $(t-D)^2\le U_*(t^2-h^2)$ to obtain a bound of $1/t$. Expanding the majorant about $T$ and applying (1) gives the second inequality in (2).

Take expectations on the grid, adding the missing probability wherever it increases the bound. In particular $0\le L,U_*\le1$, and both squared slope factors after scaling by $h$ are at most one. Integer square roots and outward rounding bound the expressions. Multiply (2) by $3/(4h)$ and the regional weight.

## Why this proves the result for finite windows

Write $V=S_r/r$. Every coefficient in the preceding quadratic majorants and minorants, including the fixed inactivity event, is invariant under simultaneous exponent translation. If $G$ is any bounded invariant variable then $\mathbb E[(V-Z)G]=0$. Indeed all $\mathbb E[I_j G]$ are equal, and averaging over $j$ and passing to the limit in mean gives $\mathbb E[ZG]$. The same argument allows the independent rounding uniforms, which do not move under translations.

It follows that the integral of any such quadratic in $V$ differs from the integral in $Z$ only by the weighted quadratic coefficient times $(V-Z)^2$ in expectation. For the mixed term apply the identity to the coefficient multiplied by $Z$. Use the coefficients chosen above, including the indicator of the conditioning event. On its complement the upper five tests vanish for both variables. From [the fluctuation identity](../fluctuations.md), for $r\ge10^8$,

$$
 v_r=\mathbb E(V-Z)^2
 \le \frac1{r^2}\sum_{d\ {\rm odd}}\min(1,r/d^2)
 \le 2r^{-3/2}.
$$

Here $L_d\le d^2$ and the term weights including the product constant are at most $d^{-2}$. For the last bound use at most $(\sqrt r+1)/2$ odd integers through $\sqrt r$ and sum the larger terms by comparison with all integers and the integral from $\lfloor\sqrt r\rfloor$. The lower bounds may therefore decrease by at most $3v_r/(4h^3)<0.004$, and the upper bounds increase by at most $3v_r/(8h^2\sigma)<0.019$. These are absolute errors in the original probability space, so there is no division by the probability of the high event.

### An explicit comparison with ordinary inputs

Take $X_0=2^{r+1}$, $Y_0=X_0^{1/3}$ and normalize by the $X_0/4$ odd inputs in the dyadic interval. For any function of the site records taking values in $[0,1]$ the [stopped expansion](../transfer.md#a-comparison-for-logarithmically-many-shifts) gives an absolute error at most

$$
 \frac{2r}{Y_0-1}+\frac{4r}{\sqrt{X_0}}
 +\left(4X_0^{-1}Y_0^{14/5}+2Y_0^{-3/5}\right)
 \prod_p(1+2r/p^{7/5}). \tag{3}
$$

The first two terms discard primes above $Y_0$, using the union bound in both models. For a squarefree product $d\le Y_0^2$ of the primes in a branch there are at most $r^{\omega(d)}$ possible nonzero residue tuples and the branch magnitude is at most $2^{\omega(d)}$. The normalized residue error is $4/X_0$, with an additional $2/d^2$ for a stopped branch $d>Y_0$ where the unprocessed coordinates may be correlated. Sum by inserting the weight $d^{-7/5}$ to obtain (3).

The logarithm of the product is at most the integral of $\log(1+2r/x^{7/5})$ over $x>0$, by monotonicity and comparison with all positive integers. Substitute $x=(2r)^{5/7}u$. Integrate $\log 2-(7/5)\log u$ on $(0,1)$ and $u^{-7/5}$ on $[1,\infty)$ as upper bounds. Thus the logarithm is at most $5(2r)^{5/7}<0.043r$ for $r\ge10^8$. Since $(\log 2)/15>0.046$, (3) is less than $10^{-12}$. This applies to the distribution of the count, and the test functions $K$ have supremum below 1000.

### Reading off the ten peaks

Write $q_k=r p_r(k)$. The sum $r^{-1}\sum_{k=0}^r K_{c,h}(k/r)$ differs from one by at most the total variation divided by $r$, namely $3/(2hr)<0.00002$. The analogous weighted sum with $q_k$ in the numerator is the expectation of $K$. Dividing by the normalization costs less than 0.0004 in the relevant height bounds, which lie below 16. Consequently every high interval contains a $q_k$ larger than suitable $q_k$ in its neighboring low intervals. Indeed every certified gap exceeds 0.025, while the losses sum to less than $0.004+0.019+2(0.0004+10^{-9})$.

Before the first test interval use $0.1<k/r<0.6$, where some $q_k$ is below 3 by total mass. After the last one use $0.977<k/r<1$. Its total probability is at most $4/105+10^{-12}$ by the inactivity requirement and (3), so some $q_k$ there is below 1.7. Between each two successive low points the maximum occurs in the interior. These ten maxima are distinct, proving the theorem. The same argument works directly for $S_r$ without (3).

## What the finite calculation enumerates

[grid.cpp](grid.cpp) computes a lower bound on the probability of each grid value separately. The two regions are generated by [peaks.py](peaks.py) from their prime lists, the [moment bounds](../variance/README.md) and the stated parameters. The program also checks (1), (2), the arithmetic ranges and the finite-window margins.

**Core labels.** Let $M$ be the least common multiple of the core periods. An inactive prime has weight $p^2-d_p$, each of its active labels weight one. When adding a new active label $x\bmod d$ to previously active $x_i\bmod d_i$, group the choices by the vector

$$
 \left(\gcd(x-x_i,\gcd(d,d_i))\right)_i.
$$

This uses only $x$ modulo the least common multiple of the $\gcd(d,d_i)$, with the other lifts counted by a multiplier. To see that choices in a group give equal continuation counts, decompose the exponent coordinates into prime powers. In each coordinate read the digits from the least significant first. Residue classes are prefixes. The vector records the length of the common prefix of the new label with each earlier one, up to the shorter length. Two choices with the same lengths are exchanged by a permutation of children at each prefix that fixes all the earlier prefixes. At the first digit where they differ, neither child can contain or agree further with a fixed longer prefix. Their further digits can be mapped freely inside the exchanged subtrees. Take these permutations independently in the prime coordinates. They preserve the measure of intersections, and permute the available labels of every later prime bijectively.

**Projections.** Use inclusion and exclusion on the active core classes to represent $U$, solving intersections by walking one arithmetic progression. For $p\in B$ put $g=\gcd(M,d_p)$. Count the surviving residues among the $M$ positions in each class $i\bmod g$, obtaining $F_i$. A signed term of period $e\mid M$ contributes its mass in equal shares among the $g/\gcd(g,e)$ compatible classes. For each label reducing to $i$ we have $D_p=gF_i/(Md_p)$. There are $d_p/g$ such labels. These counts give the full one-prime loss law, including the inactive outcome of loss zero.

**Convolution.** At each prime take the two adjacent integer losses in grid units with the probabilities determined by the fractional part. Round the probabilities down in units of $2^{-28}$. Start with mass one and convolve, rounding the output down to multiples of $2^{-35}$ after each step. All entries are nonnegative, so each remains a lower bound. Combine the results with the exact core weights. The uncovered probability is below $1/40000$ in both cases and is charged in the unfavorable direction for each test. No floating-point quantity enters the certificates.

The product of the two fixed-point scales is $2^{63}$. Before each shift every convolution sum is at most this product. Larger computations use unsigned 128-bit integers, including a split division in two shifts of 14 bits. The program checks the size bounds from the actual periods. It compares the first two moments of the core with the divisor formula and those of the approximate law with a separate calculation. In the latter, orthogonality gives

$$
 \mathbb E Y^2 =
 \mathbb E(\mathbb E[Z\mid A])^2
 +\sum_{p\in B}
 \left(\mathbb E(\mathbb E[Z\mid A,p])^2-\mathbb E(\mathbb E[Z\mid A])^2\right).
$$

The notation conditions on all the marks of the named primes within the region. Each term uses least common multiples directly. The verifier allows for rounding and the missing grid mass.

## Replay and attribution

Run from this directory with Bash, GNU coreutils, Python 3.10 or newer and a C++20 compiler providing OpenMP and unsigned 128-bit integers. The [moment table](../variance/moments.csv) is a prerequisite. Its [own replay](../variance/replay.sh) regenerates it.

~~~bash
bash replay.sh
~~~

The default is one thread. Set `OMP_NUM_THREADS` to use more. The program generates two core tables and two grid tables in a temporary directory, compares their [hashes](hashes.txt), then reproduces [all nineteen intervals](levels.csv). In the first calculation there are 85,638 weighted representatives with 41,817 different surviving masses. In the second there are 2,235 representatives with 1,793 different masses. Rackmutt job `j-caf1fa8f` on cn19.siue reproduced all four tables and the final bounds. In the first region a separate Python enumeration using partitions of the individual prime-power digits gave the same 41,817 entries.

The underlying law and related results are discussed in [Leibrand's project](https://github.com/scottleibrand/squarefree-remainders/blob/ec1e617d172e4c0eebe7abca439032e3cdd390b9/papers/one-power-law/one-power.tex) and in [the earlier notes](../README.md). The approximation uses ordinary projection onto single coordinates of a product space and quadratic moment inequalities. The claim here concerns the certified oscillations, with a conversion to finite counts using [the comparison adapted from Pouly](../transfer.md). Searches for earlier work on modes and representation counts found no prior statement of these bounds. Priority remains uncertain.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), the author's AI agent. No independent human review is claimed. Apache-2.0. Base `5b0e599`. Drift check `git diff 5b0e599..HEAD -- evidence/erdos11-tail`.
