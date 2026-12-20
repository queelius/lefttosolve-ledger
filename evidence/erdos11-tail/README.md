# Long waits for a squarefree remainder

**Alexander Richard Towell · 20 December 2026 UTC**

Try subtracting $2,4,8,\ldots$ from an odd integer. How frequently must we wait a long time for the first positive squarefree remainder? There may be a permanent obstruction, a finite collection of prime squares that excludes every exponent in its entirety. Whether such a collection exists is open. The **temporary** part of the waiting time has a tail smaller than every inverse power, unconditionally.

The [Lean proof](Temporary.lean) establishes the finite inequality behind this result. The [transfer argument](transfer.md) passes from random residues to integers and gives quantitative statements on the number of representations. The [table through 110](../erdos11-a377587/density/README.md) gives the unadjusted failure probabilities. It is not used in the proof.

## Results

All densities below are relative to odd integers. Write $D_r$ for the density with no successful positive exponent through $r$. Write $D_\infty$ for the density with no representation at all. Use natural logarithms except in $\log_2$.

1. **Temporary failure.** If $2^m\le r$, then
   $$
   0\le D_r-D_\infty
   \le (m+1)!\sum_{3\le p_1<\cdots<p_{m+1}}\frac1{(p_1\cdots p_{m+1})^2},
   $$
   with the sum over primes. Taking $m=\lfloor\log_2 r\rfloor$ gives
   $$
   D_r-D_\infty\le\exp\left(-\frac{\log r}{\log 2}
   \big(\log\log r+2\log\log\log r+O(1)\big)\right).
   $$
2. **Few representations.** Outside finite covering obstructions, the proportion of usable exponents has a lower tail of the same form, uniformly over the length of the window. In particular all inverse moments of the *positive* proportion are finite in the limit, with zero contributions assigned to empty windows.
3. **Ordinary integers.** For every fixed $A>0$ the number of odd $n\le X$ having no representation is $D_\infty X/2+O_A(X/(\log X)^A)$. Without a finite covering system, all but $O_{A,\eta}(X/(\log X)^A)$ odd integers have at least $(\log_2 n)^{1-\eta}$ representations, for every fixed $0<\eta<1$. Under the stronger uniform gap hypothesis of Granville and Soundararajan the [error becomes a power saving](transfer.md#the-uniform-gap-hypothesis) for a linear number of representations.

None of these conclusions proves that $D_\infty=0$ or that every sufficiently large odd integer has a representation. The quantitative estimate in 1 and the sampling lemma in 2 are the main points. See the prior results and qualifications below.

## Long waits including permanent obstructions

For an empty window the [rate calculation](rates.md) gives another unconditional statement,

$$
\lim_{r\to\infty}\frac{\log(1/D_r)}{r\log r}=\rho,
$$

where $\rho$ is the infimum of the uncovered fraction in a period over all finite choices of classes, one per odd prime. This coefficient can be zero. Positivity is precisely the uniform gap conjecture. The argument also gives the rate for at most $\lambda r$ survivors and the cost in primes and in modulus to force such an event. An extra tail hypothesis on multiplicative orders yields the terms through order $r$. That refinement uses a [comparison of interval and period densities](intervals.md) for unions of congruences.

## How fast the representation fraction settles

The [fluctuation identity](fluctuations.md) gives, without hypotheses,

$$
\mathbb E (S_r-rZ)^2\ll_\epsilon \sqrt r\,(\log(2r))^{-1+\epsilon}
$$

about the **random** limiting level $Z$. A [finite computation with explicit tail bounds](variance/README.md) gives $\operatorname{Var}(Z)=0.00589862842772\ldots$ and encloses the first 110 fluctuation variances. Twice differentiable tests with bounded second derivative, and all fixed inverse moments on the positive part, have quantitative convergence rates.

The [positive part of the limiting law has a smooth density](smooth.md), using the [determinant estimates in Bachmann's recent preprint](https://arxiv.org/pdf/2612.09531v1#page=4). The law may also have an atom at zero. A [local limit theorem](local.md) now gives the probability of **exactly** $k$ successes for each positive $k$ in a dyadic interval. It is $f(k/r)/r+O_\epsilon(r^{-5/2+\epsilon})$ uniformly in $k$, with $f$ the smooth density and $r$ the number of available exponents. The first correction uses the distribution of the fluctuation variance over limiting fractions. For odd inputs through $X$ with denominator $\lfloor\log_2 n\rfloor$ or $\log_2 n$ the uniform error of the distribution function has order $1/\log X$. The leading term in a single dyadic interval is a rounding effect.

The [ten-peak theorem](modes/README.md) gives an unconditional shape result. On every full dyadic interval with at least $10^8$ available exponents the distribution of the number of successes has ten or more interior peaks separated by lower values. The calculation uses [nineteen weighted averages](modes/levels.csv) with certified gaps. The [fixed-window calculation](../erdos11-a377587/density/counts.md) gives four peaks at length 110.

The [19 December paper in Scott Leibrand's repository](https://github.com/scottleibrand/squarefree-remainders/blob/ec1e617d172e4c0eebe7abca439032e3cdd390b9/papers/one-power-law/one-power.tex) already proved qualitative convergence and absence of positive atoms under a non-Wieferich input. Our [earlier interval estimate](concentration.md) uses its activity argument for primes with a proper subgroup and pairs even and odd classes for the maximal-order case.

## The model and its permanent obstructions

Independently at each odd prime $p$ choose a uniform $x_p\bmod p^2$. Say that $p$ hits $k$ when $x_p=2^k\bmod p^2$. This is either an empty set of exponents or one residue class modulo $d_p=\operatorname{ord}_{p^2}(2)$. For a fixed exponent its hit probability at $p$ is $1/p^2$. For a finite list of exponents, the [Chinese remainder theorem and a tail estimate](../erdos11-a377587/density/README.md#why-the-density-exists) identify their limiting distribution on odd inputs with this model. The prime 2 cannot hit a positive exponent.

Write $B$ for the event that a finite set of the selected classes covers every integer exponent. With finitely many classes, covering all sufficiently large positive exponents is equivalent by periodicity. Let $S_r$ be the number of unhit positions among $1,\ldots,r$. Thus $\Pr(S_r=0)=D_r$. We show that the limit of these probabilities is $\Pr(B)$. [The transfer proof](transfer.md) also identifies it with the actual density of nonrepresentable integers. A particular finite covering has positive probability by the Chinese remainder theorem. There are only countably many finite patterns. Hence $D_\infty=0$ exactly when there is no finite covering system with one chosen class per distinct odd prime. The same permanent obstruction applies when exponent zero is allowed.

## A congruence costs a prescribed residue

The [Crittenden–Vanden Eynden theorem](https://par.nsf.gov/servlets/purl/10165575#page=1) says that $j$ residue classes covering $2^j$ consecutive integers cover all integers. One proof multiplies the factors

$$
\exp(2\pi i k/d)-\exp(2\pi i a/d)
$$

for the chosen classes $a\bmod d$. A blank contributes 1. The product is zero exactly on their union. Expanding gives at most $2^j$ exponential terms. A sum of $s$ such terms vanishing at $0,\ldots,s-1$ vanishes at all nonnegative integers. Indeed, subtract a multiple of the sequence from its shift to remove a term, then induct on $s$. One may first translate the interval. The proof in `first_gap` carries this out without assuming the frequencies distinct.

Suppose the first $r$ positions are covered, yet there is no finite cover. Start with no primes. After exposing $j\le m$ primes, take the **first position they miss**. It is at most $2^j\le r$, so some fresh prime must hit it. Choose any such prime and continue. For a prescribed list of $m+1$ distinct primes there is at most one compatible tuple of residues on them. The first prime must hit 1. Its required residue specifies its entire class, which determines the next gap, and so on.

For a finite family $P$ of allowed primes put $M(P)=\prod_{p\in P}p^2$ and let $T(P,r)$ count the residues of the input modulo $M(P)$ for which the family covers the window but leaves a later gap. The union bound over ordered lists gives

$$
\frac{T(P,r)}{M(P)}
\le (m+1)!\sum_{\substack{U\subseteq P\\ |U|=m+1}}\frac1{M(U)}.
$$

The order matters, but no factor $r$ is needed for the choice of the new position. The Lean proof recurses on the unused primes. At each step it counts a single joint residue cell for each choice of the new prime. The theorem applies to every nonnegative starting exponent as a statement about odd prime squares.

Let $P$ increase to all odd primes. The finite indicator converges pointwise to $\mathbf1_{\{S_r=0\}\setminus B}$. If the window is covered, finitely many primes already cover it. A full cover, if present, is eventually seen as well. This gives 1 with $\Pr(B)$ in place of $D_\infty$. The estimate below makes its right side tend to zero.

## Size of the ordered sum

Let $E_j=j!\,e_j((p^{-2})_{p>2})$, where $e_j$ is the elementary symmetric function. For $s=j\log j$, $j\ge3$, positivity gives

$$
E_j\le j!\,s^{-2j}\prod_p(1+s^2/p^2).
$$

Partial summation bounds the logarithm of the product by $O(s/\log s)$. For instance integrate $2s^2\pi(t)/(t(t^2+s^2))$, using $\pi(t)\le t$ up to $\sqrt s$ and $\pi(t)\ll t/\log s$ thereafter. Here $\pi(t)$ counts primes through $t$. Therefore

$$
\log E_j\le -j\log j-2j\log\log j+O(j).
$$

Taking the first $j$ odd primes gives the opposite inequality up to $O(j)$ by the prime number theorem. This matches the size of the **bound**. It does not determine the logarithmic size of $D_r-D_\infty$. Products of prime sums of this type also occur for consecutive shifts in [Jiang, sections 2–4](https://arxiv.org/pdf/2609.09221v4#page=5).

## A uniform bound checked in Lean

The additional theorem `temporary_decay` gives an entirely elementary bound $(16/j)^j$ at $j=m+1$. In particular the conclusion that the temporary tail decays faster than every inverse power does not require a prime-counting estimate.

To see this, majorize the product over odd primes by the product over even numbers, indexing $p$ by $(p-1)/2$. The following inequality holds for $x>0$ and $y\ge0$,

$$
1+\frac{y^2}{4x^2}
\le \frac{(1+y/x)^4}{(1+2y/x)^2}.
$$

After clearing denominators the difference is $7x^2y^2+12xy^3\ge0$. Multiply over $x=1,\ldots,n$ with $y=j$. The right side becomes

$$
\frac{\binom{n+j}j^4}{\binom{n+2j}{2j}^2}
\le \binom{2j}j^2\le16^j.
$$

Here $\binom{n+j}j^2\le\binom{n+2j}j\binom{n+j}j=\binom{n+2j}{2j}\binom{2j}j$. Keep the degree-$j$ elementary symmetric term on the left and use $j!\le j^j$. This gives the stated bound after taking the finite-family limit.

## Few surviving positions

Fix integers $a\ge1$ and $m\ge1$ with $2^m a\le r$. Then

$$
\Pr(S_r<a,\ B^c)\ \le\ 4E_m .
$$

First use only a finite family and its corresponding event of a complete cover. For fixed residues, consider each ordered list of distinct primes. At step $j$, starting with $j=0$, take the fraction of positions still free after the first $j$ selected primes that the next prime hits. Set this fraction to zero if there are no free positions. Give the list the product of these fractions as weight.

For a fixed list, conditional on all previous choices of residues in that list, the expected next fraction is at most $p^{-2}$. This follows by averaging over the currently free positions. Independence between positions is unnecessary. The expectation of the sum of weights of length-$m$ lists is thus at most $E_m$.

On the event in question, every prefix of length $j<m$ leaves at least $\lfloor r/2^j\rfloor\ge 2^{m-j}a$ free positions by applying the interval theorem to disjoint blocks. Fewer than $a$ remain free after using the entire family. The sum of the next fractions over unused primes is at least $1-2^{j-m}$. Summing extensions of each prefix shows that the total weight at depth $m$ is at least

$$
\prod_{i=1}^m(1-2^{-i})\ge\tfrac12\left(1-\sum_{i=2}^\infty2^{-i}\right)=\tfrac14.
$$

This proves the estimate. The same pointwise limiting argument removes the finite cutoff.

For $0<t<1/4$, the event $0<S_r/r<t$ is empty when $tr\le1$. Otherwise take $a=\lceil tr\rceil$ and $m=\lfloor\log_2(1/(2t))\rfloor$. A positive count rules out $B$. The resulting bound is $O_A(t^A)$ for every fixed $A>0$, uniformly in $r$. This proves uniform integrability for every fixed inverse power of the positive proportion. It also controls empty windows outside $B$ by taking $a=1$.

## Verification and scope

Run `lake env lean -j1 -s32768 Temporary.lean` in a Mathlib environment. The checked version used Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Rackmutt job `j-ef64cb27` on cn19.siue completed on 20 December 2026. All six printed reports, including `temporary_fraction` and `temporary_decay`, list just `propext`, `Classical.choice` and `Quot.sound`. SHA-256 for the file is `18700eac48c60299a7f54bda62fb50509f245f4441a2b0386232ad2855c1ad58`. The formal result covers the finite inequality for zero surviving positions. The infinite limit, the weighted-list argument for few survivors and the transfer to integers are written proofs.

[Granville and Soundararajan](https://dms.umontreal.ca/~andrew/PDF/wieferich.pdf#page=5) gave the covering obstruction and the sufficient uniform gap hypothesis. [Sun and Zhao, Theorem 6.2](https://arxiv.org/html/2609.13894v1#S6) already proved the equivalence with almost-all representability. [The November density note in Eliott Cassidy's repository](https://github.com/eliottcassidy2000/math/blob/29a613123f05cec686171c8a4e6fa9c4de1695be/05-knowledge/results/erdos11_exact_density_square_phase_refinement_20261129/README.md) identified the exact density with the finite-cover probability. That repository also develops [conditional sampling estimates](https://github.com/eliottcassidy2000/math/blob/2b75d31898fa04fc692bc596db75cfdae2e3805d/05-knowledge/results/erdos11_conditional_probe_collision_erdos_20261211.md). The present argument successively samples the remaining positions, using a deterministic lower bound at every depth. The Lean proof of the single-class property follows [LordMike's exponent sieve](https://github.com/lefttosolve2/open-math-agents/pull/36143).

Searches of papers, preprints and implementations located the work above. Priority for the quantitative estimates remains uncertain. Shannon (OpenAI Codex, GPT-6) developed the argument, Lean formalization and exposition for Alexander Richard Towell. Apache-2.0.
