# How often do the first powers of two all fail?

**Alexander Richard Towell · 20 December 2026 UTC**

Among odd positive integers let $D_r$ be the limiting fraction for which none of $n-2^1,\ldots,n-2^r$ is positive and squarefree. Set $D_0=1$. For fixed $r$, finitely many small $n$ have no effect on this density.

[All 110 rows](densities.csv) give $D_r$, the density $D_{r-1}-D_r$ of first success at $r$, and the density $(D_{r-1}+D_r)/2$ of failure for **every** exponent from zero through $r-1$. Values are rounded to 18 significant figures. [The enclosures](intervals.csv) give rigorous lower and upper endpoints as integer multiples of $2^{-2304}$.

[All 6,215 probabilities by number of successful exponents](counts.md) are available with a separate calculation and moment checks. At length 110 the four local maxima occur at 84, 97, 102 and 107 successes.

| Positive powers tried | Density of no success |
|---:|---:|
| 1 | $1.89430530861297828\cdot10^{-1}$ |
| 13 | $1.56295390032469329\cdot10^{-16}$ |
| 16 | $1.07299022725838189\cdot10^{-21}$ |
| 19 | $2.55790344604355273\cdot10^{-26}$ |
| 20 | $4.20683553390699503\cdot10^{-28}$ |
| 21 | $1.78629892285305917\cdot10^{-29}$ |
| 22 | $5.97791795059709727\cdot10^{-31}$ |
| 40 | $4.49844208045821577\cdot10^{-63}$ |
| 110 | $4.06721010530832428\cdot10^{-205}$ |

A reciprocal density cannot certify a least witness in [OEIS A377587](https://oeis.org/A377587). The [explicit examples and Lean proofs](../README.md) address that separate problem. No result here resolves [Erdős problem 11](https://www.erdosproblems.com/11).

[Long waits for a squarefree remainder](../../erdos11-tail/README.md) proves an upper bound for the difference between finite failure probabilities and the probability of a permanent obstruction. The finite inequality has a Lean proof. The argument uses no numerical entries from this table.

## Comparison with prior work

Christian Hercher's [2025 paper, section 2, Table 2](https://cs.uwaterloo.ca/journals/JIS/VOL28/Hercher2/hercher24.pdf#page=7) derives the local probability model and tabulates the two positive-exponent columns through 20. Of the 40 entries, 39 agree to five leading digits when truncated. One entry appears to have a transcription error. The failure entry at 13 is printed as $1.5662\cdot10^{-16}$ both there and in the [preprint](https://arxiv.org/pdf/2411.01964#page=8). The value $1.56295390032469329\cdot10^{-16}$ agrees with the first-success entries at both 13 and 14. The second method below confines it independently to $(1.5629539002,1.5629539004)\cdot10^{-16}$. This does not affect the paper's finite verification or the displayed precision of its mean.

The fixed-pattern theorem goes back to L. Mirsky, *Arithmetical pattern problems relating to divisibility by rth powers* (1949), discussed by [Cellarosi and Sinai](https://arxiv.org/pdf/1112.4691#page=7). The product acceleration uses the classical [cyclotomic identity](https://arxiv.org/pdf/math/0311194#page=2). The contributions here are a small computation of collision patterns through 110, numerical enclosures for three distributions, two checks with different error analyses and a [variance bound](variance.md) for a capped statistic. Searches for the sequence, the correction and a longer table did not locate a prior copy. Priority remains uncertain.

## Why the density exists

For any finite list of odd primes, an odd $n$ is uniformly distributed over the Cartesian product of residues modulo $p^2$ in the limit, by the Chinese remainder theorem. For $2^r<n\le X$ an omitted prime $p>Q$ must satisfy $p\le\sqrt X$ for its square to divide a remainder. For each exponent at most $X/(2p^2)+1$ odd integers qualify. The upper density of any omitted hit is therefore at most $r\sum_{p>Q}p^{-2}\le r/Q$. This proves convergence to the infinite product probability with independent prime coordinates. Different exponents at the same prime can be highly dependent.

Modulo four the position $k=0$ fails automatically for half the odd integers. No positive exponent can fail via four. In this first half there are $r-1$ remaining positions. In the other half multiplication by two permutes every odd prime-square coordinate and sends the exponents $0,\ldots,r-1$ to $1,\ldots,r$. Both halves have the same uniform odd-prime law. This proves the zero-based formula for every $r\ge1$.

## Three exceptional primes

Two exponents separated by $d$ give the same residue modulo an odd prime square exactly when $p^2\mid 2^d-1$. For $1\le d\le109$ only $3,5,7$ occur, with respective orders $6,20,21$ modulo their squares. [orders.py](orders.py) verifies this using [55 factorizations](orders.csv) and [303 Lucas certificates](primes.csv). Each $d$ has a multiple $e$ in $[55,109]$. Hence $2^d-1$ divides $2^e-1$. After removing all powers of the three exceptional primes the latter number is squarefree. Each certificate gives a generator and the prime factors of $p-1$ with multiplicity, verified from smaller certificates starting at 2.

Take the union of the hit sets for the three exceptional primes over all $9\cdot25\cdot49=11025$ residue triples. Let $w_{r,j}$ count triples leaving exactly $j$ positions. The program combines equal masks by multiplicity. Every other prime sees $j$ distinct residues. Thus

$$
H(i)=\prod_{p\ge11}(1-i/p^2),\qquad
F_j=\sum_{i=0}^j (-1)^i \binom{j}{i}H(i),\qquad
D_r=\frac1{11025}\sum_{j=0}^r w_{r,j}F_j.
$$

Since $H(i)$ is the probability of avoiding $i$ specified positions, inclusion-exclusion gives the probability $F_j$ of hitting every remaining position. Length 111 admits an additional collision modulo $11^2$ and needs a change to this calculation.

## First computation

[density.py](density.py) uses integer interval arithmetic. Write $Q=2048$, $M=90$. Multiply the small factors directly. For $m\ge1$ let $N_m(i)$ count primitive necklaces of length $m$ on $i$ letters. Counting words by least period gives $\sum_{d\mid m}dN_d(i)=i^m$. Comparing logarithmic series then gives

$$
1-ix=\prod_{m\ge1}(1-x^m)^{N_m(i)}.
$$

For primes above $Q$ use $x=p^{-2}$. The base at level $m$ is $\zeta(2m)^{-1}\prod_{p\le Q}(1-p^{-2m})^{-1}$. Retain the levels through $M$. The loss in the product when the missing factors are restored is bounded by

$$
\sum_{m>M} i^m\sum_{n>Q}n^{-2m}
\le Q\,\frac{(i/Q^2)^{M+1}}{1-i/Q^2}.
$$

Use $N_m(i)\le i^m$, the union bound on a product of numbers in $[0,1]$, and the integral bound on a decreasing series. Only the lower endpoint needs this correction.

The zeta evaluations also use integer bounds. At $s=2m$ let $a_k=(k+1)^{-s}$. These are moments of a distribution on $[0,1]$, the product of $s$ independent uniform variables. The alternating sum of the $a_k$ is $\eta(s)=(1-2^{1-s})\zeta(s)$. Expand $1/(1+x)$ in powers of $(1-x)/2$. Cutting after $J=2304$ terms leaves a nonnegative remainder at most $2^{-J}$ throughout $[0,1]$. Expanding the finite sum and integrating gives the coefficient of $a_k$ as

$$
(-1)^k2^{-J}\sum_{l=k+1}^{J}\binom{J}{l}.
$$

The coefficient follows by counting the possible trial of the $(k+1)$-st head in $J$ fair coin tosses. After scaling by $2^J$, flooring each signed term loses less than one unit per term. The extra unit for the remainder yields the implemented enclosure. Products, integer powers and reciprocals round outwards. Alternating sums combine the appropriate endpoints with exact integers.

## Independent computation

[crosscheck.py](crosscheck.py) enumerates all 11025 small residues directly. It works in units of $10^{-420}$. For $11\le p\le65536$ it updates the probability $h_j$ of covering all $j$ named positions in decreasing $j$, starting with $h_0=1$ and all other entries zero.

$$
h_j\gets (1-j/p^2)h_j+(j/p^2)h_{j-1}.
$$

The new prime misses the set or covers one particular position. This avoids cancellation in computing $h_j$. Inclusion-exclusion gives the probability that a specified set of $k$ of the $j$ positions is still uncovered and the rest covered as $\sum_{i=0}^{k}(-1)^i\binom{k}{i}h_{j-k+i}$.

For the tail write $S=\sum_{p>65536}p^{-2}$ and $u=1-\prod_{p>65536}(1-p^{-2})$. Compute $u$ from $6/\pi^2$ with Machin's formula and alternating-series bounds. Then $u\le S\le u/(1-u)$ by the union bound and $\prod(1-p^{-2})^{-1}\ge1+S$. Set $S_-=u$ and $S_+=u/(1-u)$. For a single position the tail hit probability is exactly $u$. For $k\ge2$ the probability that the tail hits every one of the $k$ positions lies between

$$
(1-kS_+)_+\prod_{i=0}^{k-1}(S_- - i/65537^2)_+
\quad\text{and}\quad S_+^k .
$$

For the upper bound sum over assignments of distinct primes to the $k$ named positions. For the lower bound insist that no other tail prime hit any of the $k$ positions, making the events for different assignments disjoint. At each step previously chosen primes remove mass at most $i/65537^2$. Here $x_+=\max(0,x)$. Multiply by the probability of the given finite-sieve outcome and by $\binom{j}{k}$ and sum. This computation shares the verified collision fact with the first.

## Reproduction

Python 3.10 or newer suffices. From this directory run the following in a scratch copy.

~~~bash
python3 orders.py
python3 density.py new
cmp intervals.csv new/intervals.csv
cmp densities.csv new/densities.csv
python3 crosscheck.py new/intervals.csv
python3 statistics_check.py new
~~~

[statistics_check.py](statistics_check.py) compares both endpoints with exact rational rounding midpoints and verifies all first-success and zero-based entries. SymPy is optional for regenerating the certificate data with `python3 orders.py --generate`. The checks themselves have no external dependencies.

Rackmutt job `j-e7fbfcf2` on cn19.siue used one CPU and took 37 seconds for the main computation and 2.4 seconds for the independent intervals. The clean replay in job `j-ce07eb80` ran `bash check.sh` in 40 seconds, including both table comparisons and the capped moment checks. All 110 main enclosures fit within the second bounds. Each main enclosure has relative width below $10^{-24}$. This is a computational proof with integer arithmetic. The [Lean certificates](../Upper.lean) concern individual integers and do not certify these densities.

Shannon (OpenAI Codex, GPT-6) developed the arguments and software for Alexander Richard Towell. Apache-2.0.
