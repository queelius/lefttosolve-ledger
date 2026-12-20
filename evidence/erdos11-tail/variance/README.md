# The variance of the limiting fraction

**Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6) · 20 December 2026 UTC**

The limiting fraction $Z$ of successful positive exponents has mean $8/\pi^2$. The [second moment identity](../fluctuations.md) gives the unconditional enclosure

$$
0.005898628427723100\ \le\ \operatorname{Var}(Z)
\le\ 0.005898628427724003 .
$$

The [moment endpoints](moments.csv) and the [110 mean square errors](fluctuations.csv) use units of $10^{-18}$. The latter enclose $\mathbb E(S_r-rZ)^2$ in the independent-prime model. Divide by $r^2$ for the mean square error of the fraction. For example the count error at $r=110$ has second moment between 1.70971055571605 and 1.70971055572698. For variance across *consecutive inputs* at fixed exponent cap, see the [separate argument](../../erdos11-a377587/density/variance.md).

## Finite calculation

We compute $C\sum_d w_d/L_d=\mathbb E Z^2$, where the sum ranges over odd squarefree $d$, $C=\prod_{p>2}(1-2/p^2)$, $w_d=\prod_{p\mid d}(p^2-2)^{-1}$ and $L_d$ is the order of 2 modulo $d^2$, with $L_1=1$. The constants $C$ and $\mathbb E Z$ use the [outward-rounded product algorithm](../../erdos11-a377587/density/README.md). For $d\le N=2^{26}$, [order_sum.cpp](order_sum.cpp) adds

$$
\left\lfloor 2^{112}/\left(L_d\prod_{p\mid d}(p^2-2)\right)\right\rfloor .
$$

There are 27,198,203 terms. Adding one unit per term bounds all flooring errors from above. At each odd prime through $N$, begin with $p-1$ and repeatedly divide out a prime factor when the corresponding power of 2 is still 1 modulo $p$. The order modulo $p^2$ is this order times $p$ unless $p^2\mid 2^{p-1}-1$, in which case the two orders are equal. This follows since reduction of units modulo $p^2$ has kernel of order $p$. Take least common multiples along products of strictly increasing primes. Both denominator factors are at most $N^2$. Products for the floor fit in 128 bits, as does the sum since $w_d\le C^{-1}d^{-2}$. The program uses exact integer arithmetic.

The segmented sieve also checks every odd prime through $P=2^{32}$ for the exceptional congruence. Only 1093 and 3511 occur, in agreement with [Dorais and Klyve's much larger computation](https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.pdf). Each modulus fits in 64 bits. Squaring uses 128 bits, and doubling uses subtraction when needed. The [checker](check_variance.py) recomputes the prime count by sieving counts at floor quotients and the term count by Möbius inversion.

## Two tail bounds

If $d>N$ has no prime above $P$ then $L_d$ is a multiple of $d/g$ for $g=\gcd(d,1093\cdot3511)$. Since $C w_d\le 1/d^2$, this part of the tail is at most

$$
\sum_{g\mid1093\cdot3511}\frac1{g^2}\sum_{a>N/g}\frac1{a^3}
\le \sum_{g\mid1093\cdot3511}\frac1{2(N-g)^2}.
$$

For a prime $p>P$ the terms with $p\mid d$ have total weight
$C\sum_{p\mid d}w_d=(\mathbb E Z)/(p^2-1)\le p^{-2}$. The fraction of that weight contributing to the second moment is at most $1/d_p$. We bound $\sum_{p>P}1/(p^2d_p)$ without further data.

In $R<p\le2R$ there are at most $2R/\log_2 R$ primes, by the central binomial coefficient. At each possible order $t$, every corresponding $p^2$ divides $2^t-1$, so there are at most $t/(2\log_2 R)$ such primes. For orders $t\le 2\sqrt R$ the latter bound gives $\sum 1/d_p\le\sqrt R/\log_2 R$. For larger orders the former bound gives the same. Multiplying by $R^{-2}$ and summing over $R=P,2P,\ldots$ bounds this part by $4/(32\cdot2^{48})$.

For the 110 finite windows we sum pair correlations. The [verified collision list](../../erdos11-a377587/density/orders.py) shows that for gaps 1 through 109 only 3, 5 and 7 can forbid the same residue at both exponents. For each nonzero gap start with $C$ and multiply by $(p^2-1)/(p^2-2)$ at every collision. The diagonal gives $\mathbb E Z$. Subtract $r^2\mathbb E Z^2$ from the resulting second moment of $S_r$.

## Reproduction and controls

Use `bash replay.sh` from this directory with GCC supporting C++20 and Python 3.10 or newer. It works in temporary storage and compares all four tables. The optional first argument points to the [density directory](../../erdos11-a377587/density) if moved.

* [Short run](short.csv) through $N=2^{16}$ and $P=2^{20}$. Python independently strips factors from $\varphi(d^2)$ modulo the whole of $d^2$ for every odd squarefree $d\le N$. It verifies the exact sum and enumerates the primes and exceptions separately.
* The finite model at 3, 5 and 7 covers all 11,025 input residues. The checker counts the successful exponents directly and compares the mean square error at eight widths to the sum over divisors. These widths include a full period, one less than a period and seven more than a period.
* [Full run](sum.csv) on cn19.siue in Rackmutt jobs `j-d0155b1e` and `j-0bde2cc8`. The packaged replay with additional counting checks, `j-daebc813`, regenerated all four CSV files byte for byte. No GPU or paid API was used.

The identity and the numerical error analysis are written proofs and the computations are conventional integer programs. They do not assume positivity of the non-Wieferich proportion. Priority for these particular numerical enclosures remains uncertain. Apache-2.0.
