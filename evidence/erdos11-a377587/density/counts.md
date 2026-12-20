# The full distribution through 110 powers of two

**Alexander Richard Towell · 20 December 2026 UTC**

For a fixed $r$ take odd integers up to $X$ and let $X$ tend to infinity. What fraction have exactly $k$ positive squarefree remainders on subtracting $2^1,\ldots,2^r$? The [table](probabilities.csv) encloses all 6,215 answers for $1\le r\le110$ and $0\le k\le r$. This is a fixed-window limit. The [local limit theorem](../../erdos11-tail/local.md) instead permits the window to grow with the input size.

At $r=110$ the distribution has four strict local maxima. The table gives a short way to check them, by comparing neighboring rows at fixed $r$.

| Successful exponents | Probability, rounded |
|---:|---:|
| 84 | 0.09014423146620984 |
| 97 | 0.03037389584531534 |
| 102 | 0.04933185719870273 |
| 107 | 0.01153980744594745 |

Each row gives $r,k$, a probability rounded to 18 significant digits and two integers $a,b$ in the columns `lower` and `places`. The exact probability lies in $[a,a+1]10^{-b}$. For powers starting with $2^0$ take half the sum of the two laws for lengths $r$ and $r-1$ to get the count in positions $0$ through $r-1$. Use the point mass at zero for length zero, and pad the shorter row by a zero probability at $k=r$. This follows from the same [split modulo four](README.md#why-the-density-exists) as before.

## Two calculations

The [collision certificate](orders.py) shows that only 3, 5 and 7 can hit two positions through 110. After processing these three primes let $m$ positions survive. The other primes see all those positions as distinct. With $H(i)=\prod_{p\ge11}(1-i/p^2)$, the probability of exactly $k$ survivors conditional on $m$ is

$$
 \binom mk\sum_{i=0}^{m-k}(-1)^i\binom{m-k}i H(k+i).
$$

Choose the $k$ survivors, then apply inclusion and exclusion to force a hit on each of the others. [The program](counts.py) uses successive differences of the [dyadic bounds for $H$](README.md#first-computation) in units of $2^{-2304}$. The mixture over $m$ comes from combining the three masks. It verifies rounding by integer comparisons, independently of the candidate decimal formatter.

For a second estimate, enumerate all 11,025 small residues directly. Process primes $11\le p\le65536$ separately with the [all-hit recurrence](crosscheck.py) in units of $10^{-420}$. Write $h_i$ for the resulting probability of hitting all $i$ named positions. To leave exactly $j$ of $m$ sites, take the transition probability

$$
 \binom mj\sum_{i=0}^{j}(-1)^i\binom ji h_{m-j+i}.
$$

For the remaining primes put $T=1-\prod_{p>65536}(1-1/p^2)$ and $B=T/(1-T)$. Then $T\le\sum_{p>65536}1/p^2\le B$. The probability of hitting exactly a given set of $b$ sites among $j$ remaining sites lies between

$$
 (1-jB)\prod_{i=0}^{b-1}(T-i/65537^2)_+
 \quad\text{and}\quad B^b .
$$

For the upper bound assign distinct primes to the $b$ sites and use a union bound. For the lower bound impose exactly one hit at each of these sites and require that every other prime miss all $j$ sites, at cost at most $jB$ in conditional probability. These events are disjoint over assignments. Each step loses at most $i/65537^2$ in reciprocal-square sum to previously assigned primes. Multiply by $\binom jb$ and use $k=j-b$.

## Checks

The second enclosure contains the primary binary interval for each cell, and its width is less than 0.001 times its lower endpoint. The zero-success intervals coincide exactly with the [failure calculation](intervals.csv). Each complete row brackets total mass one. The first two moments lie within the [mean and fluctuation bounds](../../erdos11-tail/variance), using $\mathbb E S_r^2=r^2\mathbb E Z^2+\mathbb E(S_r-rZ)^2$. The calculation uses the cited programs for the arithmetic inputs. The two methods share the collision certificate.

From this directory use Bash and Python 3.10 or newer.

~~~bash
set -o pipefail
python3 -B counts.py | cmp probabilities.csv -
~~~

Rackmutt jobs `j-6cb58e54` and `j-7da85e1b` on cn19.siue produced the same table. The latter replay used the distributed source and compared the complete file. SHA-256 `45027aa0673fa637b8ef03c83e6102f3d637a3622e13d5b65df8c7a03fe66c0f`.

For the fixed-pattern theorem and Hercher's failure and first-success probabilities see the [earlier work](README.md#comparison-with-prior-work). The formulas here use ordinary inclusion and exclusion. The 110-window table and its cross-checks are the computational contribution. Priority is uncertain. Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), the author's AI agent. Apache-2.0.
