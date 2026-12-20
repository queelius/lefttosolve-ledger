# Two large square divisors

This directory records one branch of the [A377587](https://oeis.org/A377587) search for inputs on which all 16 positive powers fail. Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 20 December 2026 UTC, Apache-2.0. The split into rare pairs and small-square progressions follows [Leibrand and collaborators' search through term 15](https://github.com/scottleibrand/squarefree-remainders/tree/b78b48d69e1e3dffb4bb19f58c8ebed914755faf). The programs here are a separate implementation.

**Outcome.** For no odd $65537\le n<2^{64}$ did the search find both of the following properties.

1. All $n-2^k$ for $1\le k\le16$ are nonsquarefree.
2. At least two **different positions** have square divisors $p^2$ for primes $p>160000$.

This branch alone cannot establish a bound on the next entry. It leaves the cases where at least 15 positions have small prime-square divisors, and the initial interval through 65535.

## Argument for coverage

Write $n=2x+1$. For a failed exponent $k$ the odd remainder is $2y+1$ with $y=x-2^{k-1}$. Call $y$ an event when $q^2$ divides $2y+1$ for a prime $160000<q\le2^{24}$ or for **any odd** $q>2^{24}$. This includes every required remainder, and each event witnesses a genuine square divisor. Repetitions are allowed.

* Through $2^{24}$ visit the progression $y\equiv(q^2-1)/2\bmod q^2$. Above that cutoff write $2y+1=cq^2$, enumerate odd cofactors $c$ and solve for the exact range of odd $q$ by integer square roots. The initial floating-point guess in [common.hpp](common.hpp) is corrected and both endpoint inequalities are checked with 128-bit integers.
* The [main search](high.cpp) divides the center range into half-open blocks of at most $2^{43}$, then bins of at most $2^{31}$. Each has a left overlap of $2^{15}$ so that every needed event for a center in the bin is present. In offset coordinates the overlap is $[0,2^{15})$. A position in the left overlap of one bin belongs also to the core of the previous bin if such a bin exists. Only core events contribute to the event counts and first moments.
* Two relevant events differ by $d=2^j-2^i$ with $0\le i<j<16$. Thus $0<d<2^{15}$. The low bit recovers $2^i$ and the center is the larger event index plus $2^i$. Within each padded bin, link events by cells of width $2^{18}$. A pair must lie in the same cell or two consecutive cells. For different cells the member in the higher cell must be among its first $2^{15}$ positions. The search checks the difference and keeps only centers in the unpadded bin. Multiplicities count separately.
* For each surviving pair, check every other position by looking up the event or testing for a square divisor from the small primes. The latter tests multiply by the inverse of $p^2$ modulo $2^{64}$ and compare with $\lfloor(2^{64}-1)/p^2\rfloor$. This works since multiplication by the odd square is a permutation and precisely this initial interval maps to ordinary multiples. Every inverse is checked. At the last endpoint $2^{63}$ the computation of $2\cdot2^{63}-1$ uses defined unsigned wrap. All array offsets including the overlap fit in 32 bits.

Each of the four jobs wrote 262,144 ordered block rows. The first quarter starts at $x=32768$, so its last row is shorter by 32768. Each other quarter has length $2^{61}$. [The small patch](q0.patch) recovers the first version used for quarter zero, which allocated fresh buffers per block. Later jobs reused storage per thread. Both versions reproduced the first and last pilot segments and the controls.

| Quarter | Rackmutt job on cn19.siue | CPUs | Core events | Admissible pairs | Hits |
|---:|---|---:|---:|---:|---:|
| 0 | `j-087a8d73` | 3 | 1,174,876,213,611 | 72,175,087 | 0 |
| 1 | `j-853f6070` | 4 | 1,175,145,246,437 | 72,048,395 | 0 |
| 2 | `j-90e1a63a` | 3 | 1,175,189,510,206 | 72,002,841 | 0 |
| 3 | `j-8d74317f` | 3 | 1,175,212,422,383 | 71,985,893 | 0 |
| All | | | 4,700,423,392,637 | 288,212,216 | 0 |

## Independent checks

[The audit](recheck_high.py) in job `j-4358a8f0` read all 1,048,576 rows, checked each interval, cutoff and hit count, and recomputed the [256 stripe summaries](checks/stripes.csv). For **every stripe** it compared the number of events and the sum of their indices modulo $2^{64}$ against [closed formulas](audit_high.py). The formulas sum odd multiples of prime squares, then odd squares times each large-divisor cofactor, using $\sum_{i=1}^a(2i-1)^2=a(4a^2-1)/3$. Raw [table hashes](checks/hashes.txt) include both compressed and uncompressed streams.

The [second sieve](resieve.cpp) works with the natural odd remainders. It uses an Euler sieve, binary integer roots, a single sort of the event multiset in each sampled block, an explicit table of all 120 differences, binary searches and ordinary remainders. It tested [one block per stripe](checks/sample.csv) including the first and last in every quarter, using a deterministic hash for the others. It agreed on all four quantities in every sampled block, including 1,147,245,204 core events, 70,526 admissible pairs and zero hits across the 256 blocks. This is an independent **sample**, not a second exhaustive pair scan.

[Two controls](controls/) at cutoff seven recover 218243035014578023 over 14 powers and 2196376850869726373 over 15. Their rows are included in [the second sieve totals](checks/second.csv). The original pilots were `j-1db2525b` and `j-2f51acde`. Job `j-210f2be6` replayed the quick test with both production variants and the independent program. After normalization of trailing spaces in the controls, job `j-0d9c5561` replayed both the quick test and the full sample. This is computational evidence, with ordinary hardware, compiler and implementation assumptions.

## Replay

Work in a fresh scratch copy with Bash, Python 3.10+, GNU core utilities, patch, gzip and a C++20 compiler with OpenMP. The quick check is small. The independent sample needs a few minutes on one CPU. The full replay uses about 22 CPU-hours.

~~~bash
bash replay.sh quick
bash replay.sh sample
for q in 0 1 2 3
do
    bash replay.sh "$q" 4
done
bash replay.sh audit
~~~

The four quarter commands may run in parallel if capacity permits. If the original `tables/high-?.csv.gz` files are present, skip the quarter commands and run only the audit. Compression can vary by implementation. The replay checks the decompressed hashes.
