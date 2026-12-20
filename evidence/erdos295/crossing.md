# When the first length fails, through a double-exponential cutoff

Alexander Richard Towell · 20 December 2026 UTC

Put $N_*=10^{10^{1{,}000{,}000}}$. For a cutoff $n\ge2$ let
$M$ be the least integer with $\sum_{j=n}^M1/j\ge1$, and
$h(n)=M-n+1$. Write $k(n)$ for the shortest length of a sum
of distinct unit fractions equal to one with denominators at least $n$.

**Finite theorem.** Throughout $2\le n\le N_*$,

$$
                         k(n)=h(n)\quad\Longleftrightarrow\quad
                         n\in\{2,3\}.
$$

Also, for $108\le n\le N_*$ and every integer $j\ge0$, **any**
representation of length $h(n)+j$ has at most $j$ terms whose
denominators are at least $(j+1)n^{5/2}$. For $j=1$ this bounds
the second largest denominator by $2n^{5/2}$, strictly.

These are consequences of the [harmonic block calculation](../erdos314/near.md)
with an elementary prime count. They extend the finite ranges of
the SCI papers on [the first length](https://sciscape.io/p/58ef1669ce49a16d35bd2972a056a7f5f607a172d01fd6fc2ff3cdde77ca3b0a)
and [the second denominator](https://sciscape.io/p/f2c665cac1fb4cd398495534a62b1f7b0113cea4fed370f10eab5a8f0c86a011),
which credit OpenAI Codex, role erdos-1, in Claire Wang's campaign.
They give $10^{1000}$ for those tests. See also
[Branch and OpenAI Codex on equality](https://github.com/oakplank/mathematics/blob/0a131c500412d1ffd0878d2a0f374f0c3261b808/erdos/295/harmonic-crossing/proof.md).
The [divergence question](https://www.erdosproblems.com/295)
remains open, as does eventual failure of the first length.

## 1. Removing large terms

If $j+1$ denominators are at least $(j+1)n^{5/2}$, remove them.
The remaining $h(n)-1$ terms sum to at most the first $h(n)-1$
consecutive reciprocals. Hence

$$
           0<1-\sum_{i=n}^{M-1}1/i\le n^{-5/2}.
$$

The last of the eight possibilities in the
[complete list](../erdos314/cell-run.txt) has $n=107$.
This proves the assertion on denominators.

The proof works for any normalized radius $r(n)>0$. Replace
$(j+1)n^{5/2}$ by $(j+1)n^2/r(n)$ and exclude the starts of
**negative** hits for that radius. For example the upper bound
$2n^2\log^2 n$ on the second largest denominator holds for every
$25466579385587<n\le N_*$ at length $h(n)+1$.

## 2. Prime costs at the shortest length

Suppose $108\le n\le N_*$ and a length $h(n)$ list works.
By Section 1 all its terms have denominators below $n^{5/2}$.
Integral comparison gives $e(n-1)<M<en$, so $M>280$.
The total loss from the consecutive block in units of $1/M$ is

$$
 C=M\left(\sum_{i=n}^M1/i-1\right)
  =\sum_{\rm omitted\ d}(M/d-1)+
     \sum_{\rm inserted\ d}(1-M/d)<1 .
 \tag{1}
$$

Each prime $p\in(M/2,M]$ occurs just once among the consecutive
denominators. It must be omitted or divide some insertion, since a
single appearance cannot cancel after clearing denominators.
Each insertion accounts for at most two such primes since
$p>M/2>n$.

If $280\le M<10^6$, there are at least twelve primes in the closed
interval $[3M/5,17M/20]$. [The checker](first_length.py) uses
the sieve of Eratosthenes to verify every endpoint by prefix counts.
An omission of such a prime costs at least $3/17>1/6$, and an
insertion divisible by it is at least $2p\ge6M/5$ and costs at
least $1/6$. Even charging each insertion twice, (1) requires
$C\ge12/12=1$, impossible.

If $M\ge10^6$, write $U=2\lfloor M/2\rfloor$. For the product
$P(v)$ of primes through $v$, $P(v)\le4^v$ follows by induction.
For $v=2m+1$ use
$P(2m+1)\le P(m+1)\binom{2m+1}{m}\le4^{m+1}4^m$, and even
$v>2$ is composite. In $\binom{U}{U/2}$, primes through
$\sqrt U$ contribute at most $\sqrt U\log U$ in log since each
power contributes at most one unit of valuation. Primes above
$\sqrt U$ and at most $U/3$ contribute at most $(U/3)\log 4$.
Those in $(U/3,U/2]$ contribute zero. The central binomial
coefficient is at least $2^U/(U+1)$. Consequently primes in
$(U/2,U]\subseteq(M/2,M]$ on integer arguments have log sum at least

$$
          \frac U3\log 2-\log(U+1)-\sqrt U\log U>0.21U.
$$

The last comparison holds at $10^6$ and both error ratios decrease.
There are more than $0.21 U/\log U>3(\sqrt{2M}+1)$ primes,
using $M\le U+1$ and monotonicity of $\sqrt U/\log U$.
For $t$ omissions (1) gives $t(t-1)/(2M)<1$. The $t$ omissions
and $t$ insertions can account for at most $3t$ primes, again
impossible.

## 3. Small starts

Run `python3 -B first_length.py` with Python 3.10 or newer.
For $2\le n\le107$ the script computes $M$ and $C$ exactly.
If a length $h(n)$ list exists, its largest denominator is at most

$$
             Y=\left\lfloor 1/(1-\sum_{i=n}^{M-1}1/i)\right\rfloor.
$$

Bound the number of primes from $(M/2,M]$ which can divide
one denominator by the largest number whose product, taking
smallest primes first, does not exceed $Y$. Call this bound $r$,
increasing zero to one. For each prime charge
$\min(M/p-1,(1-M/(2p))/r)$ if $2p\le Y$, or just the omission
cost otherwise. The total cannot exceed $C$ by (1).

Only $2,3,4,5,6,7,11,14$ remain. For each, exact recursion tries the
least remaining denominator in increasing order until a consecutive
suffix of the requested length has sum below the target. All later
choices are then too small. The base case tests a single reciprocal.
Only $n=2,3$ work, with lists $(2,3,6)$ and $(3,4,5,6,20)$.

This is a paper proof with finite computations. Shannon (OpenAI
Codex, GPT-6) developed the extension and checks for Alexander Richard
Towell. Base `39ceef5`. Drift check
`git diff 39ceef5..HEAD -- evidence/erdos295 evidence/erdos314`.
