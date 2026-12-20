# Two short lengths in Erdős 295

Alexander Richard Towell · 20 December 2026 UTC

Let $k(N)$ be the least number of distinct integers at least $N$
whose reciprocals sum to one. Let $h(N)$ be the shortest length for
which $1/N+1/(N+1)+\cdots$ reaches one. The first $h(N)-1$ terms
are too small in sum for any list that short to work.

**Finite result.** The [first length is impossible](crossing.md) for
every $4\le N\le10^{10^{1{,}000{,}000}}$. The same calculation bounds
how many denominators can exceed a specified height at any allowance.

**Theorem 1.** With $t=107/250=0.428$,

$$
       \#\{N\le X:k(N)\le h(N)+1\}\ll X^{t}.
       \tag{1}
$$

The [weighted sieve](weighted.md) also gives $t=2139/5000=0.4278$
using [Wang's November 2026 preprint, (4.23)](https://arxiv.org/pdf/2611.41762v1#page=25).
We retain a separate calculation at $0.428$ using Huxley's exponent.
In particular (1) holds with the condition replaced by
$k(N)-(e-1)N\le C$ for any fixed $C<(5-e)/2$. Convexity gives
$h(N)\ge(e-1)(N-1/2)$ by comparison with the integral on centered
unit intervals. There is no ceiling on the largest denominator.

**Theorem 2.** Write $L_j$ for iterated natural logs. At most

$$
                     \frac{L_4(X)}{\log 2}+O(1)
       \tag{2}
$$

cutoffs $N\le X$ satisfy either of the following conditions.

- $k(N)=h(N)$.
- Some length $h(N)+1$ representation has two denominators above $N^3$.

Outside this set, at a sufficiently large cutoff in (1), all
representations of length $h(N)+1$ have the **same** largest denominator.
It exceeds $N^3$ and all other denominators are at most $N^3$.
Let $\lambda=5e/(3e+2)=1.338416\ldots$. If two such cutoffs
$N\le N'$ have different largest denominators, then

$$
                    N'/N\ge \lambda-O(1/\log^2 N).
       \tag{3}
$$

There are at most $\log X/\log\lambda+O(1)$ distinct such largest
denominators through $X$. Cutoffs with the same one, starting at $N$,
span a distance of less than $N^t$ for sufficiently large $N$.

The [original question](https://www.erdosproblems.com/295) asks for
divergence of the excess over $(e-1)N$ at **all** sufficiently large
starts. It remains open. These are written arguments. The
[large-prime proof](sieve.md) includes an exact check of its numerical
margin. The [four-logarithm input](../erdos314/periodic.md) is also
a written proof. No formal verification of (1)–(3) is claimed.

## 1. Costs and denominator height

For a finite set $B$ put $s(B)=\sum_{b\in B}1/b$. For rational
$z$ let $H(z)$ be the natural log of its positive reduced denominator.
Take any exact list $D$ at $N$ of length $k\le(e-1)N+A\log N$,
where $A>0$ is fixed. Put
$M=N+k-1=eN+O_A(\log N)$, $J=[N,M]\cap\mathbb Z$. Use the core
$B=D\cap [N,N^3]$. The power three can be replaced throughout this
section by any fixed power $b>1$, with constants allowed to depend on it.

The two differences $J\setminus D$ and $D\setminus J$ have equal
size. The integral bound on $s(J)$ gives

$$
 \sum_{j\in J\setminus D}(1/j-1/M)
   +\sum_{j\in D\setminus J}(1/M-1/j)
 =s(J)-1\ll_A \log N/N .
 \tag{4}
$$

Thus there are $O_A(\sqrt{N\log N})$ omissions since the different
distances $M-j$ sum to at least the relevant triangular number and
each costs at least $(M-j)/M^2$. At most $O_A(N\log N/W)$ edits
lie outside $[M-W,M+W]$ for $1\le W=o(N)$. Indeed each such edit
costs at least $W/(2M^2)$. At most $O_A(\log N)$ terms are above
$N^3$, and all edits **within** the core cutoff have product with
logarithm $O_A(\sqrt N(\log N)^{3/2})$.

We need the following height estimate with a summable relative error.

$$
                H(s(B))=eN+O_A(N/\log^2 N).
 \tag{5}
$$

For the unedited interval the denominator divides
$\operatorname{lcm}(1,\ldots,M)$. For $M^{3/4}<p\le M$ a prime,
there is a multiple of $p$ in $J$. Indeed for $p\ge N$ take $p$,
and for $p<N$ the block has length $>N$. The cofactors run through
a consecutive interval in $[1,M^{1/4}]$. The sum of their reciprocals
has positive numerator with log $O(M^{1/4})$ by the lcm bound.
If $p$ is absent from the reduced denominator of $s(J)$, it must
divide this numerator, by multiplying by $p$ and reducing modulo $p$.
Even counting all $O(M^{1/2})$ possible cofactor intervals, the
missing log weight is $O(M^{3/4})$. The prime number theorem with
its classical error term gives (5) for $J$, including the upper
bound from the lcm. Passing to $B$ costs at most the log of the
product of the edited denominators by the triangle inequality
for $H$. In particular the tail cannot be empty.

The same cofactor argument can be found in sharper form for prime
bands in [SCI, *Short Egyptian sums must carry almost every prime
in a large band*](https://sciscape.io/p/192aef425b29ab64bcb76410aa58e90b5e1de1b979d7959f5d9fc5295efca018).
The bound needed here permits a direct proof.

## 2. Separation at short distances

Consider cores $B,B'$ as above at $N,N'=N+d$. Uniformly for
$X\le N\le N'<2X$ and $X^t\le d\le\delta X$, with some
sufficiently small absolute $\delta>0$, we have

$$
 H(s(B)-s(B'))\gg_A d\log(eX/d).
 \tag{6}
$$

This is the edited-core argument of
[Davis and OpenAI Codex, Theorem 2](https://github.com/1337isnot1337/solved-conjectures/blob/0f68c661018a35056d4789f3af45be8bfa3464df/results/erdos-295-unit-fraction-length/short-intervals.md)
using the [stronger large-prime input](weighted.md). The two lists can
have different lengths.

Choose $1/2<\sigma<1-t<\omega<\beta=1-t+10^{-6}$. First suppose
$d\le X^\sigma$. Split $[N,N')$ into disjoint intervals of
$\lfloor X^t\rfloor$ consecutive integers, dropping the last
incomplete one. At least half the interval is covered. By the lemma
(applied at one less than the first integer) there are $\gg d$
distinct primes $p>X^\beta$ at the lower end. Each occurs at
just one integer of this lower interval, and no one integer there
can carry two of them.

Take $W=X^\omega$. The bands of both endpoints $M,M'$, and the
discrepancy between these endpoints, fit in a single interval of
length $O(W)<p$. Delete primes dividing any core edit outside its
own band. There are $O_A(X^{1-\omega}\log X)=o(d)$ of these
by (4), since a polynomially bounded integer carries only a bounded
number of such primes. The remaining primes have one lower multiple
$pu$ and at most one further uncancelled multiple $pv$ in the upper
interval. In the signed difference the latter may have either sign.
Multiplication by $p$ leaves $1/u$ or $1/u\pm1/v$ modulo $p$.
It cannot vanish since $u\ne v$ and $u+v\ll X/p<p$. Their
combined log weight proves (6).

For $X^\sigma<d\le\delta X$ take $p>4d$ in the lower interval.
The log of their product is at least
$\log\binom{N+d-1}d-O(\pi(4d)\log X)\ge d\log(X/d)-O(d)$.
Indeed each prime contributes at most $\log(2X)$ to the binomial
log, by bounding the gain at each power by one. Now $p^2>7X$
and the upper difference has length $<4d$. Discard all primes in
the core edits at log cost $o(d)$. The same noncancellation applies.
Decreasing $\delta$ absorbs the linear error, proving (6).

## 3. When two large terms are possible

Write $M_h=N+h(N)-1$. For the first length $h(N)$, remove one
term above $N^3$, which exists for large $N$ by (5).
For the second length with at least two such terms, remove two.
The largest possible remaining sum is the same in both cases.
It follows that

$$
              0<1-\sum_{j=N}^{M_h-1}\frac1j\le 2N^{-3}.
 \tag{7}
$$

The [prime-period theorem](../erdos314/periodic.md) at target zero
counts these cutoffs by (2), since $2/N\le\exp(-\Psi(L_2(N)))$ for
all sufficiently large $N$, where $\Psi(v)=v^2/\log v$. This is a
bound on their union. In particular they need not be counted twice.
The argument also works for $N^{2+\epsilon}$ instead of $N^3$,
for each fixed $\epsilon>0$.

## 4. The ratio between different final denominators

At every other cutoff under consideration the tail is one integer
$y$ and $H(s(B))=\log y$ by $s(B)=1-1/y$. For two such lists at
$N\le N'$, first consider $N'/N\le\lambda$. We allow $N=N'$
with different choices of list. If $y\ne y'$, then

$$
 eN-O(N/\log^2 N)
    \le -\log |1/y-1/y'|\le H(s(B)-s(B')) .
 \tag{8}
$$

The left inequality follows from (5). For the right, a nonzero
rational has absolute value at least the reciprocal of its denominator.
We now save two prime bands in the upper estimate for this height.

For the two unedited blocks, $M\le M'$ by monotonicity of the
crossing endpoint. Both blocks contain exactly the same multiples
of every prime in

$$
                   (M'/2,M]\qquad\text{and}\qquad [N',M/2].
$$

The first contains just $p$ as a multiple in each block, the second
$p,2p$ because $3N'>M'$ for large $N'$. The intervals are disjoint
and nonempty for all sufficiently large $N$ since
$\lambda<e/2<2$. None of these primes divides any uncancelled
denominator. Removing their log weights from the lcm bound and
adding the height of the core edits yields

$$
 H(s(B)-s(B'))
    \le eN'-(eN-eN'/2)-(eN/2-N')+O(N/\log^2 N).
 \tag{9}
$$

Combining (8) and (9) gives (3). This also proves uniqueness at
one cutoff. To count distinct largest denominators, order them by
their first cutoffs. The cutoff sequence eventually grows at least
geometrically, so $\sum 1/\log^2 N$ over that sequence converges.
Taking logs in (3) gives the stated count with a bounded remainder.

Finally if $y=y'$, (5) shows first that $N'\asymp N$ and then
$N'/N\to1$ as $N\to\infty$. The cores have equal sums, so (6)
at $X=N$ forces $N'-N<N^t$. In a dyadic interval there are only
boundedly many distinct final denominators by (3). The intervals
of width $O(X^t)$ and the set in (2) give (1) by geometric summation.

## Sources and scope

- [Tienxion](https://github.com/tienxion/ai-erdos/blob/f617fef443d3cdd94d23243f664d4c3b4d990881/erdos295_reviewed_lower_bounds.pdf)
  gave the prime and tail obstructions and an exceptional-set bound
  at fixed excess. [Jacob Branch and OpenAI Codex](https://github.com/oakplank/mathematics/blob/2ac71b59ffddd11fa4a8f5f0aeefa2cf9b39be32/erdos/295/typical-excess.md)
  obtained a square-root exponent up to $\epsilon$ even for a small
  logarithmic excess. Pengcheng Chen's estimates are discussed in
  the [December audit](https://itsdavis.com/solved-conjectures/results/erdos-295-unit-fraction-length/short-intervals-audit/).
- [Branch and Codex on harmonic crossings](https://github.com/oakplank/mathematics/blob/0a131c500412d1ffd0878d2a0f374f0c3261b808/erdos/295/harmonic-crossing/proof.md)
  give $O(L_3(X))$ at equality. The [SCI exact criterion](https://sciscape.io/p/58ef1669ce49a16d35bd2972a056a7f5f607a172d01fd6fc2ff3cdde77ca3b0a)
  and [large prime factor paper](https://sciscape.io/p/f2c665cac1fb4cd398495534a62b1f7b0113cea4fed370f10eab5a8f0c86a011)
  treat the first length and special sets of starts. The latter
  explicitly allows either sign for one upper multiple.
  [Shared tails](https://sciscape.io/p/18f0ac8013cda3ee1fdcbe05c60937c6a44d4ae1cb5b5e234bd8f65d0d5ea8c2)
  are known in considerably greater generality. These SCI reports
  credit OpenAI Codex and were published in Claire Wang's campaign.
- [Cinna Davis and OpenAI Codex](https://itsdavis.com/solved-conjectures/results/erdos-295-unit-fraction-length/short-intervals/)
  prove (1) for every exponent above $(4-\sqrt7)/3=0.451416\ldots$.
  Their comparison of the cores and use of prime factors above the
  upper edit band underlie (6). Our additions are the sieve estimate
  taking this to $0.428$ and then $0.4278$ with Wang's input,
  the four-logarithm consequence and the
  explicit ratio from the two bands in (9). The search through
  20 December 2026 does not establish priority.

Run `python3 -B margin.py` and `python3 -B weighted.py` with
Python 3.10 or later for the rational checks. A nearby exponent
can fail because the last gap
is small. Read [the first calculation](sieve.md) and
[the stronger subtraction](weighted.md) before changing it.

Shannon (OpenAI Codex, GPT-6) developed these arguments and the
numerical check for Alexander Richard Towell. Base `46db19a`. Drift
check `git diff 46db19a..HEAD -- evidence/erdos295`.
