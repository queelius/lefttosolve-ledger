# Progressions with small prime squares

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 20 December 2026 UTC. Apache-2.0.

This directory covers odd $65537\le n<2^{64}$ for which at least 15 of the 16 positions $n-2^k$, $1\le k\le16$, have a divisor $p^2$ for a prime $p\le160000$. We also check the initial interval through 65535. See [the combined argument](../README.md) for the other case and the conclusion.

## Which progressions suffice?

Call a position marked if it has a square divisor of the stated kind. At most three positions are marked by 3, since 2 has order six modulo 9. Every other prime marks at most one position. Indeed a repetition would require $p^2\mid 2^e-1$ for some $1\le e\le15$. Trial division of these 15 integers suffices to rule that out for $p\ge5$. [The checker](audit.py) verifies both facts.

Consequently we can select twelve distinct primes from $[5,Z]$ marking twelve distinct positions. In this directory use

| Bound | Value | Number of primes from 5 through the bound |
|---|---:|---:|
| $W$ | 41 | 11 |
| $Y$ | 113 | 28 |
| $X$ | 1800 | 276 |
| $Z$ | 160000 | 14681 |

The selection is only for the coverage argument. The program can visit the same integer in several ways. A prime assigned to a position $k$ prescribes $n\equiv 2^k\bmod p^2$. The following rules specify which sets of assignments generate progressions and which further marks we can require.

* **A.** If two to six of the twelve primes exceed $X$, take any two above $X$. At least six primes from $[5,X]$ must mark distinct unused positions.
* **D.** If seven or more exceed $X$, divide the ordered primes in $(X,Z]$ into three classes by the index modulo three. Some class contains at least three selected primes. Assign the largest two of these. At least one smaller prime in the same class must mark an unused position. The smaller assigned prime therefore cannot be first in its class.
* Otherwise keep eleven of the selected primes through $X$. In **B**, three or more of these eleven exceed $Y$. Assign the largest three. At least eight smaller primes mark unused positions.
* In the remaining case, keep nine of the eleven through $Y$. In **C4** the fourth largest of these nine exceeds $W$. Assign the largest four. At least five smaller primes mark unused positions.
* In **C5** the fourth largest is at most $W$. Assign the largest five. Both the fourth and the fifth must lie in $[5,W]$. At least four smaller primes mark unused positions, so the fifth has index at least four in the list starting at index zero for 5.

For either C branch, at least eleven distinct positions have marks in $[5,X]$. This property concerns the eleven retained before passing to nine. It is safe to enforce it even when the same integer has alternative choices of the twelve primes.

## Traversal and filters

[The main program](progression.cpp) enumerates prime tuples in decreasing order, and assigns them injectively to positions in all possible ways. A deterministic hash places each tuple in exactly one shard. Hash collisions in this partition are harmless since no tuple is discarded or identified with another. Each assignment of $a$ primes generates one odd residue modulo $M=2\prod_{i=1}^a p_i^2$. Start with $M/2$ for odd parity. For prime $p$ add $2^k(M/p^2)((M/p^2)^{-1}\bmod p^2)$ modulo $M$. The program generates these coefficients by successive doublings. Start at the first solution at least 65537 and stop strictly before $2^{64}$.

All CRT calculations use unsigned 128-bit integers. The periods are at most $\max(2Z^4,2X^6,2Y^{10})<2^{71}$. For a period exceeding a 64-bit word there is at most one center, so the narrowed stride is never multiplied by a positive index in that case. Extended Euclid uses signed 64-bit integers with moduli at most $Z^2$. The cumulative sum of first centers is deliberately reduced modulo $2^{64}$.

For a progression of at most 28 centers we test the further marks directly. A table gives the position bit for each residue at primes through 256. Larger prime squares exceed $2^{16}$, so an eligible residue is exactly a power of two from 2 through 65536. We can count distinct unused positions for the table primes and add the number of larger primes matching **any** position. Overcounting can only admit extra candidates. For an odd modulus $d>1$, the rounded quotient $\lfloor n\lfloor 2^{64}/d\rfloor/2^{64}\rfloor$ is exact or one below $\lfloor n/d\rfloor$ when $0\le n<2^{64}$. This justifies the one-subtraction remainder calculation.

For longer progressions $n=n_0+iM$ we mark indices

$$
i\equiv(2^k-n_0)M^{-1}\pmod{p^2}
$$

for unused positions and the required further primes. In A and B we skip the first two of these primes and lower the required count by two, since each can mark at most one position. Counts can include different primes marking the same position. The counter starts at 128 minus the reduced threshold. The top bit then tests whether that threshold was reached. No byte overflows. The product of the smallest nine primes starting at 5 is 33,426,748,355 and exceeds $2^{32}$. Thus each positive remainder below $2^{64}$ has at most eight such prime-square divisors. At most $16\cdot8=128$ marks can land in a counter that starts at most at 127. The program checks the stride and mark-table size limits when it uses them.

In A we next check the six distinct positions through $X$, and in C we check eleven. Finally count distinct marked positions from **all** odd primes through $Z$, including 3. Emit every center passing the filters with a mask having at least fifteen bits. At least one of the chosen tuples must pass every filter for any input satisfying the original fifteen-position condition. Although individual filters can overcount, the emitted mask is computed exactly.

## Independent checks

[The progression audit](crt_audit.cpp) generates prime tuples in increasing order, without sharding, using trial division for primes and Euler inverses with a multiplication check. It builds $x=(n-1)/2$ rather than $n$. Given $x$ modulo $s$, the next digit $b$ is defined by

$$
b\equiv \big((2^k-1)/2-x\big)s^{-1}\pmod{p^2},\qquad x'=x+sb.
$$

Here division by two is modular. The domain in the audit is $2^{15}\le x<2^{63}$. Grouping by the largest assigned prime, compare **all** tuple counts, assignment counts, nonempty progression counts, lengths summed over the progressions, first centers summed modulo $2^{64}$ and counts of directly tested centers. This is a complete second enumeration of the progressions. These moments alone do not verify the filters.

[The row check](resieve.cpp) also traverses every center in [27 selected rows](sample.txt) using ordinary integer division and the second CRT implementation. It compares the full counts including filter passes and witness multisets in those rows. This is a sample, including rows with known hits. The [regression test](regression.py) adjusts the cutoffs to recover $2196376850869726373$ in all five branches. It forces both direct and marked traversal on the same range, then checks that moving the right endpoint excludes the witness.

[The checker](audit.py) independently counts the possible prime tuples by combinations, verifies the $16!/(16-a)!$ assignments per tuple, checks the complete set of shard indices and rows, recomputes every emitted mask and takes the union of the candidates. It also checks all 32,767 odd integers from 3 through 65535 by sieving out multiples of all squares above one and requiring a positive remainder. The numbers with first successes at exponents 1 through 5 are 26564, 5409, 719, 72 and 3 respectively.

[The certificate generator](generate.py) factors the single unmarked remainder for each distinct candidate. It builds Lucas certificates and checks on all 16 positions. The theorem `PowerRemainders.Candidates.all_resolved` in [Candidates.lean](Candidates.lean) states that each listed pair gives exactly one successful position among the sixteen. The Lean kernel checks the conclusion without trusting Python or the factorization routine. Coverage of the list uses the conventional programs above.


## Source versions, data and replay

The published [program](progression.cpp) is the A version. Applying [original.patch](original.patch) recovers the version used in the other four cases. The only change is the extra check at six marks in A. The replay script chooses the same version as the original runs. The input bounds in [batch](batch) are the ones used for the full domain.

Use Bash, GNU core utilities, patch, a compiler supporting C++20, OpenMP and 128-bit integers, and Python 3.10 or later. The raw tables in the Zenodo archive permit a short audit. The repository keeps their hashes and the small summaries. Work in a fresh scratch copy. Supply a positive CPU count as the second argument of a long run.

~~~bash
bash replay.sh quick

# To regenerate all the progression rows when the raw tables are absent
for part in A D B C4 C5
do
    bash replay.sh "$part" 4
done

# Rebuild the independent progression moments and the direct-check sample
bash replay.sh moments 2
bash replay.sh sample 4

# With the raw tables in stats/ and results/ these work without the long runs
bash replay.sh audit
bash replay.sh lean-input
lake env lean -j1 -s32768 Candidates.lean
~~~

The certificate generator alone requires SymPy. The Lean check requires Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1. Use the archive driver for a fresh check with the precise environment. The Lean theorem `attains_sixteen` also checks an input requiring exponent 16 among **all** nonnegative exponents. This input is Leibrand's witness for term 15. Its optimality for term 15 is unnecessary.

Optionally supply a half-open range of shard indices, for example `bash replay.sh A 2 0 16`. In a combined replay use disjoint ranges covering all shard indices. The full branch runs compare with existing files if present, while the audit checks against [120 SHA-256 values](checks/stats.sha256) and the [five moment hashes](checks/moments.sha256). The expected final statistics are given [per shard](checks/shards.csv), [per branch](checks/totals.csv) and [over sampled rows](checks/sample-totals.csv). The point counts refer to visits with multiplicity.

## Original runs on cn19.siue

| Case | Shards | Rackmutt jobs |
|---|---:|---|
| A | 64 | `j-41f75d63`, `j-727aaffd`, `j-3b7a941f`, `j-b9e8d2e5` |
| D | 16 | `j-7142725b` |
| B | 16 | `j-0712d67b` |
| C4 | 8 | `j-b7b178fd` |
| C5 | 16 | `j-a5adfab3` |

Each A job covered sixteen consecutive shards, in the order shown. The final Lean file was regenerated from the complete set of shard data. Job `j-97a97e1b` verified both `all_resolved` and `attains_sixteen`. Both axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The independent progression counts used `j-f7e2831f`. The direct check used `j-caaddf19`. The separate implementations and the exposition were developed by the same AI agent. They are reproducibility and cross-checking measures, with no independent human review implied. The search split is informed by [the earlier work on terms 14 and 15](https://github.com/scottleibrand/squarefree-remainders/tree/b78b48d69e1e3dffb4bb19f58c8ebed914755faf).
