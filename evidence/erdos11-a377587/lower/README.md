# The worst first success below 2⁶⁴ is 16

**Alexander Richard Towell · 20 December 2026 UTC**

For every odd $1<n<2^{64}$ there is a $1\le k\le16$ with $n-2^k$ positive and squarefree. Thus [OEIS A377587](https://oeis.org/A377587) satisfies

$$
2^{64}<a(16)\le a(17)\le5570800711667488571843.
$$

The lower bound is a computer-assisted result. The upper bound has a [standalone Lean proof](../Upper.lean). The witness $2196376850869726373$, reported by [Leibrand for term 15](https://doi.org/10.5281/zenodo.25386889), needs exponent 16 **even if $2^0$ is allowed**. This gives an exact worst case under either convention. It uses no minimality claim for that witness.

## Why the search is exhaustive

1. The [initial sieve](small/audit.py) checks all 32,767 odd inputs between 3 and 65535.
2. For $65537\le n<2^{64}$ all sixteen differences are positive and odd. Suppose all fail. At two distinct positions there could be prime-square divisors with bases exceeding 160,000. [The large-square search](high/README.md) rules out this possibility by enumerating events and their possible pairs. It finds zero full runs among 288,212,216 admissible pairs.
3. Otherwise at least fifteen positions have prime-square divisors with bases through 160,000. The five [small-prime cases](small/README.md) cover all such inputs. They generate 52,039,204,320 assignments and make 27,481,244,284,234 visits to centers, counting repetitions. There are 202 emissions but only ten distinct integers. The [table](small/candidates.csv) gives the successful exponent and the certificates for each. [Lean](small/Candidates.lean) checks that each has exactly one successful exponent in the window. Thus none is a full run of failures.

Every nonsquarefree positive integer has a prime-square divisor, so these alternatives suffice. The two searches may overlap. The ten integers are complete for the small-prime case and need not include every input with fifteen failures. The first successful exponent among them can be as small as 1. Two of them reach 16.

| Case | Prime tuples | Assignments | Center visits | Emissions | Distinct |
|---|---:|---:|---:|---:|---:|
| A | 103,744,810 | 24,898,754,400 | 4,630,298,330,824 | 0 | 0 |
| D | 34,562,400 | 8,294,976,000 | 1,495,151,104,564 | 0 | 0 |
| B | 2,511,496 | 8,438,626,560 | 10,987,806,293,524 | 1 | 1 |
| C4 | 2,380 | 103,958,400 | 1,466,107,198,955 | 7 | 3 |
| C5 | 19,656 | 10,302,888,960 | 8,901,881,356,367 | 194 | 10 |

## Checks and scope

The range argument and implementation are conventional mathematics and computation. The kernel checks the ten reported certificates and the example requiring 16. It does not check coverage of the search. A second CRT enumeration checks the progression counts, nonempty lengths and first moments for every maximum prime. A separate direct sieve checks 27 sampled rows with 21,795,575,013 center visits. [The large-prime audit](high/README.md#independent-checks) includes an independent event count and first moment over the full domain, and a second sieve for 256 selected blocks.

[Hercher's Theorem 5](https://cs.uwaterloo.ca/journals/JIS/VOL28/Hercher2/hercher24.pdf) verifies the range below $2^{50}$ with exponent at most 13. [Kerr](https://doi.org/10.5281/zenodo.24889451) and [Leibrand](https://doi.org/10.5281/zenodo.25386889) report terms 13, 14 and 15. The division into rare pairs and progressions follows [the latter project](https://github.com/scottleibrand/squarefree-remainders/blob/b78b48d69e1e3dffb4bb19f58c8ebed914755faf/paper/main.tex). The programs, partitions and audits here are separate. Searches for a corresponding bound at sixteen did not establish priority. None of these finite computations settles [Erdős problem 11](https://www.erdosproblems.com/11).

The two directories have replay instructions, small controls, source code, expected totals and hashes of the full tables. The accompanying research archive carries the detailed tables. Shannon (OpenAI Codex, GPT-6) developed the programs, proofs and text for Alexander Richard Towell. Apache-2.0.
