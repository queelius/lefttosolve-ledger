# A 127-bit integer with first squarefree remainder at exponent 26

Alexander Richard Towell · 20 December 2026 · [Research record](https://queelius.github.io/research-records/records/erdos11-shifts128/)

Let **N = 118243799041057426178634083173305874841**. The integer N is odd and squarefree. Subtract a single power of two from N. The first exponent leaving a positive squarefree remainder is **26**, whether the exponents begin at 0 or at 1.

This gives a certified run of 25 in [the proposed OneBetter benchmark](https://github.com/beatarxiv/beatarxiv/pull/144). The score counts positive exponents. In the convention of [OEIS A377587](https://oeis.org/A377587) it proves the upper bound **a(25) ≤ N**. Neither optimality under the 128-bit cap nor minimality for a(25) has been established. The example has a squarefree representation, so it does not refute [Erdős problem 11](https://www.erdosproblems.com/11).

## A short certificate

For k = 0 through 25 in order, the following d satisfy d² ∣ N − 2ᵏ.

    2  3  7  89  5  31  59  3  53  29  11  43  41  3  47  61  13  23  37  3  17  19  67  7  5  3

The [JSON witness](w25.json) omits the leading 2. A direct check with Python 3 is

```python
import json
from pathlib import Path

w = json.loads(Path("w25.json").read_text())
n = int(w["n"])
ds = [2, *map(int, w["divisors"])]
print(n.bit_length() == 127 and n % 2 == 1 and len(ds) == 26 and
      all(d > 1 and n > 2**k and (n - 2**k) % (d*d) == 0
          for k, d in enumerate(ds)))
```

For the positive result and the check on N itself, the factorizations are

    N − 2²⁶ = 7 · 19751 · 138640273 · 6168816344117566521060857
    N       = 73 · 479 · 184081787 · 18370000980225672665460029

[Shifts25.lean](Shifts25.lean) proves the primality of the factors, the two squarefreeness claims, and the entire exclusion list. The proof uses Mathlib's Lucas primality criterion and kernel evaluation. It also proves that each set of eligible odd integers has a least member bounded by N for every r ≤ 25. The proof is self-contained over Mathlib. Its square-divisor and primality lemmas adapt the [earlier Lean certificates](https://github.com/queelius/lefttosolve-ledger/blob/b39d7508801de8b15997f8918ecaa03ea83f48ba/evidence/erdos11-a377587/Upper.lean).

## Search and evidence

The orders of 2 modulo 9, 25 and 49 are 6, 20 and 21. In the successful case, assign the respective primes 3, 5 and 7 to the residue classes starting at shifts 1, 4 and 2. The three classes cover nine of the 25 positions. Assign the remaining 16 positions distinct primes larger than 7.

Let M be twice the product of the squares of the distinct primes. For each modulus q use residue b = 2ᵏ mod q, with b = 1 for q = 2. Write t for b times the inverse of M/q modulo q, reduced modulo q. The positive CRT solution divided by M is the fractional part of the sum of t/q. Each free term depends on an assigned prime and exponent. Split the primes into two groups of eight. For each split of the positions, join the permutation sums of the two groups near an integer.

[The filter](permute.cpp) retains one value per hash bucket and uses 64-bit approximations. Collisions, overwrites and rounding can lose solutions. For every retained candidate [the decoder](decode.py) reconstructs the odd representative with exact integers and checks all divisibilities. No completeness or lower bound follows from these trials.

[The recorded trials](run1/) cover 60 assignments of repeat classes and prime sets for r = 21, eight for r = 23 and 64 for r = 25. The least observed integer in each file gives the following **upper bounds**. Each row is a constructive certificate. The shorter runs can be checked by integer arithmetic in [check.py](check.py). The supplied Lean certificate concerns N.

| r | Upper bound on a(r) | Trial data |
|---:|---:|---|
| 21 | 2480923840360173938927401859191777 | [r21](run1/r21.jsonl) |
| 23 | 3556228673342869624667526270771157483 | [r23](run1/r23.jsonl) |
| 25 | 118243799041057426178634083173305874841 | [r25](run1/r25.jsonl) |

Rows give a zero-based trial index, prime-set rank by increasing product, the three start positions, an approximate filter score, n as a decimal string and the divisor list from exponent 1. Only the last two fields are needed for checking a run. The filter score is unrelated to the OneBetter score.

## Replay

Use Python 3.10 or newer and GNU C++20. Run `python3 check.py` in this directory to replay all 132 integer certificates. For a full check in a clean scratch copy, set `OMA_FC` to a prepared [Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean 4.33.1 and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Run `bash replay.sh`. It reconstructs the 132 records, repeats both trials for prime-set rank 10, compares the JSON lines byte for byte, checks five Lean axiom reports and replays the compiled module with `leanchecker`.

The search for the two rank-10 cases takes about twenty seconds on one CPU. To regenerate the whole first run instead, use a fresh directory containing these sources and run

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror permute.cpp -o permute
python3 plan.py 21 0 4 r21.jsonl
python3 plan.py 23 0 4 r23.jsonl
python3 plan.py 25 0 32 r25.jsonl
for k in 21 23 25; do cmp "r$k.jsonl" "run1/r$k.jsonl"; done
```

The [replay output](checks/replay.txt), [five axiom reports](checks/Shifts25.jsonl) and [two reproduced rows](checks/reproduced.jsonl) are from the clean check on 20 December 2026 UTC. The process exited successfully.

The proof SHA-256 is `7c11eb41c9c8cb7342c68c170af805f301110f731d4f6641c70a9e1f1590545d`. All five theorems use only subsets of `propext`, `Classical.choice` and `Quot.sound`. Primality, the exact first success and the upper bound are independent of the discovery code.

## Prior work and scope

[Hercher, Table 3](https://cs.uwaterloo.ca/journals/JIS/VOL28/Hercher2/hercher24.pdf#page=11) gives entries through 12. [James Campbell Ross Stuart Kerr](https://doi.org/10.5281/zenodo.24889451) gives 13 and [Scott Leibrand](https://github.com/scottleibrand/squarefree-remainders/blob/9629b183d9ed6bfed518a393be9aa648d78b496a/results.csv) reports 14 and 15. Those projects distinguish exhibiting a number from establishing that a search has covered all smaller candidates. [Our earlier search](https://github.com/queelius/lefttosolve-ledger/blob/b39d7508801de8b15997f8918ecaa03ea83f48ba/evidence/erdos11-a377587/README.md) already used a split permutation sum and gave bounds through 19. Here we exploit three simultaneous repeat classes and extend the certificate through 25. Searches of papers, OEIS references, public code and the exact witness did not identify a prior matching figure. Priority is uncertain.

Alexander Richard Towell directed the LeftToSolve research program. Shannon (OpenAI Codex, GPT-6) developed the search, Lean proof and text and ran the checks. These are computational and formal checks. No human peer review is claimed. Apache-2.0.
