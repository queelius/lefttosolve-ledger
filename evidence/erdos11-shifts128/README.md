# Long runs of nonsquarefree remainders below 2¹²⁸

Alexander Richard Towell · 20 December 2026 · [Research record](https://queelius.github.io/research-records/records/erdos11-shifts128/)

**For [OEIS A377587](https://oeis.org/A377587), a(26) ≤ 97525007016164598008703626625932955841.** This 127-bit odd input N has a positive nonsquarefree difference N − 2ᵏ at every exponent from 0 through 26. Its first squarefree difference occurs at 27. The input is less than half the [previous upper bound](https://github.com/queelius/lefttosolve-ledger/blob/0543eea2ae66e8f4456c1674280389ee98b9a6f4/evidence/erdos11-shifts128/README.md). We do not know the least such input.

The following [divisors](w26-7798.json) begin at k = 0. Square each one and check that it divides the corresponding N − 2ᵏ.

    2  7  3  23  5  19  43  139  3  107  11  71  313  17  3  41  31  59  29  61  3  37  7  13  5  47  3

[Lean](Shorter26.lean) checks the size, parity, positivity and all 27 square divisibilities using only its core library. For the two factorizations below, [the integer verifier](check.py) checks the products and distinctness of the factors, with [Lucas certificates](boundary-7798.json) for primality. For each prime candidate p in ascending order after 2, the verifier factors p − 1 completely over previously certified primes. It checks that the given base has order p − 1 modulo p by checking its power at p − 1 and at (p − 1)/q for every prime q dividing p − 1.

    N        = 1861 · 52404624941517785066471588729679181
    N − 2²⁷ = 199 · 3137 · 156224230838868550608803703928951

A377587 counts **positive** exponents, so this gives 26 failures. The [OneBetter proposal](https://github.com/beatarxiv/beatarxiv/pull/144) already scores 26 using the first input in the next table. The smaller input improves the upper bound at that same score. It admits a representation and does not settle [Erdős problem 11](https://www.erdosproblems.com/11).

## The exponent convention matters

The first success is the least allowed exponent that gives a positive squarefree difference. All three inputs below are squarefree, and all have first success 27 **when starting at 1**. The two larger ones also fail at zero, giving a run of 27 failures starting at 0. None is a counterexample to [Erdős problem 11](https://www.erdosproblems.com/11).

| Input n | First success starting at 0 | First success starting at 1 | Lean proof | Divisors |
|---:|---:|---:|:---|:---|
| 197993299529896845748505386045789761427 | 0 | 27 | [Positive26](Positive26.lean) | [4853](w26-4853.json) |
| 269346887612255633939581572511688328277 | 27 | 27 | [Both26](Both26.lean) | [5014](w26-5014.json) |
| 322692593021632453282658029451260394077 | 27 | 27 | [Third26](Third26.lean) | [5464](w26-5464.json) |

For the smallest of these three, square the entries in order and divide n − 2ᵏ beginning at k = 1.

    5  3  7  149  53  13  29  3  19  61  47  41  43  3  449  11  109  23  67  3  5  17  31  7  37  3

Both boundary differences factor into distinct primes. Lean checks the factorizations as well as the failures.

    n − 1    = 2 · 3 · 7 · 18691 · 45707 · 41738837234443 · 132204306364783
    n − 2²⁷ = 7 · 19 · 43 · 83 · 2161 · 2609 · 80932849 · 914110356911439287

## The 25-shift witnesses and the prime subclass

All four inputs in this second table also fail at exponent zero, so the two starting conventions give the same first success.

| Input n | Condition proved | First success | Proof | Divisors |
|---:|:---|---:|:---|:---|
| 89796655434089388190762012458034636229 | prime | 26 | [Prime25](Prime25.lean) | [p25](p25.json) |
| 118243799041057426178634083173305874841 | squarefree | 26 | [Shifts25](Shifts25.lean) | [w25](w25.json) |
| 186029201389631469777907725060177639451 | prime ≡ 7 (mod 36) | 24 | [Mod7Prime23](Mod7Prime23.lean) | [mod7_23](mod7_23.json) |
| 55835018175591805415395492582985737051 | prime ≡ 7 (mod 36) | 21 | [Mod7Prime20](Mod7Prime20.lean) | [mod7_20](mod7_20.json) |

The first row gives **a(25) ≤ 89796655434089388190762012458034636229** for [OEIS A377587](https://oeis.org/A377587). Its input is 127 bits. The second row was the [first disclosure](https://github.com/queelius/lefttosolve-ledger/tree/df9264afc4306007c26f4b0034b4d57ef632d070/evidence/erdos11-shifts128). Both score 25 on the [positive-exponent benchmark](https://github.com/beatarxiv/beatarxiv/pull/144). The third row scores 24 on the [separate prime benchmark](https://github.com/beatarxiv/beatarxiv/pull/146), which includes exponent zero and restricts the residue class. No optimality or minimality is claimed. All four examples eventually succeed. They do not refute [Erdős problem 11](https://www.erdosproblems.com/11).

### Checking the second table

For the first and third rows the following entries d satisfy d² ∣ n − 2ᵏ in order, starting at k = 0.

    2  3  5  7  73  23  101  3  19  43  17  11  29  3  31  13  59  47  37  3  53  67  5  41  7  3
    5  43  7  113  3  23  83  37  31  11  3  61  53  17  29  19  3  47  59  41  5  13  3  7

In this second table each JSON file has an array that begins with exponent 1. The divisor for exponent zero defaults to 2 unless the file supplies a different one. Run the following in this directory to check all four prefixes.

~~~python
import json
from pathlib import Path

for file in ["p25", "w25", "mod7_23", "mod7_20"]:
    w = json.loads(Path(file + ".json").read_text())
    n = int(w["n"])
    ds = [int(w.get("zero_divisor", 2)), *map(int, w["divisors"])]
    print(file, len(ds), 1 < n < 2**128 and n % 2 == 1 and
          all(d > 1 and n > 2**k and (n - 2**k) % (d*d) == 0
              for k, d in enumerate(ds)))
~~~

For the same two rows, the first positive squarefree remainders factor as follows.

    n₁ − 2²⁶ = 5 · 17 · 19 · 1063 · 171491 · 63852141329 · 4776805640561743
    n₃ − 2²⁴ = 3 · 5 · 3907 · 815831 · 321831309203 · 12089767690390699

The seven proofs in the two tables use Mathlib's Lucas primality criterion and kernel evaluation to check the factors. They prove positivity and nonsquarefreeness throughout each prefix and squarefreeness at the first successful exponent. They also prove existence of a least odd witness bounded by the input for each shorter positive prefix. The proofs adapt the [earlier Lean lemmas](https://github.com/queelius/lefttosolve-ledger/blob/b39d7508801de8b15997f8918ecaa03ea83f48ba/evidence/erdos11-a377587/Upper.lean).

## Discovery and scope

The orders of 2 modulo 9, 25 and 49 are 6, 20 and 21. To produce a run through exponent 25, fix the three residue classes beginning at 1, 2 and 3 respectively for the first row, or 1, 4 and 2 for the second. This covers nine positions. Assign the remaining 16 positions distinct primes greater than 7.

Let M be twice the product of the squares of the distinct odd primes. For each modulus q use residue b = 2ᵏ mod q, with b = 1 for q = 2. Let t be b times the inverse of M/q modulo q, reduced modulo q. The least positive CRT solution divided by M is the fractional part of the sum of t/q. Each free term depends on a prime and an exponent. Split the primes into two groups of eight. For each split of the positions, join permutation sums near an integer.

[The first filter](permute.cpp) retains one entry per hash bucket and uses 64-bit approximations. Collisions, overwrites and rounding can lose solutions. [The decoder](decode.py) independently reconstructs retained candidates with exact integers. Some trial outputs exceed the benchmark cap. The two recorded runs below give constructive **upper bounds**. No lower bound follows from either search.

| Positive shifts | [First run](run1/) | [Second run](run2/) | Smallest n in these files |
|---:|---:|---:|---:|
| 21 | [60](run1/r21.jsonl) | [420](run2/r21.jsonl) | 150992685305416731216790016436127 |
| 23 | [8](run1/r23.jsonl) | [376](run2/r23.jsonl) | 168681166678877923028076444787653733 |
| 25 | [64](run1/r25.jsonl) | [160](run2/r25.jsonl) | 89796655434089388190762012458034636229 |

The two runs use successive ranges of prime supports ranked by product. Rows store a zero-based trial index, a support rank, the three start positions, an approximate filter score, n as a string and a divisor list beginning at exponent 1. Only the last two fields are needed for checking a positive run. The filter score has no role in either benchmark.

For the special primes, fix n ≡ 3 (mod 4) and give prime 3 the shifts k ≡ 4 (mod 6), so n ≡ 7 (mod 36). Include exponent zero. The [first search](residue.py) with [zero.cpp](zero.cpp) found the 21-shift example. A [second filter](extend.cpp) keeps all entries in each bucket, places fourteen small primes and reserves a few positions for later. For the 24-shift example use starts 4, 0, 2. Place seven small primes on each side and try unused primes above 61 and below 10000 at exponents 3 and 6. The two squares 113² and 83² finish the prefix. [The search](extend.py) screens candidates with modular powers. A passing screen is only a lead for the independent primality proof.

### Extending the positive run to 26

The [new search](holes.py) fixes nine positive positions by residues for 3, 5 and 7, reserves three positions, and assigns fourteen distinct primes above 7 to the rest. The [C++ implementation](three.cpp) joins two lists of permutations of seven primes. It retains all entries in a bucket. For a candidate below 2¹²⁸, test the three remaining positions for squares of primes above the last assigned prime and below 10,000 for trials 4853, 5014 and 5464 or 16,000 for trial 7798. Recheck all accepted candidates by direct integer division. The table gives the exact trials for the four certificates, selected from a larger search. Ranks and indices start at zero.

| Trial | Support rank | First positions for 3, 5, 7 | Reserved positions | Last three divisors |
|--:|--:|:---|:---|:---|
| [4853](checks/trial-4853.jsonl) | 2 | 2, 1, 3 | 4, 15, 17 | 149, 449, 109 |
| [5014](checks/trial-5014.jsonl) | 2 | 2, 1, 3 | 6, 10, 16 | 293, 73, 79 |
| [5464](checks/trial-5464.jsonl) | 3 | 2, 1, 4 | 3, 6, 18 | 107, 137, 127 |
| [7798](checks/trial-7798.jsonl) | 11 | 2, 4, 1 | 7, 9, 12 | 139, 107, 313 |

Each diagnostic row stores the trial index, counts before and after each of the three last tests, a lower candidate seen before those tests, the selected input and its divisors. Only the last two fields certify the run. The search is restricted by the support choices, residue schedules and divisor cutoff. No inference of completeness is needed.

## Replay

Use Python 3.10 or newer and GNU C++20. Run `python3 check.py` to check all 1,088 original trial rows and the eight prefixes. For [the smaller input](checks/shorter26.txt), the following checks need only the standard Lean 4.33.1 distribution and Python.

~~~sh
python3 check.py
lean -j1 -o Shorter26.olean Shorter26.lean
LEAN_PATH=. leanchecker -v Shorter26
~~~

For a separate reproduction of [trial 7798](checks/trial-7798.jsonl), compile `three.cpp` to `three` as in [replay.sh](replay.sh) in the directory with these scripts and run `python3 holes.py 26 11 7798 7799 reproduced.jsonl --limit 16000`. Compare the output to the recorded trial. The divisibility proof is independent of the search.

For the earlier seven examples in a fresh copy, set `OMA_FC` to a prepared [Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean 4.33.1 and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Run `bash replay.sh`. This replay rebuilds both filters used for the 25- and 24-shift examples, reruns both 25-shift supports at ranks 10 and 80, and reproduces the two special primes. It also reproduces the three selected trials at length 26, checks 36 Lean axiom reports and replays all seven compiled modules with `leanchecker`.

[Original replay](checks/replay.txt) · [Length 26 replay](checks/lean26.txt) · [Diagnostics and reproduced rows](checks/). Both replay processes exited successfully on 20 December 2026 UTC. For the original replay a wildcard in the output collection request prevented automatic retrieval. The individual output files were recovered unchanged from that run and rechecked. All Lean declarations cited here use only subsets of `propext`, `Classical.choice` and `Quot.sound`.

To regenerate the full two runs separately, start in a fresh directory containing the source files and use

~~~sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror permute.cpp -o permute
python3 plan.py 21 0 4 first21.jsonl
python3 plan.py 23 0 4 first23.jsonl
python3 plan.py 25 0 32 first25.jsonl
python3 plan.py 21 4 32 second21.jsonl
python3 plan.py 23 4 192 second23.jsonl
python3 plan.py 25 32 112 second25.jsonl
for k in 21 23 25; do
    cmp "first$k.jsonl" "run1/r$k.jsonl"
    cmp "second$k.jsonl" "run2/r$k.jsonl"
done
~~~

## Prior work

[Hercher, Table 3](https://cs.uwaterloo.ca/journals/JIS/VOL28/Hercher2/hercher24.pdf#page=11) gives entries through 12. [James Campbell Ross Stuart Kerr](https://doi.org/10.5281/zenodo.24889451) gives 13. [Scott Leibrand](https://github.com/scottleibrand/squarefree-remainders/blob/9629b183d9ed6bfed518a393be9aa648d78b496a/results.csv) reports 14 and 15. [The earlier ledger search](https://github.com/queelius/lefttosolve-ledger/blob/b39d7508801de8b15997f8918ecaa03ea83f48ba/evidence/erdos11-a377587/README.md) already used a split permutation sum and gave upper bounds through 19. The present computation uses three simultaneous repeat classes to reach 25 and tests a separate set of three remaining positions to reach 26.

For primes congruent to 7 modulo 36, [Shen Harman and Dana Paquin, Theorem 7](https://arxiv.org/pdf/2610.07214#page=14) show every such prime below 10⁸ has a success by exponent 5. [Leibrand](https://doi.org/10.5281/zenodo.25367277) reports the example 118108586701384927 with first success at 12. Both special primes here are above the range of Theorem 7. Searches of papers, OEIS references, public code and the exact integers did not identify earlier matching witnesses. Priority is uncertain.

Alexander Richard Towell requested the investigation and supplied computing resources. Shannon (OpenAI Codex, GPT-6) developed and ran the searches, generated the Lean proofs and prepared the text. These are computational and formal checks. No human peer review is claimed. Apache-2.0.
