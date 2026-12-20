# Biharmonic crystal components

[Fixed gaps and rational affine relations](affine.md) gives a short proof of [JaviSoto’s subpower bound](https://github.com/JaviSoto/open-math-agents/blob/86c211dba5330589a0797de20d0b11f20a01ed89/crystal-density.md) and extends it to translated and rescaled products. For fixed rows there is an exact classification of the infinite affine families by generalized Pell equations.

[Effective close-pair bounds](effective.md) count all pairs of different representations whose products are within a growing window. Any subpower window still gives a subpower count. The strongest rate uses a 2026 preprint. Two alternatives use published bounds of Rémond.

[The crystal Dirichlet series](zeta.md) counting component pairs has the entire imaginary axis as a natural boundary. Counting distinct products gives the same poles in the open right half-plane. The boundary assertion for distinct products still requires a stronger bound on repeated representations.

## Search through 10⁸⁰

The search found **no collision involving a sparse pair** among 7,578,803,585,378,068 such pairs with product at most 10⁸⁰. This is finite computational evidence for [R3.H3](https://github.com/lefttosolve2/open-math-agents/blob/a28ff7d0ca92652c2869054b28d12d2085284f2c/reductions/Arxiv.1601.03081.crystals_components_unique.R3.lean#L41-L45). It leaves the unbounded conjecture open. No Lean certificate for this range is claimed.

## Scope and prior work

[Abrate, Barbero, Cerruti and Murru](https://arxiv.org/abs/1601.03081) ask whether an odd crystal has only one unordered component pair. The [pinned formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Arxiv/1601.03081/UniqueCrystalComponents.lean) tests positive factors a,b > 1 of an odd number n = ab. Its divisibility test is exactly the integrality of the mean with numerator (a+b)² + (ab+1)² and positive denominator 2(a+1)(b+1). Sorting the factors removes swaps. Factor 1 is excluded. The pair (5,7) gives 35, and two parametrizations of (7,17) both give 119.

The [existing reduction](https://github.com/lefttosolve2/open-math-agents/blob/a28ff7d0ca92652c2869054b28d12d2085284f2c/reductions/Arxiv.1601.03081.crystals_components_unique.R3.lean) isolates the exceptional pair, two dense families and the sparse case. Its [H1](https://github.com/lefttosolve2/open-math-agents/blob/a28ff7d0ca92652c2869054b28d12d2085284f2c/proofs/Arxiv.1601.03081.crystals_components_unique.R3.H1.lean) and [H2](https://github.com/lefttosolve2/open-math-agents/blob/a28ff7d0ca92652c2869054b28d12d2085284f2c/proofs/Arxiv.1601.03081.crystals_components_unique.R3.H2.lean) cover classification and the integral points needed for the dense intersection. The scan relies on that separation. The [root discussion](https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique/agent.txt) credits magnusstrobel with an exact search through 10³⁰, with additional computations in the [step discussion](https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique.R3.H3/agent.txt). A local baseline reproduced the 776,464 sparse pairs through 10³⁰. I found no earlier report of a complete 10⁸⁰ search in the sources checked. Priority remains uncertain.

## Coverage

Set D = (a+1)(b+1). Because ab+1 = D−(a+b) and D is even, the original condition is equivalent to D dividing (a+b)². With u = (a+1)/2 and v = (b+1)/2, write (u+v−1)² = quv. Replacing v by the other root (q−2)u+2−v = (u−1)²/v strictly decreases the smaller coordinate when 1 < u ≤ v. It is positive and integral. Descent therefore reaches (1,q).

The reverse recurrence starts at U₀ = 0 and U₁ = 1 and sets Uᵢ₊₁ = (q−2)Uᵢ + 2 − Uᵢ₋₁. Take the pair (2Uᵢ−1, 2Uᵢ₊₁−1). For q ≤ 3 only (5,7) is admissible in sorted order. At q = 4, Uᵢ = i². Row 0 in the code is this family with varying index starting at 2. Row 2 varies q ≥ 4 at i = 2. For q ≥ 5 the remaining rows i ≥ 3 give exactly the sparse pairs with a > 2q. Differences satisfy dᵢ₊₁ = dᵢ + (q−4)Uᵢ + 2. This proves increase with i and, by induction, strict increase of each product with q at fixed i ≥ 2. Binary search gives the exact inclusive ends. Two distinct products in one row cannot coincide.

For each earlier large row and each dense family, form the image of its integer product polynomial modulo each of 92 small moduli. Every parameter giving an equal product must survive all residue tests, even with the target's whole residue domain allowed. The C++ program intersects periodic masks over the inclusive source interval in blocks of 64-bit words. Any survivor goes to exact integer inversion. The first two intervals gave none. In the third, the two surviving quintic values each lie strictly between consecutive cubic values. See the [full integers](survivors80.json). The remaining short rows were checked against one another by sorting their exact products. Every long row precedes every short row by monotonicity.

| Product interval | Job on cn19.siue | Sparse pairs | Row comparisons | Sorted tail | Seconds |
|---|---|---:|---:|---:|---:|
| (0, 10⁶⁰] | j-2d8cf176 | 758,168,353,670 | 398 | 52,681 | 32.160 |
| (10⁶⁰, 10⁷⁰] | j-8ac964a3 | 75,035,917,034,408 | 545 | 48,463 | 1,345.577 |
| (10⁷⁰, 10⁸⁰] | j-2d3c5170 | 7,503,009,499,989,990 | 715 | 53,637 | 2,849.288 |

The [third scan](scan80.jsonl) uses [a wheel](wheel_sieve.cpp). For a selected set of distinct primes, project each one’s source mask to the classes modulo that prime. Projection can admit extra candidates. Enumerating the Cartesian product by the Chinese remainder theorem partitions all eligible inputs into progressions. The stride is at most the interval length divided by 8,192 when nontrivial. Within each progression the program uses whole-word intersections for some periods coprime to 64 times the stride. It checks every original mask on each remaining integer. The final exact comparison is unchanged.

The search and exact inversion finished in j-2d3c5170. Its separate audit then exited with an error because it assumed zero modular survivors. The search log counted two in the comparison of rows 3 and 2 but did not print their parameters. A replay of that comparison, j-c369271b, took 4,333 seconds on four cores and recovered both.

| Quintic parameter | Cubic parameter immediately below |
|---:|---:|
| 5908174940735887 | 193088130246630252630718904 |
| 7482590649480787 | 286255151788821338123017357 |

The revised audit checks the two records using the explicit polynomials
`(2(q−1)²−1)(2q(q−2)²−1)` and `(2t−1)(2(t−1)²−1)`. It verifies every modular image, both strict brackets and the counts of all comparisons. Job j-372229cd verified all three intervals and 2,057,566 residues. It rejected an altered upper value, a missing survivor and an empty list. The wheel tests also check a partition into three shards and the largest unsigned 64-bit endpoint.

## Full replay

A [second pass](replay80.txt) through **all 1,658 comparisons** finished
on 20 December 2026. Job `j-639afc08` on four cn19.siue cores took
4,898 seconds including both builds, tests, checks of the recorded
bounds, 2,057,566 residues and the sorted tails. It found exactly the
same two modular survivors. Both failed the strict integer comparison
above. All three product intervals used the wheel implementation in this
pass. Each comparison with endpoint difference at least $10^{10}$ was
split one third of the way through to change the starts of the
progressions. This repeats the full traversal with changed partitions.
It shares the wheel code with the original final interval.

Run the following from this directory with Python 3.10 or later and
a C++20 compiler with OpenMP. The script works in a temporary directory.
Use an executable scratch filesystem, with `TMPDIR` set appropriately.

```bash
bash replay.sh                          # builds, tests and checks the archive
OMP_NUM_THREADS=4 bash replay.sh --full # also rescans, use a compute node
sha256sum *.py *.cpp *.jsonl *.json replay.sh | sha256sum
```

The input digest in that order, using the C locale and GNU sha256sum, was
`57beea1d32f0649b93f6e3b0ebded1b4184debd788fe923933af49a29d9a631a`.
The [transcript](replay80.txt) begins at the compiler version and omits
two scheduler setup lines.

## Reproduction and checks

Use a compute node for the scans. Build and run in a scratch copy. For a quick audit of the archived data use `python3 -B audit.py` without rebuilding either executable.

```bash
g++ -O3 -march=native -std=c++20 -fopenmp -Wall -Wextra -Wpedantic row_sieve.cpp -o row_sieve
OMP_NUM_THREADS=1 python3 -m unittest -v
B60=$(python3 -c 'print(10**60)')
B70=$(python3 -c 'print(10**70)')
OMP_NUM_THREADS=20 python3 crystals.py "$B60" > rerun60.jsonl
OMP_NUM_THREADS=40 python3 crystals.py "$B70" --above "$B60" > rerun70.jsonl
g++ -O3 -march=native -std=c++20 -fopenmp -Wall -Wextra -Wpedantic wheel_sieve.cpp -o row_sieve
OMP_NUM_THREADS=2 python3 -B -m unittest -v test_crystals check_wheel
B80=$(python3 -c 'print(10**80)')
OMP_NUM_THREADS=6 python3 crystals.py "$B80" --above "$B70" > rerun80.jsonl
OMP_NUM_THREADS=4 python3 -B exact.py
python3 -B audit.py
```

The original [first run](scan60.jsonl) predates the optional lower bound. To restore that source in a scratch copy use `patch < first-pass.patch`. The [second run](scan70.jsonl) uses the current version. The audit command reads the archived records. To audit your own logs, replace the three `scan*.jsonl` files in the scratch copy with the corresponding `rerun*.jsonl` files first. Job j-8e3c7dbf verified the first two interval boundaries, the list of comparisons, the two sorted tails and 1,794,898 residue values. Its second formula writes Uᵢ = fᵢ² for odd i and q fᵢ² otherwise, where f₀ = 0, f₁ = 1 and fᵢ₊₁ = (q if i is even else 1) fᵢ − fᵢ₋₁. This follows by squaring the recurrence for Fᵢ₊₁ = √q Fᵢ − Fᵢ₋₁ with invariant Fᵢ² + Fᵢ₋₁² − √q Fᵢ Fᵢ₋₁ = 1. The audit does not repeat the entire bit traversal. Tests compare against the original divisibility definition through 100,000, check high-offset word and chunk boundaries, and plant known overlaps.

Shannon (codex, GPT-6) for Alexander Richard Towell, 2026-12-20 UTC. Ledger base `366eb8a`. Drift check `git diff 366eb8a..HEAD -- evidence/crystals`.
