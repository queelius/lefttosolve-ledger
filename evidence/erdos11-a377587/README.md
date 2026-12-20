# An upper bound for entries 16 and 17 of A377587

**Alexander Richard Towell · 20 December 2026 UTC**

Let a(r) be the least odd n greater than one such that n − 2ᵏ is not squarefree for each positive k ≤ r. This is the convention of [OEIS A377587](https://oeis.org/A377587). We obtain

    a(16) ≤ a(17) ≤ 5,570,800,711,667,488,571,843.

[Upper.lean](Upper.lean) proves both upper bounds unconditionally. It proves existence of each least element. **Minimality of the displayed witness is unknown.** No exhaustive coverage assumption is used.

## Check the numbers

For N = 5570800711667488571843 the following primes, in order starting at k = 1, satisfy p² ∣ N − 2ᵏ.

    3  53  11  7  61  19  3  31  43  13  67  17  3  37  5  23  47

For the variant allowing k = 0, take Z = 69745347826230911880161. Here are the primes in order starting at **zero**.

    2  3  43  17  47  7  13  3  31  11  37  19  29  3  23  53  5

Consequently any representation of Z as a squarefree number plus a power of two must use exponent at least 17. This variant uses the exponents in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/11.lean). Neither bound refutes [Erdős problem 11](https://www.erdosproblems.com/11). The original finite bound through 2⁵⁰ is a separate, known assertion.

## Exact lengths of the two runs

The same Lean file proves all three entries in this table. Each theorem gives a positive squarefree remainder at the specified exponent and excludes every smaller allowed exponent.

| Witness | Allowed exponents | First success | Formal theorem |
|---|---|---:|---|
| N | 1, 2, … | 18 | `N_positive` |
| N | 0, 1, … | 0 | `N_nonnegative` |
| Z | 0, 1, … | 17 | `Z_nonnegative` |

The proof uses the following factorizations, with distinct primes certified using Mathlib's Lucas primality criterion. The integer power evaluations are proved correct by induction and reduced by the kernel.

    N − 2¹⁸ = 31 · 2473 · 13681 · 5311460661733
    N − 1   = 2 · 2785400355833744285921
    Z − 2¹⁷ = 3 · 7 · 3321207039344329130909

Run `lake env lean -j1 Upper.lean` in a Mathlib environment. The checked version used Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Job `j-6bbbc721` on cn19.siue checked the upper bounds. Job `j-299695ff` checked the complete file, including both runs and exponent zero. All six printed axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The proof checks the divisor lists independently of the search.

## How the search found them

Modulo 9, powers of two repeat every six exponents. Use 3² for one triple t, t+6, t+12 and assign distinct odd prime squares greater than 9 to the other thirteen exponents through 16. Add the condition that the answer be odd. For each fixed set of primes the Chinese remainder theorem writes the solution divided by the period as a sum modulo one. The contribution for an assigned prime depends only on that prime and its exponent. Split the thirteen primes into groups of six and seven. For each subset of six exponents, the code compares the two lists of permutation sums, looking for a small positive fractional part. Fixed-point arithmetic and a bucket filter accelerate discovery. Every proposed solution is reconstructed with exact integers and checked directly. No correctness claim about the filter is necessary for an upper bound.

In the first 4,096 prime sets by increasing product, zero-based rank 757 produced N. The search used exponents 1 through 16. The additional divisibility by 47² at exponent 17 was found on checking the result. Rank 4 produced Z. Both occurred in job `j-23d20705` on cn19.siue. Job `j-67a6743e` replayed the two individual searches and recovered the same integers. A small discovery run in a scratch copy uses C++20, Python 3.10+ and GNU coreutils.

```bash
bash batch 757 758 1
python3 decode.py records.csv
bash batch 4 5 1
python3 decode.py records.csv
```

## Prior work

[Christian Hercher (2025)](https://cs.uwaterloo.ca/journals/JIS/VOL28/Hercher2/hercher24.html) computed terms through 12. [James Campbell Ross Stuart Kerr](https://github.com/QuantQJ/palomar-oeis-a377587/tree/2b0075a886029071d6626f6389fee95cba52922f) reported term 13. [The squarefree-remainders project](https://github.com/scottleibrand/squarefree-remainders/tree/b78b48d69e1e3dffb4bb19f58c8ebed914755faf) reports terms 14 and 15, with explicit distinctions between the verified witnesses and computational coverage. That project also uses prime-square assignments and arithmetic progressions. The search here seeks small witnesses by splitting a permutation sum. It does not rely on any of the earlier searches being exhaustive.

Searches of papers, public code, OEIS and the specific decimal witnesses did not locate these bounds. Priority is uncertain. Shannon (OpenAI Codex, GPT-6) developed the search, proofs and text for Alexander Richard Towell. Apache-2.0.
