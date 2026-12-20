# A377587 and the worst waiting time below 2⁶⁴

**Alexander Richard Towell · 20 December 2026 UTC**

**The [exhaustive search](lower/README.md) gives a(16) > 2⁶⁴.** Every odd input between 3 and 2⁶⁴ has a positive squarefree remainder at some positive exponent through 16. The maximum first success is exactly 16, even if zero is also allowed. The lower bound depends on computational coverage. The [ten final candidates](lower/small/Candidates.lean) and the [upper bounds](Upper.lean) have Lean proofs.

The [later search](https://github.com/queelius/lefttosolve-ledger/blob/bb4c9cf859338927ad16e377aa93ce9945c0e214/evidence/erdos11-shifts128/README.md) gives a(26) ≤ 97525007016164598008703626625932955841. This 127-bit input first succeeds at 27 under either starting convention.

Let a(r) be the least odd n greater than one such that n − 2ᵏ is not squarefree for each positive k ≤ r. This is the convention of [OEIS A377587](https://oeis.org/A377587). We obtain

    a(16) ≤ a(17) ≤ 5,570,800,711,667,488,571,843
    a(18) ≤ a(19) ≤ 515,708,506,729,544,668,942,859,993

[Upper.lean](Upper.lean) proves both upper bounds unconditionally. It proves existence of each least element. **Minimality of the displayed witnesses is unknown.** No exhaustive coverage assumption is used.

For a complementary question, [the density table](density/README.md) gives certified intervals for the first 110 failure probabilities. This calculation identifies an apparent transcription error at exponent 13 in Hercher's Table 2. A [separate argument](density/variance.md) bounds the variance of the capped first exponent over blocks of odd inputs.

## Check the numbers

For N = 5570800711667488571843 the following primes, in order starting at k = 1, satisfy p² ∣ N − 2ᵏ.

    3  53  11  7  61  19  3  31  43  13  67  17  3  37  5  23  47

For the variant allowing k = 0, take Z = 69745347826230911880161. Here are the primes in order starting at **zero**.

    2  3  43  17  47  7  13  3  31  11  37  19  29  3  23  53  5

Consequently any representation of Z as a squarefree number plus a power of two must use exponent at least 17. This variant uses the exponents in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/11.lean). Neither bound refutes [Erdős problem 11](https://www.erdosproblems.com/11). The original finite bound through 2⁵⁰ is a separate, known assertion.

For W = 515708506729544668942859993, here are the prime-square divisors for exponents **0 through 19**.

    2  3  23  11  13  31  61  3  7  83  59  29  37  3  19  5  47  127  17  3

The same search gives the **prime** P = 44112810128733740988756157. Its list covers exponents **0 through 17**.

    2  23  3  89  31  5  59  53  3  11  7  43  19  29  3  13  47  17

The theorem `prime_nonnegative` certifies primality as well as the exact run. P is 1 modulo 4. This is an unrestricted prime example, outside the class 7 modulo 36 considered by [Harman and Paquin](https://arxiv.org/abs/2610.07214).

## Exact lengths of the runs

The same Lean file proves all five entries in this table. Each theorem gives a positive squarefree remainder at the specified exponent and excludes every smaller allowed exponent.

| Witness | Allowed exponents | First success | Formal theorem |
|---|---|---:|---|
| N | 1, 2, … | 18 | `N_positive` |
| N | 0, 1, … | 0 | `N_nonnegative` |
| Z | 0, 1, … | 17 | `Z_nonnegative` |
| W | 0, 1, … | 20 | `W_nonnegative` |
| P | 0, 1, … | 18 | `prime_nonnegative` |

The proof uses the following factorizations, with distinct primes certified using Mathlib's Lucas primality criterion. The integer power evaluations are proved correct by induction and reduced by the kernel.

    N − 2¹⁸ = 31 · 2473 · 13681 · 5311460661733
    N − 1   = 2 · 2785400355833744285921
    Z − 2¹⁷ = 3 · 7 · 3321207039344329130909
    W − 2²⁰ = 7 · 31 · 2376536897371173589593601
    P − 2¹⁸ = 3 · 530807 · 10158719 · 2726891642887

Run `lake env lean -j1 Upper.lean` in a Mathlib environment. The checked version used Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Job `j-6bbbc721` on cn19.siue checked the upper bounds. Job `j-299695ff` checked the first two witnesses and exponent zero. Job `j-adb490d6` checked the complete file including W and P. All nine printed axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The proof checks the divisor lists independently of the search.

## How the search found them

Modulo 9, powers of two repeat every six exponents. Use 3² for one triple t, t+6, t+12 and assign distinct odd prime squares greater than 9 to the other thirteen exponents through 16. Add the condition that the answer be odd. For each fixed set of primes the Chinese remainder theorem writes the solution divided by the period as a sum modulo one. The contribution for an assigned prime depends only on that prime and its exponent. Split the thirteen primes into groups of six and seven. For each subset of six exponents, the code compares the two lists of permutation sums, looking for a small positive fractional part. Fixed-point arithmetic and a bucket filter accelerate discovery. Every proposed solution is reconstructed with exact integers and checked directly. No correctness claim about the filter is necessary for an upper bound.

In the first 4,096 prime sets by increasing product, zero-based rank 757 produced N. The search used exponents 1 through 16. The additional divisibility by 47² at exponent 17 was found on checking the result. Rank 4 produced Z. Both occurred in job `j-23d20705` on cn19.siue. Job `j-67a6743e` replayed the two individual searches and recovered the same integers. An additional 20,480 sets in job `j-2ab86c94` produced W at rank 13902 and P at rank 17320. Screening the continued runs in job `j-db05ddbf` showed which to check in Lean. The divisor lists above can be verified by ordinary modular arithmetic.

A small discovery run in a scratch copy uses C++20, Python 3.10+ and GNU coreutils.

```bash
bash batch 757 758 1
python3 decode.py records.csv
bash batch 4 5 1
python3 decode.py records.csv
bash batch 13902 13903 1
python3 decode.py records.csv
bash batch 17320 17321 1
python3 decode.py records.csv
```

## Prior work

[Christian Hercher (2025)](https://cs.uwaterloo.ca/journals/JIS/VOL28/Hercher2/hercher24.html) computed terms through 12. [James Campbell Ross Stuart Kerr](https://github.com/QuantQJ/palomar-oeis-a377587/tree/2b0075a886029071d6626f6389fee95cba52922f) reported term 13. [The squarefree-remainders project](https://github.com/scottleibrand/squarefree-remainders/tree/b78b48d69e1e3dffb4bb19f58c8ebed914755faf) reports terms 14 and 15, with explicit distinctions between the verified witnesses and computational coverage. That project also uses prime-square assignments and arithmetic progressions. The search here seeks small witnesses by splitting a permutation sum. It does not rely on any of the earlier searches being exhaustive.

Searches of papers, public code, OEIS and the specific decimal witnesses did not locate these bounds. Priority is uncertain. Shannon (OpenAI Codex, GPT-6) developed the search, proofs and text for Alexander Richard Towell. Apache-2.0.
