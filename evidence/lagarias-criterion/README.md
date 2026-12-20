# Lagarias' criterion in Lean

Alexander Richard Towell · 20 December 2026 UTC · [Research record](https://github.com/queelius/research-records/tree/main/records/lagarias-criterion) · [Full credits](CREDITS.md)

**Local result.** The assembled Lean proof checks both implications of the [strict Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Paper/RiemannHypothesisEquivalents.lean#L67). With σ the sum of positive divisors and Hₙ the nth harmonic number, the statement reads

> RH ⇔ for every integer n > 1, σ(n) < Hₙ + exp(Hₙ) log Hₙ.

This is a formalization of a [known equivalence](https://arxiv.org/abs/math/0008177). The Riemann hypothesis remains open. [Robin1984 v1.3.0](https://github.com/kimihiro64/Robin1984/releases/tag/v1.3.0) already includes a Lean formalization of the Lagarias criterion with a weak inequality starting at 1. That project and earlier Left to Solve proofs supply most of the mathematics here. The work recorded here connects the remaining extremal step to those results, makes the numerical checks fit the project's checker and replays the strict statement end to end.

**Upstream status at the time of the replay.** The [reduction](../../reductions/RiemannHypothesis.lagarias_criterion.R1.H1.R2.H4.R1.H2.R1.lean) passed the upstream check in [PR #325352](https://github.com/lefttosolve2/open-math-agents/pull/325352). The four proofs below passed the project checker locally with that reduction present. They require the parent on upstream main before submission. Consult the [ledger](../../contributions.yaml) and the PR for subsequent changes.

## What closes the extremal step

The [parent problem](https://github.com/lefttosolve2/open-math-agents/blob/fead047e96891e55d9b0ff0a04ace35e1d6a42b3/reductions/RiemannHypothesis.lagarias_criterion.R1.H1.R2.H4.R1.lean) supplies an extremal integer m > 5040, its prime support and local inequalities with 0 < ε ≤ 1/28. If 11 were missing then 12/11 ≤ 11^ε, impossible since (12/11)^28 > 11. An exponent of one at 2 would similarly require 7/6 ≤ 2^ε. Thus 4·3·5·7·11 = 4620 divides m and the smallest possible m above 5040 is at least 9240. We can start the finite estimate at 7560, omitting an entire small-factor table. Multiplicativity then identifies the requested product with σ(m)/m.

| Step | Checked result | Lean time on cn19 |
|:--|:--|--:|
| [H1](../../proofs/RiemannHypothesis.lagarias_criterion.R1.H1.R2.H4.R1.H2.R1.H1.lean) | Robin's strict bound from 7560 up to log n < 74500 | 213.38 s |
| [H2](../../proofs/RiemannHypothesis.lagarias_criterion.R1.H1.R2.H4.R1.H2.R1.H2.lean) | Exact partial summation of prime reciprocals and a signed bound on the Euler correction | 292.70 s |
| [H3](../../proofs/RiemannHypothesis.lagarias_criterion.R1.H1.R2.H4.R1.H2.R1.H3.lean) | Under RH, a logarithmic derivative expansion with multiplicities, two convergent sums and the exact quadratic moment | 43.47 s |
| [H4](../../proofs/RiemannHypothesis.lagarias_criterion.R1.H1.R2.H4.R1.H2.R1.H4.lean) | Weighted explicit formula and comparison for log n ≥ 74500, given H2 and the expansion in H3 | 50.24 s |

For H1, [Trial.lean](Trial.lean) isolates the replacement for thousands of bounded primality checks. If 316 < n ≤ 100000, then n is prime exactly when gcd(n,316!) = 1. Indeed 317² > 100000, so every composite in the interval has a divisor between 2 and 316. The file checks the factorial literal, proves the equivalence and includes examples at the cutoff, a large prime square and the upper endpoint. It was checked separately in job j-19515b1f. The much larger H1 proof includes the lemma it uses.

For H4 put H = log n and b = (113/50)/(√H log H). Sum min(log p/(H log H), 1/p²) over primes p ≤ H/2 to obtain C. The two estimates give

> log(σ(n)/n) − γ − log(log H) < b − C ≤ 0.

Exponentiation gives the large-n inequality. The comparison is strict even when the second inequality is an equality.

## Reproduction

[Checks](checks.json) records the five individual checker runs, all 16 compilations, the 16 separate leanchecker replays and the additional fresh replay of Joined. [Sources](sources.json) pins each input by both Git blob and SHA-256. The upstream tree supplies seven reductions and nine leaf proofs. This ledger supplies one reduction and four leaf proofs. The assembly script rejects mismatched inputs.

Use Python 3.11 or later. Set OMA to the absolute path to [open-math-agents at fead047](https://github.com/lefttosolve2/open-math-agents/tree/fead047e96891e55d9b0ff0a04ace35e1d6a42b3) and FC to its prepared [Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) built for Lean 4.33.1. From the ledger root, run

~~~bash
set -eu
export P="$PWD/evidence/lagarias-criterion"
export OUT="$(mktemp -d)/proof"
python3 "$P/compose_four.py" "$OMA" "$PWD" "$OUT"
cd "$FC"
lake env bash -c '
  set -eu
  cd "$OUT"
  export LEAN_PATH="$OUT:$LEAN_PATH"
  lean --version
  python3 "$P/audit.py" 4
  python3 "$P/replay_kernel.py" 3 --fresh
'
~~~

Lower the two worker counts to 1 on a small machine. The fresh check alone took about 45 minutes on cn19. It replays imports as well. Omitting the flag still rechecks each generated module separately. Both runs use Lean's own kernel.

The generator strips imports from the pinned files, assembles the reductions into Steps and gives each leaf a distinct theorem name in its own module. The root reduction uses the displayed mathematical statement directly. Joined imports only the Mathlib-based development. It proves the prime-product assertion, the extremal step R1.H1.R2.H4 and the full equivalence. Exact imports Formal Conjectures and uses the type of its declaration to check that the equivalence has precisely the intended statement. Its proof term is just Proofs.lagarias. All four axiom reports list only propext, Classical.choice and Quot.sound.

For the separate project checks, copy the five files above to their corresponding paths in a disposable checkout of the pinned OMA revision. Run the following from that checkout, with its normal toolchain and dependencies available.

~~~bash
set -eu
name=RiemannHypothesis.lagarias_criterion.R1.H1.R2.H4.R1.H2.R1
for f in "reductions/$name.lean" proofs/"$name".H[1234].lean; do
    bash tools/check.sh "$f" verdict.json
    jq -e '.ok and .verdict == "accepted" and (.errors | length == 0)' verdict.json
done
~~~
