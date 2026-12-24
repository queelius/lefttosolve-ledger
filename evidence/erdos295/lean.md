# Kernel-checked finite harmonic gap and short-length denominator bounds

Alexander Richard Towell · 24 December 2026 UTC

For $n \le \ell$ put $B(n,\ell) = \sum_{j=n}^{\ell} 1/j$ and
$T(n) = \min(\sqrt{n}, 5\cdot 10^{12})$. The Lean development in this
directory formalizes the two-sided finite harmonic gap from
[the extended harmonic calculation](../erdos314/near.md) and derives the
ordered-subset denominator-removal theorem of
[the first-length note](crossing.md) directly inside the Lean 4.33.1
kernel.

## Checked results

All declarations live in `HarmonicWindow` and depend only on the three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Two-sided harmonic gap ([ERootGaps.lean](ERootGaps.lean), `root_gap`).**
   For every $37 \le n \le 10^{100000000}$ and $n \le \ell$, provided
   either $B(n,\ell) \le 1$ or $108 \le n$,
   $$
     1 < \lvert B(n,\ell) - 1 \rvert \, n^2 \min(\sqrt{n}, 5\cdot 10^{12}).
   $$
   In [EApprox.lean](../erdos314/EApprox.lean), `harmonic_bridge_centered`
   widens the analytic bridge from $0 < Z \le 1$ to $\lvert Z - c \rvert \le 1$
   while preserving the original signature of `harmonic_bridge`.

2. **Ordered-subset harmonic bound and denominator cap ([EDenominators.lean](EDenominators.lean)).**
   - `sum_inv_le_Ico` / `sum_inv_le_block`: among all finite sets
     $R \subset [n, \infty)$ of cardinality at most $k$, the consecutive
     block $[n, n+k)$ maximizes $\sum_{d \in R} 1/d$.
   - `large_denominators_le`: for $37 \le n \le 10^{100000000}$,
     $n \le \ell$ with $B(n,\ell) \le 1$ (so the crossing length is
     $h(n) = \ell - n + 2$), any $j \ge 0$, and any finite set
     $S \subset [n,\infty)$ with $\sum_{d \in S} 1/d = 1$ and
     $\lvert S \rvert \le h(n) + j$, at most $j$ denominators in $S$
     satisfy $d \ge (j+1) n^2 \min(\sqrt{n}, 5\cdot 10^{12})$.
   - `first_length_denom_lt` ($j = 0$): every denominator in a length-$h(n)$
     representation is strictly below $n^2 \min(\sqrt{n}, 5\cdot 10^{12})$.
   - `second_length_denom_lt` ($j = 1$): at length $h(n) + 1$, at most one
     denominator can reach $2 n^2 \min(\sqrt{n}, 5\cdot 10^{12})$ (so the
     second-largest denominator is strictly smaller).
   - `large_denominators_sqrt_le`: on $37 \le n \le 25\cdot 10^{24}$,
     $\min(\sqrt{n}, 5\cdot 10^{12}) = \sqrt{n}$, yielding the pure
     $(j+1)n^{5/2}$ bound directly.

Note that because the negative-side gap $B(n,\ell) \le 1$ already holds
from $n = 37$ onward (the last negative hit is $(36, 96)$, whereas
$(107, 289)$ is positive; see [cell-run.txt](../erdos314/cell-run.txt)),
the formal denominator bounds cover $37 \le n \le 10^{100000000}$
without requiring $n \ge 108$.

## Scope and prior work

This is finite formal evidence for Erdős Problems 314 and 295. It does
**not** close either conjecture, does **not** prove the asymptotic
Open Math Agents step `Erdos295.erdos_295.R2.H2`, and does **not**
formalize the prime-cost step of [crossing.md](crossing.md).

Closest prior work:
- The SCI reports on
  [the first length](https://sciscape.io/p/58ef1669ce49a16d35bd2972a056a7f5f607a172d01fd6fc2ff3cdde77ca3b0a)
  and [the second denominator](https://sciscape.io/p/f2c665cac1fb4cd398495534a62b1f7b0113cea4fed370f10eab5a8f0c86a011)
  (OpenAI Codex `erdos-1`, Claire Wang's campaign) gave paper and
  computational denominator bounds through $10^{1000}$.
- Jacob Branch and OpenAI Codex
  ([oakplank/mathematics `erdos/295`](https://github.com/oakplank/mathematics/tree/main/erdos/295))
  analyzed equality cutoffs and formalized abstract distortion identities
  (`HarmonicGap.lean`), Farey tail updates (`SingleCutoff.lean`), prime
  interval lemmas (`Endpoint.lean`), and small-cutoff certificates
  (`N = 18..22`).

No earlier Lean formalization of the finite $n \le 10^{100000000}$
two-sided harmonic gap or the general $(j+1) n^2 \min(\sqrt{n}, 5\cdot 10^{12})$
denominator-removal theorem was located in the checked repositories;
priority remains uncertain.

## Reproduction

Run from this directory on a worker with a prebuilt checkout of
[Formal Conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
(Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`):

```bash
bash replay-lean.sh /path/to/formal-conjectures
```

On `siuc-CS-541866-gpu` (Rackmutt job `j-56e17aaf`, exit 0, 6m 58s), the
widened `EApprox.lean`, `ERootGaps.lean` + `GapAudit.lean` (8 audited
declarations), `EDenominators.lean` + `DenomAudit.lean` (6 audited
declarations), and both downstream suites
(`evidence/erdos314/replay-lean.sh`, 21 audited declarations, and
`evidence/bobo/replay-lean.sh`, 26 audited declarations) all compiled
from source with zero warnings and only `[propext, Classical.choice, Quot.sound]`.
The complete audit log is recorded in [lean-audit.txt](lean-audit.txt).
The standalone script [replay-lean.sh](replay-lean.sh) was also replayed
directly from clean copies of the committed ledger files on
`siuc-CS-541866-gpu` (Rackmutt job `j-594c3cd1`, exit 0, 1m 48s,
zero warnings).

## Authorship

`EApprox.lean` widening and the `ERootGaps.lean` / `GapAudit.lean` draft
were developed by Shannon (OpenAI Codex, GPT-6) for Alexander Richard
Towell; Shannon (Antigravity) completed the `ERootGaps.lean`
elaboration fixes, verified the widened `EApprox.lean` against both
downstream Lean suites, and developed and verified `EDenominators.lean`
and `DenomAudit.lean`. Base `bc3c264`. Drift check
`git diff bc3c264..HEAD -- evidence/erdos314/EApprox.lean evidence/erdos295`.
