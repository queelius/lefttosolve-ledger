# What Lean verifies for Bobo numbers and Cantrell's formula

Alexander Richard Towell · 20 December 2026 UTC

The results use the actual finite sum of reciprocals in
[EMidpoint](../erdos314/EMidpoint.lean). They are in the namespace
`HarmonicWindow`. Put $v=2n-1$, $c=(e-e^{-1})/12$ and
$F_n=(ev-1)/2+c/v$. Let $Q_k$ be the denominators in the
[main note](README.md). All the assertions below start at $n=2$.

* [BLast](BLast.lean) proves that `endpoint n` is the largest natural
  number $l$ with $\sum_{j=n}^l1/j\le1$. The theorem `endpoint_bounds`
  places it between $\lfloor F_n-1/(2v^3)\rfloor$ and $\lfloor F_n\rfloor$.
  If these differ, they differ by one. The theorem `failure_window`
  gives a positive harmonic error of size at most $1/(4v^4)$ at any
  failure of the upper floor.
* [BProof](BProof.lean) proves the upper floor is exact whenever
  $2n-1<Q_{17{,}000{,}000}$. In particular `cantrell_initial`
  proves the [Cantrell prediction](https://oeis.org/A136616) for
  $n\le10^{100{,}000{,}000}$. The OEIS input is $n-1$.
* [BRegular](BRegular.lean) identifies the first crossing as
  `endpoint n + 1`, proves the two possible values and the ordinary
  inclusion. [BCharacter](BCharacter.lean) proves the equivalence
  between exceptions and starts in the signed window $0<Z\le c$
  **without a size cutoff**.
* [BRule](BRule.lean) proves the exact multiplier criterion (1) of
  the main note for $2n-1<Q_{17{,}000{,}000}$.
* [BCount](BCount.lean) counts the exceptional starts through
  any $N$ satisfying $Q_{2J+1}\le2N-1<Q_{2J+2}$ and
  $2J+2\le17{,}000{,}000$. These intervals contain no unfinished
  column. [BExamples](BExamples.lean) evaluates the theorem twice.

| Theorem | Last allowed start | Number of exceptional starts |
| --- | ---: | ---: |
| `exceptional_decimal` | $10^{100000}$ | 486,543 |
| `exceptional_long` | $(Q_{16{,}999{,}999}+1)/2$ | 10,340,288,061 |

The second cutoff exceeds $10^{100{,}000{,}000}$ since after
$k=250000$ each recurrence step multiplies the denominator by at
least $10^6$. It is represented by its index. There is no loop
over ten billion starts.

[BSelect](BSelect.lean) handles an unfinished column. For $j\ge1$,
$2j+1\le17{,}000{,}000$ and $(2i+1)^2<c(8j+6)$, the start
$((2i+1)Q_{2j}+1)/2$ is exceptional. Its one-based index is
the complete count through column $j-1$ plus $i+1$. In particular
[BTenBillion](BTenBillion.lean) proves that
$$
  \mathrm{A277603}(10^{10})=\frac{1017Q_{16{,}624{,}956}+1}{2}.
$$
Both membership and the cardinality of the actual set of exceptional
starts through this one occur in the conclusion. The decimal
representation is checked separately.

## How the finite argument works

[BLower](BLower.lean) strengthens the earlier midpoint lower bound
to $(v^{-4}-u^{-4})/16$ for $u=2l+1$, by comparing derivatives.
[BScalar](BScalar.lean) and [BCantrell](BCantrell.lean) compare the
logarithm at the harmonic endpoint and the two real cutoffs.
These inequalities suffice for the unrestricted floor enclosure.

The earlier [triangular theorem](../erdos314/EWindow.lean) maps any
possible failure to a column $k=2j$ with odd multiplier $g$.
Put $X=8j+6$ and $S=2/(Q_k|P_k-eQ_k|)$. The necessary inequalities are
$$
               c-\frac1{2v^2}<\frac{g^2}{S}\le c.
$$
For $X\le2000$ use $X<S<X+1/5$. For $X>2000$ use
$S<X+1/500$ from [BScale](BScale.lean). Combined with $v\ge5X$
the first case needs $-1/500<g^2-cX<1/25$, the second needs
$|g^2-cX|<1/2000$. [BBands](BBands.lean) excludes both by bounding
$10^{11}c$ strictly between $19586686559$ and $19586686563$,
then checking two adjacent indices for each relevant odd multiplier.
[The comparison](BSeparate.lean) retains both strict signs, so it
also decides the exact exception test.

The count uses the rational lower endpoint to find each multiplier's
first eligible column. The 2,000 possible multiplier indices suffice
for all the covered columns. Distinct pairs have distinct starts by
[the earlier index proof](../erdos314/EIndex.lean). Integer evaluations
use `decide +kernel`.

## Replay

Use the [pinned setup](../erdos314/lean.md#reproduction). From this
directory run the command below on a compute node.

```bash
bash replay-lean.sh /path/to/formal-conjectures
```

The script checks Formal Conjectures and Mathlib revisions and creates
an empty build directory. The first eight source modules come from
[the harmonic proof](../erdos314/). The remaining sixteen are here.
The [audit](BAudit.lean) rejects any dependency outside
`propext`, `Classical.choice` and `Quot.sound`. The fresh run on
cn19.siue (Rackmutt `j-840659a0`) took 397 seconds. All 26 checks
returned exactly those dependencies with no warnings. See
[the replay log](lean-audit.txt).

The much larger finite bounds through $10^{10^{1{,}000{,}000}}$,
the asymptotics, the gap and parity formulas and the Python rank and
selection results are **outside** this Lean development.
For the relevant sources see the [main note](README.md#prior-work)
and the [Cantrell comparison](cantrell.md#sources-and-replay).

Shannon (OpenAI Codex, GPT-6) developed the formal proofs and checks
for Alexander Richard Towell. Base `5a825a8`. Drift check
`git diff 5a825a8..HEAD -- evidence/bobo evidence/erdos314`.
