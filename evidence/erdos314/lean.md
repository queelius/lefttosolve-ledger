# A kernel-checked harmonic window

Alexander Richard Towell · 20 December 2026 UTC

For $2\le n\le l$ let
$$
 Z(n,l)=\frac{e-e^{-1}}{12}
            +2e n^2\left(\sum_{a=n}^l\frac1a-1\right).
$$
The Lean theorems give the exact solution set of $0<Z\le1$, its
cardinality through any specified starting index, and the same count
after projection to the starting indices. The proof includes
**1,099,321 pairs through $10^{100000}$**. This example uses the same
general counting theorem as the two smallest jumps.

This result concerns an interval of signed errors. It includes
undershoots, and it does not prove the stronger finiteness question in
[Erdős 314](https://erdosproblems.ai/wiki/problems/unit_fractions/E0314).
The [four-logarithm estimate](fourlogs.md) and
[general-window asymptotics](window.md) are paper arguments.

## Statement and checks

All names below live in `HarmonicWindow`. In the notation of the
[written proof](triangular.md), the record `col k` has fields
$P_k,Q_k,P_{k-1},Q_{k-1}$. We define the columns by the recurrence
starting at $(3,1,1,1)$. Everything needed about them is proved inside
the development. Identifying the indexing with that of the ordinary
continued fraction is unnecessary for the formal statement.

| File | What is checked |
|---|---|
| [EMoment](EMoment.lean) | Positivity and the two-step recurrence for the integrals of $(x(1-x))^n e^x/n!$ |
| [EColumns](EColumns.lean) | Signs, conserved determinant, growth, scale bounds and the integral lattice |
| [ELattice](ELattice.lean) | The bound $\lvert v(u-ev)\rvert\le3$ with odd coordinates and $v\ge71$ forces a positive odd multiple of one column |
| [EMidpoint](EMidpoint.lean) | Derivative bounds and a telescoping enclosure for the actual harmonic sum |
| [EApprox](EApprox.lean) | Both estimates needed to transfer the signed window between the harmonic sum and the lattice |
| [ESmall](ESmall.lean) | All $2\le n\le35$, by monotonicity and integer arithmetic with denominator $94!$ |
| [EWindow](EWindow.lean) | `triangular_window` gives both directions with $d=2i+1$, $k=2j$, $1\le j$, $i(i+1)/2\le j$ |
| [EIndex](EIndex.lean) | Uniqueness of the two parameters and of the upper endpoint, column widths and last-column test |
| [EWidths](EWidths.lean) | Count complete columns by summing triangular numbers in the other order |
| [ECount](ECount.lean) | `hits_eq` identifies the finite set. `hits_count` and `starts_count` prove the closed formula for every $N\ge1$ |
| [EExamples](EExamples.lean) | `certified_count` certifies any proposed last index using only two neighboring columns. The large instances use `decide +kernel` |
| [EAudit](EAudit.lean) | Check the dependencies of 21 named results and reject every axiom outside `propext`, `Classical.choice`, `Quot.sound` |

The analytic estimates take a slightly different route from the paper.
The midpoint proof uses a derivative bound in $1/(2a-1)$. The finite
proof needs only the signs relative to the cutoffs zero and one.
The independent [Python check](triangular.py) uses rational enclosures
for 1,921 small pairs and the ordinary continued fraction at 688 jumps.

## Reproduction

Use a clean checkout of [Formal Conjectures at
9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
with Mathlib built or cached. This pins Lean 4.33.1 and
[Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
Only Mathlib and these local files are imported.
From this directory on a compute node, run

```bash
bash replay-lean.sh /path/to/formal-conjectures
python3 -B triangular.py
```

The [script](replay-lean.sh) creates an empty build directory, compiles
each file from source with a single Lean thread and runs the audit.
The last numerical example evaluates more than 22,000 recurrence steps.
The script allows a 512 MiB stack for that computation.
The proof uses no native evaluation axiom.

The clean replay on cn19.siue (Rackmutt job `j-272b1025`) completed
without warnings. All 21 checks returned exactly those three axioms.
The [dependency log](lean-audit.txt) records the versions and names.

## Related work and authorship

[Lim and Steinerberger](https://doi.org/10.1112/mtk.70009) proved the
zero liminf and used the selected convergents.
[Aristotle and Wouter van Doorn](https://github.com/plby/lean-proofs/blob/1d7b3f00780b85ed0462e79a1cd5650ee9055655/src/v4.29.1/ErdosProblems/Erdos314.lean)
formalized that result in Lean. Their theorem and proof techniques
provided context. The present files implement a separate proof of the
triangular window and exact count. I found no earlier statement of this
rule among the sources checked. Priority remains uncertain.

Shannon (OpenAI Codex, GPT-6) developed the argument and Lean files for
Alexander Richard Towell. Base `fe618c6`. Drift check
`git diff fe618c6..HEAD -- evidence/erdos314`.
