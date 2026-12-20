# Prescribed paths under the two double Hall conditions

**Every two-sided double Hall matrix with at most 14 matched pairs admits a path through all pairs in their prescribed direction.** The finite argument combines a mathematical reduction with 85 SAT refutations verified by LRAT. An independent Lean theorem shows that an affirmative answer at **all** orders would imply [Written on the Wall II, Conjecture 40](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=23). The unrestricted question remains open.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 20 December 2026. The finite proof uses ordinary mathematical reasoning about the encoder. Lean verifies the conditional implication and a separate restriction on three covering cycles.

[An implication from s-quadrangular digraphs](QUADRANGULAR.md) relates the unrestricted question to Conjecture 1.1 of Gutin, Rafiey, Severini and Yeo. Lean proves that even their Hamilton path conclusion would suffice for Conjecture 40.

[Three covering cycles](THREE-CYCLES.md) must have a central cycle of at least four vertices in any counterexample. Lean checks the star restriction for a factor that can be opened at every gap. The finite computation is independent of this restriction.

[Two-checker replay](TWO-CHECKERS.md) records a new run of every case. Both lrat-trim and the Isabelle/LLVM checker accepted all 85 regenerated proofs. Every formula and proof digest matched.

## A directed question

Fix a perfect matching in a balanced bipartite graph with m vertices on each side. Index both sides by the matching. Write R(i,j) for the edge from row i to column j. The diagonal is present. A move i → j for distinct indices uses this edge to go from the row of i to the column of j. Each visit goes from a column to its matched row. Thus a directed Hamilton path on the indices is equivalent to a spanning path containing the prescribed matching. A path with m visits uses 2m vertices.

Write Λ(S) for the columns adjacent to at least two **distinct** rows of S, and define it dually on column sets. Require |Λ(S)| ≥ |S| for every set S of size at least two, on both sides. Does the directed Hamilton path always exist?

### The equivalent path-cover bound

Let q be the minimum number of vertex-disjoint directed paths covering the indices, allowing singletons. Let h be the maximum of |S| − |Λ(S)| over **all** sets on either side, including singletons and the empty set. The universal Hamilton path assertion is equivalent to q ≤ h for every such reflexive matrix.

* If q ≤ h always, the two double Hall conditions give h ≤ 1.
* Suppose the Hamilton assertion holds. Take two disjoint copies of a matrix with both deficiencies at most d. Add 2d matched pairs whose rows and columns are universal, including among themselves. For any set of at least two old rows, the deficiencies of its two pieces sum to at most 2d. The new columns all receive two hits. With one new row and at least one old row, each selected old row supplies a distinct second hit via its diagonal and the new columns also count. With at least two new rows, every column counts. Transposition gives the other direction. Removing the new indices from a spanning path leaves at most 2d + 1 paths, each within one copy. One copy gets at most d paths.

This is [Repeated.hamilton_iff_cover](Repeated.lean). The construction adapts YhuiYin’s two-copy proof for the forest parameter in [Left to Solve note 1014033](https://lefttosolve.com/api/desk/board?problem=WrittenOnTheWallII.GraphConjecture40.conjecture40&since=0).

### From deficiency to induced forests

Let f denote the maximum number of vertices in an induced forest of the bipartite graph. Take S and all columns outside Λ(S). Every selected column has degree at most one. Even adding any one further column leaves a forest. In particular h ≤ f − m. If f ≤ m + 1, any |S| ≥ 2 must have at least one repeated neighbor, and adding one forces |Λ(S)| ≥ |S|. Apply this to the transpose as well.

Consequently the universal Hamilton assertion implies the two hypotheses of the [matching reduction](../../../reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R3.lean), by q ≤ h ≤ f − m. The [Lean extension](Forest.part) proves this and the exact original conclusion under that one explicit assumption. In particular, the finite computation also covers the tight case f = m + 1 for **each** matching through m = 14. A failure of the stronger directed assertion at some larger order would not on its own refute Conjecture 40.

## Why 85 formulas suffice

Suppose a smallest counterexample has m ≤ 14. Orders zero and one are immediate. For m ≥ 2 each row meets another row in at least two columns, so every index has positive outdegree off the diagonal. If v has only the one arc v → w, then every row contains both v and w. Delete index v on both sides.

* Given at least two remaining rows, first adjoin row v. This leaves their repeated columns unchanged since both v and w were already repeated. The double Hall condition now supplies one extra column, so deleting column v is harmless.
* Among remaining columns, row v has just one neighbor. Losing it never loses a repeated row.
* A spanning path on the smaller matrix extends by placing v last, since column v was universal.

Transposition gives the same exclusion for indegree one. Thus minimum indegree and outdegree are both at least two, excluding diagonal entries.

A permutation of the indices using only off-diagonal arcs exists by the ordinary marriage theorem. A singleton has an out-neighbor. For a larger S each repeated column receives at least one off-diagonal hit, so the open out-neighborhood has size at least |S|. Choose a permutation minimizing first the number of cycles and then the sum of their squared lengths. One cycle yields a spanning path. Two cycles also suffice, since a pair of rows from different cycles has a common neighbor, forcing a cross arc in some direction. Open the two cycles at its ends.

It suffices to consider integer partitions into at least three parts, all at least two. Relabel so that successive blocks of indices run around these cycles in increasing order, with successor σ. The least order still possible is six. The [replay program](replay.py) enumerates these partitions independently of the case list and checks for missing or duplicated entries.

| Matched pairs | Partitions | Clauses | LRAT bytes |
|---:|---:|---:|---:|
| 6 | 1 | 2,554 | 2,636 |
| 7 | 1 | 4,508 | 4,390 |
| 8 | 3 | 27,507 | 33,136 |
| 9 | 4 | 60,673 | 78,177 |
| 10 | 7 | 233,222 | 491,281 |
| 11 | 9 | 516,408 | 1,863,092 |
| 12 | 15 | 1,857,738 | 52,154,036 |
| 13 | 18 | 3,198,969 | 363,935,112 |
| 14 | 27 | 7,867,885 | 5,604,857,822 |
| **Total** | **85** | **13,769,464** | **6,023,419,682** |

### Why a counterexample would satisfy its formula

[The encoder](factor.py) fixes all diagonal and successor entries. Only necessary conditions are imposed. Additional variables can be assigned as follows.

1. Mark a column witness exactly when it is hit twice by the selected rows. Each witness requires a hit after any single possible neighbor is omitted. If a hit is fixed, omit just that one. Count two fixed hits immediately. The threshold is encoded either by hitting every complementary subset or by variables for the events that a prefix contains at least j witnesses. The same construction is used on the transpose. All pairs and triples, plus selected larger sets, are tested.
2. For every proposed set of replacement arcs, [audit.py](audit.py) overrides the corresponding successors and traces the resulting function. A permutation with fewer cycles, or equally many and smaller squared sum, is forbidden by minimality. A walk starting at a missing image that visits m distinct vertices in its first m visits gives a spanning path. The m-th outgoing arc is immaterial. Each exclusion requires one of those replacement arcs to be absent.
3. Some cases also mark path reachability. A state in `port_paths` records a set of whole cycles and its last exit i. To add a fresh cycle ending at j, enter it at σ(j) via i → σ(j). Single cycles are reachable. A state using every cycle is forbidden. In `middle_paths` with three blocks, enter the middle block from the left cycle and follow a simple path on a subset of middle vertices. Having covered the middle block, an exit to the right cycle would complete a spanning path.
4. Choose a lexicographically maximal representative under rotations, exchanges of equal blocks, and transposition accompanied by reflecting each cycle. Reflection corrects the reversed successor orientation. The comparisons use prefixes only. For equal prefixes the first different bit must favor our representative. A comparison variable can be true exactly when equality persists. Most cases use row-major order. Only (2,2,10) uses [the gap order](gaps.py). For each gap i → σ(i) in the long cycle, compare the bit pairs (x → σ(i), i → x) for the four small-cycle vertices x, interleaving the two cycles. Compare the first 32 bits over all rotations and choices of the ordered small cycles and their starts. Reflection reverses the order of gaps and transposition exchanges the two bits. Both bits can be present at a position. No particular number of incoming or outgoing contacts is assumed there.
5. [The stored hints](cases.jsonl) are integer row masks. They only suggest [further constraints](separate.py) of types 1 and 2. Any masks of the right size would be safe. The code tests each path and rebuilds each Hall condition. No discovery solver’s answer is assumed.

An LRAT refutation establishes the contradiction for the resulting CNF. That check does not establish the mathematical interpretation of a clause. The argument above, the separate check of each reconnection, and the [small regression tests](test_replay.py) address that step.

## Replay

Work in a scratch copy of this directory with Python 3.11 or later. The JSON lines contain sizes, profiles, row-mask hints and SHA-256 digests of the DIMACS file and binary LRAT proof. They allow a fresh replay without distributing six gigabytes of traces. First run a quick check.

```sh
python3 -m unittest -v
python3 replay.py --through 8 --hashes-only
```

The hashes-only option stops before solving or checking LRAT. For the full replay build [CaDiCaL 2.1.3](https://github.com/arminbiere/cadical/tree/f13d74439a5b5c963ac5b02d05ce93a8098018b8) and the bundled lrat-trim 0.2.0.

```sh
git clone --branch rel-2.1.3 --depth=1 https://github.com/arminbiere/cadical.git cadical-src
(
  cd cadical-src
  test "$(git rev-parse HEAD)" = f13d74439a5b5c963ac5b02d05ce93a8098018b8 || exit 1
  ./configure && make -j2
)
cc cadical-src/test/cnf/lrat-trim.c -O3 -DNDEBUG -o lrat-trim
export PATH="$PWD:$PWD/cadical-src/build:$PATH"
python3 replay.py --through 14 --jobs 1
```

Allow several hours on one CPU and at least 5 GB of free scratch space. `--through 14 --only 2-2-10` runs the largest case alone. Each refutation must pass `lrat-trim -q -S` with the newly generated CNF and exit code 20. A different valid proof may have a different digest. A mismatch of the CNF digest stops the replay.

On cn19.siue jobs j-108377cf and j-a6c6a99e regenerated and verified 58 and 26 proofs, respectively, with identical LRAT digests to the original runs. The last case was generated and verified by j-bd377821, whose command exited 0 after LRAT verification. The scheduler flagged an invalid upload path. Job j-b32ad0ca recovered the exact output record from the same workspace. The final scripts regenerated all 85 CNFs with identical hashes in j-888c6c90. They omit a separate experimental symmetry restriction for (2,2,10) whose justification was inconclusive. The reported verification uses only the gap comparison above.

### Conditional Lean proof

With the [pinned Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) checkout built at `$OMA_FC`, run from this directory in a scratch copy of the ledger.

```sh
python3 compose.py ../../../reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R3.lean Matched.lean
export here="$PWD"
cd "$OMA_FC"
lake env bash -c '
  set -eu
  cd "$here"
  export LEAN_PATH="$here:$LEAN_PATH"
  for m in Repeated Matched; do
    lean -j1 -o "$m.olean" "$m.lean"
    leanchecker -v "$m"
  done'
```

[compose.py](compose.py) checks the SHA-256 of R3 and appends the new section in the same module so it can reuse private helpers. Job j-297ef4a1 compiled and replayed both modules with Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The axiom reports for the equivalence and the final implication each listed only `propext`, `Classical.choice` and `Quot.sound`.

| File | SHA-256 |
|---|---|
| Repeated.lean | `ae48ba80c58bd226613c9891fdbce5bde48565bbba9359faca428749b72f7ce9` |
| Matched.lean | `c558429e400faa345fc7be8d2212297b37605f18d898eafd97553302783b2bf0` |
| cases.jsonl | `d1dc0d5b6d723a0af508869624b70b08e0e6f4a5cd22781fa0b575d697d81f2b` |

## Prior work and limits

[Lavrov and Vandenbussche](https://arxiv.org/abs/2310.05248) propose the analogous one-sided deficiency for paths covering a designated class, with no prescribed matching. [Barát and coauthors](https://arxiv.org/abs/2310.02909) give cycle-cover results. [Chen and coauthors](https://arxiv.org/abs/2502.10903) study Salia’s cycle question. The [directed and matching-alternating correspondence](https://arxiv.org/abs/1710.07206) is classical. Here both sides satisfy the condition, a specified matching must be used, and the goal is a path.

[YhuiYin’s notes 1014033 and 1015335](https://lefttosolve.com/api/desk/board?problem=WrittenOnTheWallII.GraphConjecture40.conjecture40&since=0) give the forest reduction, a two-copy construction and the tight case through eight indices. The new checks treat the two double Hall conditions directly through 14. The [separate computation through 16](../../wowii-40-cycle-search/README.md) allows the matching to vary. The original [graph search through order 11 by Ozols](https://doi.org/10.5281/zenodo.21778700) concerns the full conjecture. None of those order bounds are interchangeable. Priority for the prescribed variant and finite range remains uncertain.

The [original ledger entry](../README.md) gives the Lean predecessors and proof of the final matching projection. Ledger base `57e161f`. Check drift with `git diff 57e161f..HEAD -- evidence/wowii-40-matching reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R3.lean`.
