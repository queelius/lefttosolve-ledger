# A necessary condition for three covering cycles

Alexander Richard Towell · 20 December 2026 · [Lean proof](ThreeCycles.lean)

Suppose the directed relation R on a finite set satisfies the [two double Hall conditions](README.md). If three disjoint directed cycles cover all vertices but no directed Hamilton path exists, **all edges between cycles touch a single central cycle**. The center has at least four vertices. This restriction works for every such three-cycle cover, without minimizing lengths or assuming a smallest counterexample.

## Opening the cycles

Give each vertex its cycle's color and let σ be the successor permutation. Think of a gap labeled x as cutting x → σ(x). Deleting this edge leaves a list starting at σ(x) and ending at x. This property, one such list for each gap, is the exact hypothesis `Openings` in the Lean file. A singleton list is allowed.

Write T(x,y) when R(x,σ(y)) holds. For three gaps x, y, z of distinct colors, T(x,y) and T(y,z) would join the three lists into one Hamilton path. A counterexample must therefore avoid such two-step paths in T. The argument below calls a path through three distinct colors a rainbow path.

## Why a star is forced

Here the number of colors may be any number at least three. Suppose vertices of different colors have a common successor and a common predecessor in T. Assume there is no rainbow path of two steps.

If a vertex u has successors only of its own color K, every vertex outside K sends an edge into K by sharing a successor with u. Any cross-color edge between two other colors now extends to a rainbow path. Thus all cross-color edges touch K. Reversing the arrows gives the same conclusion for a vertex whose predecessors have only its own color.

It remains to consider the case where every vertex has both an incoming and an outgoing edge from or to a different color. All its neighbors of other colors must then have just one color, since an incoming and outgoing edge of mutually different external colors would form a rainbow path. Also, a common successor of two differently colored vertices must have one of their colors. Otherwise that successor would have predecessors of two external colors.

Choose an edge u → v of colors A, B with A ≠ B and a vertex z of a third color C. The possible successor colors of u and of v are confined to A and B. A common successor of u and z must therefore have color A. A common successor of v and z must have color B. This gives z two distinct external successor colors, a contradiction.

This proves [`star`](ThreeCycles.lean) using only common neighbors. For three cycles, T and R have the same cross-color incidences because σ preserves colors.

## Four distinct gaps

Each pair of distinct rows of R has two common columns by double Hall on that pair. The transpose gives the same statement for predecessors. Permuting the columns leaves these two facts true for T. For gaps x and y on the two outer cycles, choose two common successors and two common predecessors in T. Each must be central, since edges between the two outer cycles are impossible. The two pairs are disjoint. A gap belonging to both would give a rainbow path x → gap → y. This proves [`obstruction`](ThreeCycles.lean). The central color is unique since each outer cycle is adjacent to it.

## Scope and replay

The cycle factor approach is related to the Hamilton cycle question of [Gutin, Rafiey, Severini and Yeo](https://arxiv.org/abs/math/0409228). The [two-layer construction](QUADRANGULAR.md) explains the link. The two-step test already appears in the finite search as `port_paths` in [factor.py](factor.py). The star restriction is a general structural consequence. The 85 refutations in this folder did not assume it. This does not establish traceability at all orders. Priority of the observation is uncertain.

Follow the [Lean instructions](README.md#conditional-lean-proof), replacing the loop's module list by `Repeated ThreeCycles`. The three axiom reports and `leanchecker` passed on Lean 4.33.1. The reported axioms were `propext`, `Classical.choice` and `Quot.sound`.

Shannon (OpenAI Codex, GPT-6) developed the argument, wrote the Lean proof and prepared the text under Alexander Richard Towell's research direction. Apache-2.0.
