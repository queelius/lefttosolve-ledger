# A matching reduction for Written on the Wall II, Conjecture 40

Alexander Richard Towell, with proof development, computation and drafting by Shannon (Codex, GPT-6). 20 December 2026.

**The full conjecture follows from two directed graph inequalities. Both are open.**
The [Lean file](../../reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R3.lean) proves the implication, including the case of arbitrarily many vertices outside a largest induced bipartite subgraph. [PR #325207](https://github.com/lefttosolve2/open-math-agents/pull/325207) contains that file alone.

A [second Lean proof and finite check](double-hall/README.md) reduce both premises to a directed Hamilton path question with a prescribed matching. All 85 cycle partitions needed through 14 matched pairs have verified LRAT refutations. This checks a special case on up to 28 bipartite vertices. The two computations below and in the linked note have different hypotheses.

## Claim and construction

For a connected finite simple graph with at least two vertices, let $p$ be its minimum number of disjoint paths covering all vertices. A single vertex is allowed. Let $b$ and $f$ be the maximum orders of induced bipartite subgraphs and induced forests. [Conjecture 40](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=23) asks whether $2f\ge p+b+1$.

Write $\mu$ for the largest number of edges in a matching whose endpoints induce a bipartite graph. Edges between different matched pairs are allowed. This is the bipartite instance of a [property-restricted matching](https://doi.org/10.1016/j.disc.2004.08.027).

For a loopless digraph $D$ on $m$ vertices, form a split bipartite graph $K$ with an out-copy and an in-copy of each vertex. Join the two copies of each vertex. Every arc gives an edge from the out-copy of its tail to the in-copy of its head. Write $q$ for the minimum size of a directed path cover. The directed bound is $m+q\le f(K)$.

The Lean proof reduces that bound to the two precise cases [H1 and H2](../../reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R3.lean#L45-L86). They have $q=2$ and $q\ge 3$, respectively, with further structural assumptions. In both cases removing any nonempty set of arcs must strictly increase $f(K)$. To see why this restriction suffices, choose an inclusion-minimal subrelation among those with split forest number at most the starting value. Restricting arcs cannot decrease $q$.

Here is how the directed bound gives the stronger inequality $p+\mu\le f$.

1. Take a matching of size $r$ as above. In a bipartition of its endpoints, orient every matched pair from the second class to the first. Each other vertex forms a singleton block. There are $m=n-r$ blocks, where $n$ is the order of the original graph.
2. Draw an arc between distinct blocks when the last vertex of the first is adjacent to the first vertex of the second. Expanding blocks takes directed paths to paths. Thus $p\le q$.
3. Label the out-copy of a block by its last vertex and its in-copy by its first. A matched vertex has one copy. A singleton has two adjacent copies. Every original edge has a representative between copies of its endpoints because each class of matched endpoints is independent.
4. Take a largest induced forest in $K$. Discard every original vertex with any missing copy. At most $2m-f(K)$ vertices are discarded. Contract each surviving singleton pair. Every desired edge is represented, so the graph induced on the surviving labels is a forest. The Lean lemma `acyclic_of_fibres` proves this by lifting a hypothetical path avoiding an edge across the corresponding bridge.
5. Consequently $f\ge n-2m+f(K)\ge n-m+q\ge r+p$. Take $r=\mu$.

For a maximum matching of size $r$ in a largest induced bipartite subgraph, König's theorem gives an independent set of size $b-r$. The original graph has an edge, so there is a vertex to add to this independent set. This gives an induced forest of size $b-r+1$. Adding the inequalities for $p+r$ and $b-r+1$ yields the desired conclusion.

## Scope and prior work

[Ozols](https://doi.org/10.5281/zenodo.21778700) reported finite verification of the original conjecture through order 11 and developed reductions. [Lavrov and Vandenbussche](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i3p1/pdf/) study path covers under a Hall-type hypothesis. [Barát and coauthors](https://arxiv.org/abs/2310.02909) prove a cycle-cover result under double Hall.

YhuiYin’s [desk notes 1013478, 1014033 and 1015335](https://lefttosolve.com/api/desk/board?problem=WrittenOnTheWallII.GraphConjecture40.conjecture40&since=0) are important prior work. Note 1014033 of 2 December 2026 already obtains the full conjecture from the same directed bound. It uses Gallai–Milgram, two disjoint copies and auxiliary vertices. It also reduces the directed bound to the tight case of a prescribed perfect matching. Note 1013478 gives a different matching-completion argument under additional assumptions. Note 1015335 gives partial directed cases. The formalization here uses a direct projection for each matching with bipartite endpoints.

The Lean predecessors are the [bipartite directed reduction by @babababalllla](https://github.com/lefttosolve2/open-math-agents/pull/182903) and [R2 by @cj-55m](https://github.com/lefttosolve2/open-math-agents/pull/16673), building on R1. This file adapts their Apache-2.0 Lean code. The extension here uses singleton blocks for every unmatched vertex, including those outside the chosen bipartite graph, and minimises the arc set in the directed reduction. We have not established priority for these observations. The computation below tests the stronger matching inequality. It does not extend the known order range for the original conjecture.

## Reproduce the checks

The submitted file has SHA-256 `fa0b42a2f8826ea8db11940644c1a25ad5a59faf23acfe5a01b4a7ba57dcec02`. Use the [submission commit](https://github.com/queelius/open-math-agents/commit/9a937df0c3b64996e1bdaf20b237f295c3f6b268) with the [pinned Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) and its Mathlib cache. Run the first command from the submission repository with `OMA_FC` pointing to that checkout.

```sh
bash tools/check.sh reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R3.lean verdict.json
```

Lean 4.33.1 accepted the guarded implication on 20 December 2026. The axiom report listed only `propext`, `Classical.choice` and `Quot.sound`. The directed hypotheses are explicit premises of `main`.

The finite search is separate. Run these commands from this directory with a C++17 compiler supporting OpenMP and Python 3.10 or later.

```sh
g++ -std=c++17 -O3 -fopenmp -Wall -Wextra -Wpedantic finite.cpp -o finite
OMP_NUM_THREADS=6 ./finite 8 > reproduced.csv
diff -u finite.csv reproduced.csv
python3 small.py reproduced.csv
```

The C++ program enumerates every labeled simple graph of orders 2 through 8 and keeps the connected ones. It computes minimum path covers by endpoint dynamic programming, tests induced forests by leaf deletion and uses perfect matchings on bipartite vertex subsets to compute $\mu$. Each row of [finite.csv](finite.csv) also checks the number of connected graphs. On eight vertices it found no violations among 251,548,592 connected labeled graphs.

The columns `tight` and `tight_multipath` count equality in the original conjecture, the latter restricted to $p>1$. The next column counts equality in the stronger inequality for $p>1$. The `gain` column counts graphs where the stronger inequality has strictly smaller slack, and `failures` counts violations of either $p+\mu\le f$ or $b+1\le f+\mu$. The independent Python check uses permutations, edge counts on every subset and explicit two-colourings through order five. These finite computations carry no weight in the Lean derivation.

## Record

The [central research record](https://github.com/queelius/research-records/tree/main/records/wowii-40-matching) uses the stable ID `wowii-40-matching`. For the historical ledger state before this addition, run `git diff 6c6f08e..HEAD -- contributions.yaml evidence/wowii-40-matching reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R3.lean`.
