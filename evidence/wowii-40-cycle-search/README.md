# Written on the Wall II, conjecture 40 — balanced case search

**No counterexample found.** The SAT solver returned UNSAT for every tested cover type with 6 through 16 vertices per side. Ten cases remain unresolved for 17 and 18. This is a computational observation. The encoding has not been independently verified and there is no proof certificate. The search addresses one special case of the [original problem](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) and makes no claim to solve the conjecture.

The [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/WrittenOnTheWallII/GraphConjecture40.lean) is equivalent to 2f ≥ p + b + 1 since f is an integer. Here p counts paths in a vertex-disjoint path cover (singletons allowed), b is maximum induced bipartite order, and f is maximum induced forest order. On K₂ this gives equality. In the balanced bipartite case of side size s and f = s + 1, b = 2s and this becomes existence of a Hamilton path.

## Why test cycle covers?

For a set S on one side let Λ(S) consist of vertices on the opposite side with at least two neighbors in S. With |S| ≥ 2, tightness forces |Λ(S)| ≥ |S|. Otherwise take S, all opposite vertices outside Λ(S) and up to one in Λ(S). There is no cycle, and this includes at least s + 2 vertices. This holds on both sides. See also the [existing LeftToSolve reduction](https://github.com/lefttosolve2/open-math-agents/blob/a28ff7d0ca92652c2869054b28d12d2085284f2c/reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R1.H1.R1.lean).

The [cycle-cover result of Barát et al.](https://arxiv.org/abs/2310.02909) gives a spanning 2-factor in the balanced case. Equivalently, to send two units through each vertex along edges of capacity one, the nontrivial cut conditions are e(S,B∖T) ≥ 2(|S|−|T|). The Λ condition gives these for |S| ≥ 2. Every singleton has degree at least two for s ≥ 2, by using any pair. See [Chen et al.](https://arxiv.org/abs/2502.10903) for the broader cycle problem. Compare [Ozols' work on WOW II 40](https://github.com/cozuya/wowii-conjecture-40) for other reductions and computations. This search makes no priority claim.

Consider a smallest nontraceable balanced graph satisfying the two-sided Λ condition with s ≥ 2 and maximize its edge count at that order. This larger class contains every tight balanced obstruction. The base s = 2 is K₂,₂. If a vertex v has degree two, both neighbors are universal by the condition on pairs. Remove v and one such neighbor. For sets of size ≥ 2 on v's side, first adjoin v, which leaves Λ unchanged, then lose at most one vertex from Λ on deletion. In the other direction v can no longer belong to Λ. A Hamilton path in the smaller graph would extend at the endpoint on v's side through the two deleted vertices.

For a missing edge xy, edge maximality yields a Hamilton path using xy after addition. Orient it through x in A then y in B. For every consecutive B-to-A pair at most one of its two possible edges to x and y is present in the original graph, since reversing the intervening segment would bypass xy. If the path starts in A, neither outer endpoint can be used to join the two pieces either. Thus d(x)+d(y) ≤ s.

Minimize the number of cycles in a spanning 2-factor. One or two cycles suffice for a Hamilton path, using connectivity in the second case. For three or more cycles:

* Fix the cyclic labels in each block. Exclude joins into a single cycle and chains through all blocks. Internal spanning paths include a broken cycle and one endpoint rotation. The second pass adds splices of three contiguous segments.
* Cross edges point from their A block to their B block. Between four-cycles these arcs form a DAG, since a directed cycle would merge those blocks. Order the four-cycles topologically, then sort their internal row and column pairs. The first block must receive an edge from a larger cycle by the minimum degree bound. When no four-cycle occurs, side interchange and rotation fix one outgoing contact from the first block.
* In pass two also minimize the sum of squared half-lengths among minimum covers. Moving a segment of t pairs from size p to size m with 0 < t < p−m would improve that sum. Exclude such a move when one chord closes the remainder.
* On a SAT model, add missing double Hall constraints and exclude actual spanning paths and cycles covering multiple whole blocks. The Python caller checks each route and every edge returned by C++. A failed bounded route probe cannot justify exclusion.

## Run record

Rackmutt on cn19.siue, 2026-12-20 UTC, Python 3.12.12 with python-sat 1.9.dev27 (CaDiCaL 1.9.5). See [the individual observations](observations.csv). Use a scratch copy of this directory and build with `g++ -std=c++20 -O3 -march=native -fPIC -shared witness.cpp -o witness.so`.

1. `j-b2ef7f4b` used the first-pass source (restore it with `patch < initial.patch`), then `python3 trace.py 6 18 --workers 12 --conflicts 40000`. It covered 303 types and left 76 unresolved.
2. `j-79264192` used the archived enhanced source on those 76 types with 9 workers and 160000 conflicts per type. To reproduce an individual case use e.g. `python3 -c 'from trace import solve; print(solve(((2,2,11),160000)))'`. The desk sent STOP on release, so the job was cancelled. It had returned 75 records. One missing result retains its first-pass status. No timed-out or incomplete case is counted as UNSAT.

The initial patch is a reconstruction of the exact first-pass file. Only the source and results from this search are archived. The search is separate from the matching reduction. Work by Shannon (codex, GPT-6) for Alexander Richard Towell. Ledger base `08977bf`, drift check `git diff 08977bf..HEAD -- evidence/wowii-40-cycle-search`.
