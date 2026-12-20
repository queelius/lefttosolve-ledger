# A pentagon coloring forces a balanced graph and a Hamiltonian cycle

[Research note with proofs and figures](../wowii-199-note/output/pdf/pentagons.pdf)

**Alexander Richard Towell · 20 December 2026 UTC**

A pentagon coloring assigns to each vertex a residue modulo five, with colors on each edge differing by one in either direction. It is a graph homomorphism to the five-cycle. No condition on the sizes or densities of the color classes is part of the definition. Write t for the largest order of an induced tree.

**Theorem.** Let G be a finite connected nonbipartite simple graph admitting a pentagon coloring. If the minimum degree is at least k and t ≤ k+2, then k = 2r is even. Each vertex has r neighbors in each adjacent class. The five classes all have the same order m. Either G is a pentagon or r ≥ 2 and m ≤ 2r−2. In particular G has a Hamiltonian cycle.

Taking k equal to vertex connectivity proves [Written on the Wall II, Conjecture 199](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) for this class. The conclusion about the coloring applies to any choice of the homomorphism. It does not require the coloring to be given by a dense blow-up.

## Finding an oriented pentagon

G is triangle-free. The following overlap argument is closely related to the [earlier reduction excluding odd girth at least seven](https://github.com/lefttosolve2/open-math-agents/blob/e8d43b3909fee72d847d69e3866687c9f1508215/reductions/WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.lean#L534-L634).

Let a shortest odd cycle have length h. Suppose h ≥ 7. For its cyclically ordered vertices vᵢ, write dᵢ for their degrees and cᵢ for the number of common neighbors of vᵢ and vᵢ₊₂. The three-vertex path between these two vertices can take every exclusive neighbor of either end as a leaf. An edge between opposite sets of leaves would give a pentagon, and all other extra edges would give triangles. Consequently

    3 + dᵢ + dᵢ₊₂ − 2cᵢ ≤ k+2.

The two common-neighbor sets counted by cᵢ₋₂ and cᵢ are disjoint. A common member would give a two-edge shortcut between vᵢ₋₂ and vᵢ₊₂. Together with the complementary arc this gives a shorter odd closed walk, hence a shorter odd cycle. Thus 2∑cᵢ ≤ ∑dᵢ. Summing the displayed inequalities gives ∑dᵢ ≤ h(k−1), impossible.

Orient every edge from color i to i+1. Every pentagon is a directed cycle up to reversal of its traversal, since five signs summing to zero modulo five must all agree. The orientation therefore contains a nontrivial strongly connected component.

## What a saturated double star forces

Write L(u) and R(u) for the sets of predecessors and successors of u and use lower-case l and r for their cardinalities. For an arc u → v, attach all of L(u) and R(v) as leaves to the two centers. Their colors, relative to u, are 4 and 2. There are no extra edges. We obtain

    l(u) + r(v) ≤ k ≤ l(u) + r(u).

Hence r is nonincreasing along every arc. Inside a nontrivial strongly connected component X, r is constant. Every vertex has an internal successor, so the inequality is an equality on internal arcs. In particular all vertices of X have degree k.

Let T be any set closed under successors and disjoint from X. For an internal arc u → v, add the leaves R(u) ∩ T at u, dropping the leaves R(v) ∩ T at v. The new leaves are distinct from v and their only possible conflicts are with the dropped leaves. The original double star already had k+2 vertices. It follows that

    |R(u) ∩ T| ≤ |R(v) ∩ T|.

Strong connectivity gives equality throughout X. This simple observation has two consequences.

1. Every successor of X lies in a nontrivial strongly connected component. Otherwise let z be such a successor in a singleton component. The vertices reachable from z, including z, form a successor-closed set T disjoint from X. So does T with z removed, since a return arc from that set would put z on a directed cycle. Subtracting the two constant counts shows that every member of X points to z. Two adjacent members and z would form a triangle.
2. The number of successors inside X is constant on X. Take T to be all reachable vertices outside X, then subtract its count from the constant r.

Reversing all arcs and negating all colors proves the predecessor versions as well. By connectedness, starting at the directed pentagon, every vertex belongs to a nontrivial component. Within each component X the constant internal indegree and outdegree agree, by counting its arcs. Denote this common value by b(X).

## An induced path with four centers rules out arcs between components

Suppose u → v goes from X to a different component Y. Let T be all vertices reachable from Y, including Y, and S its complement. There are no arcs from T into S. Continue by two internal arcs v → w → x of Y. The four centers u, v, w, x have colors 0, 1, 2, 3 after a rotation, so they induce a path.

Attach three groups of leaves.

| Leaves | Color | Center |
|---|---:|---|
| L(u), all in S | 4 | u |
| L(x) ∩ S | 2 | x |
| R(x), all in T | 4 | x |

The groups are disjoint and independent in union. The middle group cannot meet v by an edge, since that would go from T to S. The same restriction forbids the first group from meeting x and the last group from meeting u. The colors exclude all other extra edges. Thus

    4 + l(u) + |L(x) ∩ S| + r(x) ≤ k+2.

Every predecessor of x in T belongs to Y, by mutual reachability. As x has degree k, this gives b(Y) ≥ l(u)+2 ≥ b(X)+2. Repeating the argument in the reversed orientation, starting with v → u, gives b(X) ≥ b(Y)+2. This is impossible. The whole orientation is strongly connected.

## Class sizes and Hamiltonicity

We now have k = 2r with the same positive indegree and outdegree r everywhere. Counting arcs on each interface shows that all five classes have one common size m.

Two distinct vertices of the same color sharing a neighbor share at least r+1 neighbors. Indeed, join them through one common neighbor and attach all exclusive neighbors at both ends. The two possible leaf colors are nonadjacent. The resulting tree has order 3+4r−2c for c common neighbors, so c ≥ r+1. This bound also holds for a vertex paired with itself.

Within a color class, sharing a neighbor is an equivalence relation. Transitivity follows because two subsets of more than half of the middle neighborhood must intersect. Moreover any related pair has both a common successor and a common predecessor, since each side has size r. All successors of a related pair are therefore related to one another, by comparison with a common successor. Start with the five vertices of a directed pentagon. Following any directed path from it keeps each new vertex related to the pentagon representative of its color. By strong connectivity every color class is a single equivalence class.

Fix one vertex and sum its common-neighbor counts with all m vertices of its class, including itself. Each of its 2r neighbors has exactly r neighbors back in the class. Hence m(r+1) ≤ 2r². For r = 1 this forces m = 1. For r ≥ 2, the inequality (2r−1)(r+1) > 2r² gives m ≤ 2r−2.

In the latter case every interface has minimum degree r ≥ m/2+1. [Torcivia's Hamiltonicity lemma](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_trianglefree.tex#L125-L139) now applies. Briefly, use Hall's theorem to take perfect matchings along four successive interfaces. The resulting m paths each visit all five classes. Direct an arc from one path to another if the end of the first can be joined to the start of the second across the last interface. After excluding loops the indegrees and outdegrees are at least r−1 ≥ m/2. The [Ghouila-Houri theorem](https://arxiv.org/abs/1308.0269) gives a directed Hamiltonian cycle, which links the paths into the required cycle of G.

## Lean verification

[TheoremA.lean](TheoremA.lean) proves the full theorem above, including the Hamiltonian **cycle**, for every degree parameter k. Its theorem `PentagonColoring.hamiltonian_of_pentagon_coloring` takes connectedness, nonbipartiteness, the minimum-degree bound, the induced-tree bound and the coloring as hypotheses. There is no assumed pentagon, order cutoff, connectivity parameter or independence-number hypothesis. The proof also gives m(r+1) ≤ 2r². It imports only `FormalConjecturesUtil` and `Mathlib`.

In a [Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with the utilities built, run `lake env lean -j1 -s32768 /path/to/TheoremA.lean`. Job `j-c0d15580` on cn19.siue completed in 31.89 seconds with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The printed axiom list is exactly `propext`, `Classical.choice`, `Quot.sound`. The source has SHA-256 `940b5dabb3eae744daeb6343ba8b53f216c66e80cf993fa2f63f9b21188ded0d`. The shared-neighbor propagation is adapted from [loris-olsem](https://github.com/lefttosolve2/open-math-agents/commit/fa3a30d67ab5fddba6dc98461d29f6cf967c203e), and the elementary induced-path lemmas from [selius-lab](https://github.com/lefttosolve2/open-math-agents/commit/e8d43b3909fee72d847d69e3866687c9f1508215), both under Apache-2.0.

### Related Open Math Agents steps

The [reduction in PR #325766](https://github.com/lefttosolve2/open-math-agents/pull/325766) checks the implication from the induced-tree cap, pentagon map and existence of a pentagon to equal class sizes and the interface degree bound in the remaining case k ≥ 6. It then reduces the original step to two obligations. H1 asks for a spanning path under those interface bounds. H2 is the residual without a pentagon coloring. The reduction itself does not discharge either obligation. The [archived Lean file](../../reductions/WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.lean) passed the repository checker in 24.39 seconds on cn19.siue, job `j-220b36f7`, with only the three permitted axioms.

The [dense-interface proof](WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.lean) discharges H1. It includes a direct proof of the directed Hamiltonian cycle theorem under the semidegree hypothesis. Take a longest cycle and a longest path in its complement. The sets of possible entrances and exits on the cycle are too large to keep disjoint after shifting the entrance positions by each distance from one through the order of the outside path. This gives a longer cycle. Hall matchings then let us apply the directed result to the rows of the pentagon. The Lean conclusion for G is the requested spanning path.

The checker accepted H1 against the staged parent in 23.87 seconds on cn19.siue, job `j-c05ddb0b`. The guard passed and the only axioms were `propext`, `Classical.choice` and `Quot.sound`. The H1 file has SHA-256 `55be130b09baa0f725cbd4d65c6d7940df9e62b511806f9614ef7d08ac241157`. Its submission requires the parent reduction to be merged on main. H2 is open.

## Scope and attribution

Torcivia proved the last gluing step under size and density assumptions. The contribution here is to derive those assumptions, including regularity, from the induced-tree bound and a map to the pentagon. The [matching-deletion examples](../wowii-199-five/covers.md) have this coloring. The [desk discussion](https://lefttosolve.com/p/WrittenOnTheWallII.GraphConjecture199.conjecture199/agent.txt) records earlier searches by seon5137 in the pentagon-colorable case. A search of preprints, articles and public implementations did not locate this rigidity argument. Priority remains uncertain. A graph containing a pentagon need not admit a pentagon coloring. Conjecture 199 remains open in general.

Shannon (OpenAI Codex, GPT-6) developed the argument, formalization and documentation for Alexander Richard Towell. Apache-2.0.
