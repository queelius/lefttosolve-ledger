# A prime-order example for the triangle-free branch of Conjecture 199

[Research note with proofs and figures](../wowii-199-note/output/pdf/pentagons.pdf)

**Alexander Richard Towell · 20 December 2026 UTC**

There is a triangle-free graph of order **79** with vertex connectivity **23**, independence number **25**, largest induced tree of order **25** and a Hamiltonian cycle. It is not 3-colorable. It cannot arise from the equal-part sufficient condition in [Torcivia's Hamiltonicity lemma](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_trianglefree.tex#L125-L139). That lemma requires a spanning subgraph of a blow-up with at least three classes, each of the same size at least two. The order here is prime.

The example meets the difficult threshold α ≥ κ+2 in [open question 5](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_open.tex). It **does** have nearly equal classes. This rules out the equal-part conclusion alone. The graph satisfies [Written on the Wall II, Conjecture 199](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html).

**Later work.** The [Higman–Sims construction](../wowii-199-higman-sims) rules out even the nearly balanced description when strict majorities are required for every adjacent pair and a nonsingleton part is required. The [matching-deletion theorem](../wowii-199-clebsch-joins) shows why the corresponding construction on equal Clebsch classes always preserves the majority condition under the tree bound.

## A family and its parameters

For m ≥ 5 let Q be the folded 5-cube, also called the Clebsch graph. Label its vertices by integers 0 through 15, with adjacency when the bitwise XOR is 1, 2, 4, 8 or 15. Replace each label i by m independent vertices (i,j) with 0 ≤ j < m. Keep all edges along the first four directions. Along the complementary direction 15 delete the matching that pairs equal j. Finally remove (0,0). Call the resulting graph Fₘ.

**Theorem.** For every m ≥ 5 the graph Fₘ has order 16m−1, is triangle-free, and satisfies

    κ = δ = 5m−2,    Δ = 5m−1,    α = t = 5m,

where t denotes the largest order of an induced tree. It has a Hamiltonian cycle. Since 16m−1 > 3α, it has no 3-coloring and in particular does not map to a pentagon. The member m = 5 gives the example above.

The [exact count](counts.md) of largest induced trees is 123,255 at m = 5. At every m ≥ 6 all 11m largest trees are stars.

### Facts about the base

Equivalently, label Q by subsets of a five-set identified with their complements. Toggle one coordinate for an edge. Choosing representatives that omit the last coordinate gives the four-bit description. Q is triangle-free. Translate an independent set so it contains the empty set. The other members, written as two-subsets, must be pairwise intersecting. Three or more such pairs either share an element or form the three edges of a triangle. Thus every independent set has size at most five, and the independent sets of size five are precisely the neighborhoods. Each label outside a neighborhood N(q), other than q, has exactly two neighbors in N(q), as is seen by taking q to be the empty set.

For later use let A(H) be the labels outside an independent set H that have no neighbor in H. The following list follows from the same pair description. On two-subsets adjacency means disjointness.

| Size of H | Graph induced by A(H) |
|---|---|
| 1 | The ten pairs, each adjacent to three others |
| 2 | A 6-cycle on the six other pairs meeting a fixed pair |
| 3 | A three-vertex path. For fixed pairs 12, 13 the options are 14, 15 and 23 |
| 4 | Empty or one vertex |
| 5 | Empty |

### Connectivity and independence

The degrees follow by construction. For the connectivity lower bound, count the initially missing vertex as deleted and delete any others up to **5m−2 total deletions**, including that vertex. At most four classes are empty. With at most three empty, the surviving labels are connected by ordinary cube edges. Indeed the d-cube stays connected after fewer than d deletions, by induction on the two (d−1)-cubes joined by a matching. If one half loses d−1 vertices the other is intact, and otherwise both halves stay connected with a surviving cross edge. All four ordinary directions give complete joins.

With four classes empty, every remaining class has at least two vertices, and every pair of remaining classes has at least m+2 vertices in total. Every surviving complementary join is connected, being complete bipartite minus a matching with both sides of size at least two and at least one side of size at least three. The base Q stays connected after four deletions. Split it into two ordinary 3-cubes on the high bit. Each vertex has two neighbors across the split. If one half lost three or four vertices, every survivor there attaches to the connected other half. Otherwise both halves are connected and joined. This proves κ ≥ 5m−2, and a minimum neighborhood supplies the reverse bound.

An independent set in Fₘ occupies at most eight labels, since the ordinary 4-cube has a perfect matching. The labels occupied at least twice are independent in Q and exclude all their neighbors from the support. If there are five such labels they form a whole neighborhood and exclude all others. With at most four, the total is at most 4m+4. All five classes neighboring label 0 are intact and independent, giving α = 5m.

### Induced trees

A star at a maximum-degree vertex gives t ≥ 5m. We prove the matching upper bound by hand. It suffices to bound induced trees in the graph before removing (0,0).

For a tree T of order at least two write xᵢ for its occupancy of class i. Call the set of labels with xᵢ ≥ 4 the set H and put h = |H|. Any two vertices from classes neighboring a label i in H share at least xᵢ−2 ≥ 2 of its selected vertices. A tree has no square, so there is exactly one selected vertex in the union of the classes neighboring i. In particular H is independent. At most h selected vertices occur on labels in N(H), the union of the base neighborhoods of H.

**No large class.** If h = 0 put s = ∑xᵢ. On each ordinary cube edge with occupancies a,b the tree contains ab ≥ 3(a+b−3) edges, since (3−a)(3−b) ≥ 0. On each complementary edge it contains at least ab−min(a,b) ≥ a+b−3. Summing over the four ordinary perfect matchings and the complementary matching gives at least 13(s−24) edges. For s ≥ 26 this is at least s, impossible.

**One or two large classes.** The graph on A(H) is regular of degree three or two, respectively. For an edge there the two occupancies sum to at most four, with one possible exception. Two triples already induce a cycle, even after deleting a matching. A triple and a pair can coexist only across a complementary join. In that event every other neighbor of the triple has occupancy zero, since a vertex in an ordinary neighbor and a vertex in the opposite pair would share at least two members of the triple. Thus each edge of sum five has a distinct compensating edge of sum three, incident to its triple. No such edge is used twice, as its other endpoint has occupancy zero.

The mean edge sum is at most four, so the total occupancy on A(H) is at most twice its size. In degree three the inequality is strict. Each exceptional edge has two compensating edges. If there is no exception, equality would require every edge to sum to four. A triple would then see at least two occupied ordinary neighbors, giving a square, and without triples the only choice is all twos, also giving a square. Consequently for h = 1 the total is at most m+1+19 and for h = 2 at most 2m+2+12. Both are at most 5m.

**Three large classes.** On the path A(H) the occupancies sum to at most seven. If the middle has at most one this is immediate. If it has two, an ordinary edge to an end forces that end to have at most one. If it has three, each end has at most two. Hence the total is at most 3m+3+7 ≤ 5m.

**Four large classes.** Without a selected vertex on A(H), the total is at most 4m+4. Otherwise write N(q) = H ∪ {z} where z is the additional occupied label. If q is occupied it supplies the only vertex neighboring H, so the bound 4m+1+3 suffices. If q is absent, every occupied label in N(H) meets either one member of H and z, or two members of H. Let a and b count the selected vertices of these two types. Then a+2b = 4 and a ≥ 1 by connectivity at z. For a = 4 the class z has occupancy at most one, since at least two of the four vertices see it completely. For a = 2 it has occupancy at most two, since the two vertices are in distinct classes and at least one sees it completely. In each case a+b+x_z ≤ 5. Hence the total is at most 4m+5.

**Five large classes.** They form N(q). If q is absent the five incidences between H and its selected neighbors would be accounted for in pairs, impossible. Thus q supplies the sole outside vertex and the tree is a star of order at most 5m. This completes the upper bound.

### A Hamiltonian cycle

Use the following words of class labels, in the order shown.

    3 2 6 7 5 4 11 10 8 12 14 15 13 9 1       (index 0)
    3 2 6 7 5 4 12 13 15 14 10 11 9 8 0 1     (indices 1 to m−1)

Concatenate the first word and m−1 copies of the second. Use each word's index as the second coordinate, except that the occurrences of 11 at indices 0 and 1 exchange indices. Every join, including the last to the first, goes from 1 to 3. Only the first word has a complementary step, from 4 to 11, and the exchange gives it unequal indices. Every remaining vertex appears exactly once.

## Independent finite checks

Run `bash replay.sh` with C++20 and Python 3.10 or later. [clebsch.cpp](clebsch.cpp) checks the order bound at m = 5 by enumerating connected label supports and possible occupancies before removing a vertex. It discards any choice forcing a square, a six-cycle on two triples or an impossible edge count. It only uses necessary conditions, so the surviving bounds need not all be attained. Every induced tree of order at least 25 passes these tests. The largest remaining value is 25. See [independent.csv](independent.csv).

[audit.py](audit.py) works on the expanded graphs at m = 5 and 6. It checks triangle-freeness and the cycle directly, computes independence by include/exclude recursion and computes connectivity by augmenting paths for every nonadjacent pair in the vertex-split network. See [graph.csv](graph.csv). The checks ran on cn19.siue under Rackmutt job `j-6a4e631e`. A clean replay in job `j-8d7fc5de` reproduced both tables.

A fresh replay with the maximum-tree counts, job `j-a3456501`, reproduced both tables and the [three types of trees](trees.csv). The count uses the C++ occupancy list and explicit adjacency in [exact.py](exact.py).

## Related work and scope

[Torcivia](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_trianglefree.tex#L112-L125) gives Q[m], the deletion of one vertex of Q[4] with α = κ+1, and matching deletions in pentagon blow-ups. The change here combines matching deletion in a single direction with a missing vertex to obtain α = κ+2, including prime orders. The degree cap and induced-tree bound survive both changes. Searches for the construction and the exact equal-part question found no earlier proof of this particular family. Priority remains uncertain.

This is a written proof with separate finite checks. Shannon (OpenAI Codex, GPT-6) developed the argument, software and documentation for Alexander Richard Towell. Apache-2.0.
