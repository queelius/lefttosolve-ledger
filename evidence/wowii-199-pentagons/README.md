# Induced trees, pentagons and the first possible degree

[Research note with proofs and figures](../wowii-199-note/output/pdf/pentagons.pdf)

**Alexander Richard Towell · 20 December 2026 UTC**

Let t(G) be the largest order of an induced tree and α(G) the independence number of a finite simple graph.

**Theorem (computer-assisted).** Let k be 5, 6 or 7. Suppose G is connected, triangle-free, nonbipartite and has minimum degree at least k. If t(G) ≤ k+2, then every pentagon dominates G and α(G) ≤ k+1.

There is no graph order cutoff. The two independent programs below work with small induced subgraphs of an arbitrary putative counterexample. The largest one they needed had 19 vertices. The separate [degree-five Lean proof](../wowii-199-five/README.md) gives the independence conclusion in the presence of a pentagon at k = 5. The degree-six and degree-seven results here rely on ordinary code.

For vertex connectivity k, the Chvátal–Erdős traceability criterion now gives a Hamiltonian path. Equivalently the high-independence, triangle-free step of [Conjecture 199](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) is empty at these three connectivities. Eight is the first possible connectivity at least three, using the [earlier exclusion at three and four](https://github.com/lefttosolve2/open-math-agents/blob/e8d43b3909fee72d847d69e3866687c9f1508215/reductions/WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.lean) and the [25-vertex examples](../wowii-199-five/covers.md). Those examples are Hamiltonian. The general conjecture is still open.

A [separate written proof](pentagon-maps.md) treats every degree for graphs admitting a map to a pentagon, deriving the balance and density needed for Hamiltonicity. A map onto a pentagon is a stronger condition than merely containing one.

## Finite proof of the theorem

The overlap argument in the [first section here](pentagon-maps.md#finding-an-oriented-pentagon) gives a pentagon. Its five vertices induce a cycle by triangle-freeness. Every vertex has degree at most k+1, since a vertex and all its neighbors induce a star. In what follows a single induced tree of order k+3 contradicts the hypothesis.

Fix a pentagon C and give its vertices labels 0 through 4 in cyclic order. The contact mask of a vertex records its neighbors on C with bit i for label i. It can be empty, a singleton or one of the five nonconsecutive pairs. In decimal the masks are 0, 1, 2, 4, 5, 8, 9, 10, 16, 18 and 20. We use two kinds of initial induced subgraph, called seeds.

* **Missed pentagon.** If any vertex misses C, connectivity supplies one such vertex x adjacent to a vertex touching C. Choose k neighbors of x including that neighbor. They are independent. Give x label 5 and take the contact masks of the k neighbors in nondecreasing order, excluding the all-zero list. Add 32 to each mask for its contact with x. There is no independence-number assumption in this case.
* **Dominating pentagon.** Otherwise assume there is an independent set I of size k+2. Its intersection with C can be taken to be the empty set, {0} or {0,2}, using symmetries. The other members of I have nonzero contact masks avoiding these marked positions. Choose all such multisets of length k+2 minus the size of the intersection. No edges are possible between the added vertices. Every later vertex must touch C as well.

The two programs enumerate 121,135 seeds before any symmetry reduction or tree test. Both find the same 2,470 seeds without an immediate tree. All of the latter lead to a contradiction.

| k | Missed after tree test | Up to dihedral symmetry | Dominating after tree test for intersections 0, 1, 2 | Largest order needed |
|---:|---:|---:|---:|---:|
| 5 | 11 | 3 | 0, 0, 0 | 12 |
| 6 | 271 | 39 | 0, 0, 5 | 16 |
| 7 | 2,156 | 253 | 0, 6, 21 | 19 |

**Extension rule.** Let H be the current labeled induced subgraph. If a vertex u has fewer than k neighbors in H, it has a neighbor y outside H. Its full neighborhood in H is an independent set containing u. It cannot have size greater than k+1 or contain any vertex already of degree k+1. If every such choice fails, H is impossible. Only one deficient u is needed at each node. Both programs choose one with the fewest remaining possibilities. Reaching an unrefuted subgraph of minimum degree k would leave the proof unfinished. Neither program treats a size or work limit as a contradiction.

### First calculation, ordered requests

[prove.cpp](prove.cpp) begins with the independent sets of each seed. At each node it keeps every mask still possible for any exterior vertex, including the empty mask when permitted. A candidate inducing a tree through the new vertex is discarded. Every such witness is checked again for cardinality, connectivity and edge count using the actual adjacency rows. For the next node each retained mask can either stay unchanged or gain the new bit if it is disjoint from the neighborhood just selected. A previously forbidden mask cannot become valid by extending the labeled graph.

Among the exterior neighbors of the requested u select one whose mask is lexicographically greatest, with bit zero most significant. Every later neighbor of u must have at most that prefix on the labels then present. Appending arbitrary bits in the future is allowed in a tie. The choice is local to u and does not restrict other exterior vertices. This proves by induction that a real embedding has a branch at every request.

As a positive control the same code follows a 25-vertex graph with five classes of size five and a matching deleted at each interface. At degree eight it chooses the actual maximal neighbor after each request. The recursion must reach all 25 vertices without rejecting a single chosen extension. Job `j-b67d41d9` on cn19.siue passed this control and the full enumeration in 293 seconds on eight CPU slots. [Detailed table](results.csv).

### Second calculation, induced forests and all pentagons

[cycles.cpp](cycles.cpp) generates its own seeds and uses one representative of each dihedral orbit in the missed case. It tests initial trees by subsets. It reconstructs every mask table from scratch. A tree through a new vertex becomes a forest on k+2 old vertices when that vertex is removed. Conversely, choosing precisely one contact in each component of such an induced forest and arbitrary contacts elsewhere gives a tree. The forest test uses the equality between edges plus components and vertices.

There is no preceding-neighbor bound in this calculation. Labels with identical open neighborhoods are interchangeable in H. After setting u apart, it is enough to take an initial segment of each such class as contacts of the next neighbor. Swapping these labels preserves H and fixes the request. Further tests are independent of the initial labeling, as they concern all pentagons.

At the start of a round collect all submultisets of all still possible missed seeds, including every orientation of their pentagons. For any pentagon in H and any missed vertex with at least one labeled neighbor touching that pentagon, the current list of at most k contacts must be in the table. It could otherwise never extend to k neighbors. With k+1 neighbors test every k-subset having a positive contact. The table stays fixed throughout the round. Only completely refuted seeds are removed for the next round. An unfinished branch remains live. Once no missed seed remains, every pentagon must dominate by the boundary argument above. Only then does the second program handle the independent-set seeds, requiring domination by every pentagon.

All cases closed within 16 rounds per group. Job `j-6a528ab3` on cn19.siue took 37 seconds on four CPU slots. The [table](cycles.csv) gives the successful round and the work in that round for each representative. Job `j-a3ae36a8` checked the full correspondence of the two seed lists after expanding the symmetries, independent binomial totals, and negative controls for a missing rotation and a duplicate. See [summary.csv](summary.csv), where −1 denotes the missed case.

## Reproduction

Use Python 3.10 or newer and a C++20 compiler with OpenMP on a compute node. Each script writes to its current directory. For a fresh verification, in a scratch copy of this directory run

```bash
set -e
for f in results cycles summary; do cp "$f.csv" "$f.expected"; done
OMP_NUM_THREADS=8 bash replay.sh
OMP_NUM_THREADS=4 bash second.sh
python3 audit.py > summary.csv
python3 -m unittest -v
for f in results cycles summary; do cmp "$f.csv" "$f.expected"; done
```

The audit compares coverage. Replaying the C++ programs is necessary to recheck extension failures. No SAT solver, random choice or network access is used.

## Prior work and scope

[Torcivia's manuscript](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_trianglefree.tex#L39-L85) checked small orders through 17 in this range and gave a 25-vertex example with α = t = 10. It specifically noted the gap at connectivities five through seven. The [desk discussion](https://lefttosolve.com/p/WrittenOnTheWallII.GraphConjecture199.conjecture199/agent.txt) includes seon5137's earlier numerical work on deleted matching families. The formal reductions and [step proof](https://github.com/lefttosolve2/open-math-agents/pull/325327) are sources for the extension approach. The literature and code searches found no previous unrestricted-order exclusion at six and seven. They cannot establish priority.

Shannon (OpenAI Codex, GPT-6) developed the arguments, implementations, tests and documentation for Alexander Richard Towell. Apache-2.0. Base `e268777`. Drift check `git diff e268777..HEAD -- evidence/wowii-199-pentagons`.
