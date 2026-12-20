# Counting all maximum induced trees in the punctured Clebsch family

**Alexander Richard Towell · 20 December 2026 UTC**

Use the construction and notation of the [family proof](README.md). The number of vertex sets inducing trees of maximum order 5m in Fₘ is

* **123,255 for m = 5**, of which only 55 induce stars.
* **11m for m ≥ 6**, all inducing stars.

Here is a written derivation. We first work in the full graph before puncturing. Translation of the 16 labels and simultaneous permutation of the m indices act transitively. Of any invariant collection of vertex sets of size 5m a fixed vertex belongs to the fraction 5/16, by double counting. Thus deletion retains 11/16 of each type. The maximum remains 5m by the star bound.

## The possible occupancies

As in the family proof let H consist of labels with occupancy at least four, and h = |H|. When h = 5 the only possibility is a star. There are 16m choices of its center. When m ≥ 6 all the bounds with h ≤ 4 in the family proof are strict. Thus it remains to treat m = 5. The bound for h = 2 is still strict.

A class occupied by a triple cannot have two distinct occupied neighboring labels. At least one of the joins to those labels is complete, and the other sees at least two members of the triple. This would give a square.

**h = 0.** Let u, d, b, z count the labels occupied three times, twice, once and never. Then b+2z = 7+u, since the tree has 25 vertices. The triples form an independent set, so u ≤ 5. Each triple has at least four empty neighbors. Any two triple labels have just two common neighbors in Q, so two or more triples require at least six zeros. This excludes 2 ≤ u ≤ 4. If u = 5 the triples form N(q). Every outside label sees at least two triples, so at most two outside labels are occupied, giving at least nine zeros. If u = 1 then z = 4 and d = 11. If u = 0 then d ≥ 9. Both are impossible since two double labels cannot meet an ordinary cube edge and these edges contain a perfect matching.

**h = 1.** Equality forces total occupancy 19 on the ten labels of A(H). With the same letters restricted to A(H), b+2z = u+1. Its graph is the cubic graph on two-subsets of a five-set joined by disjointness. Each triple there sees at least two zeros, so 2u ≤ 3z and z ≤ 2. One zero is impossible since it permits no triple. Two zeros force three triples, all seeing both zeros. But distinct pairs have at most one common neighbor in this graph. No zeros would give nine doubles and one singleton, with an ordinary edge between doubles, also impossible.

**h = 3.** Equality requires three vertices on N(H), each adjacent at the label level to exactly one member of H. The three labels of A(H) must have total occupancy seven. A middle pair forces an end on an ordinary edge to have at most one vertex. A middle triple forces that end to have at most one as well, and the other end at most two. Thus the counts must be (3,1,3). Take H = {∅,12,13} in the five-coordinate description. The path is 14,23,15. Every label seeing exactly one member of H is adjacent to one of its ends. Indeed these labels are the singletons 4 and 5 and the pairs 24,25,34,35. A triple would therefore have two distinct occupied neighboring labels.

## The two additional types at h = 4

Equality requires four full classes and an additional occupied label w in A(H). As above, H ∪ {w} = N(q) for a unique q. Label q by ∅, and its five neighbors by the singleton directions. Write c for the complementary direction. The label q itself is unoccupied. Every full class has a unique neighbor vertex, and its join to that vertex must be ordinary. Otherwise the matching partner of that vertex would be isolated in the tree.

The remaining occupied labels are pairs of directions. Each selected vertex there is of type a, on a pair {w,i} with i in H, or of type b, on a pair inside H. Since a+2b = 4 and a is positive, w must be ordinary. The two possibilities are as follows.

**Four of type a.** The occupancy at w is one. Each pair {w,i} has a single selected vertex, and no two such pairs are adjacent. The one on {w,c} must use a different index from the singleton on w. This is the only constraint on their indices. There are 16 choices of q, four of w, five for the vertex at w, four for its complementary neighbor and five each for the other three. This gives 16·4·5·4·5³ = 160,000 sets.

**Two of type a and one of type b.** The occupancy at w is two. The two a labels are {w,c} and {w,i} for some ordinary i in H. Otherwise both see all of w, making a square. The remaining pair in H is the b label. Its vertex meets the vertex on {w,c} by an ordinary edge, and its join to {w,i} is complementary. The vertex on {w,c} must see exactly one of the two vertices on w, so its index is one of theirs. The b vertex and the vertex on {w,i} must have equal indices to avoid a cycle. These choices suffice. The five vertices outside the four full classes now induce a tree, and all twenty others are leaves. This gives 16·4·3·10·2·5 = 19,200 sets.

The directions here are relative to q. In particular a pair {w,i} meets the singleton i by toggling w. Disjoint pairs are joined by toggling the remaining direction modulo complementation. These rules also show that the counts do not depend on the choice of q.

The three types have distinct occupancies. Multiplying the sum 80 + 160,000 + 19,200 by 11/16 gives the claimed 123,255.

## Independent computation

The [C++ enumeration](clebsch.cpp) emits 272 possible occupancy vectors before puncturing. It uses the necessary conditions in the family proof and no classification from this count. The [Python verifier](exact.py) counts induced trees on each vector before and after puncturing independently. On a complementary pair with occupancies x,y, let j be the overlap of the chosen index sets. There are

    C(s,x) C(x,j) C(m−x,y−j)

choices with this overlap. Here s = m except at label zero after puncturing, where s = m−1. Use the product over the eight disjoint pairs. Each product term has one representative graph up to relabeling. Ordinary joins ignore indices and the complementary join loses exactly j disjoint edges. Check the representative for acyclicity and connectivity by disjoint-set union. The procedure does not assume star shape, transitivity or either formula for counting the other types. The symmetry ratio is checked at the end. Run `bash replay.sh` to compare [all three totals](trees.csv).

Torcivia's [folded-cube examples](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_trianglefree.tex) motivated the construction. Searches of papers and public code did not identify a previous count for this family. Priority remains uncertain. Shannon (OpenAI Codex, GPT-6) developed the argument, code and documentation for Alexander Richard Towell. Apache-2.0.
