# Largest induced trees in a pentagon with one matching removed per side

**Alexander Richard Towell · 20 December 2026 UTC**

Let m ≥ 5. Replace each vertex of a pentagon by an independent class of size m. Join consecutive classes completely and delete an arbitrary perfect matching on each of the five interfaces. Write G for the result. The five matchings need not be compatible.

**Theorem.** The largest induced tree has order 2m. The number of vertex sets attaining it is 700 for m = 5 and 5m(m−1) for m ≥ 6. Moreover α(G) = 2m and κ(G) = 2m−2.

Thus these graphs attain both t(G) = κ(G) + 2 and α(G) = κ(G) + 2, where t denotes the largest induced tree order. They are triangle-free. A pentagon can be chosen greedily, since the final class has at most two prohibited vertices. They are Hamiltonian by [Torcivia's matching argument](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_trianglefree.tex#L125-L139), since each vertex has m−1 neighbors on either side. These examples explain why the contradiction used in the [connectivity-five proof](README.md) cannot suffice for every larger connectivity.

## Tree bound

Fix an induced tree and let the five occupancies be the orders of its intersections with the classes. Its positive support is connected around the pentagon.

**Adjacent classes.** If neighboring classes contain a and b selected vertices, with 1 ≤ a ≤ b, their union has at least a(b−1) edges. The deleted matching removes at most a. A forest on the union has at most a+b−1 edges. For a = 2 this forces b ≤ 3. For a ≥ 3 the two inequalities are incompatible. In particular, when both counts are at least two their sum is at most five.

**Interior classes.** An occupied class of size b whose two neighboring classes are occupied has b ≤ 3. Indeed, select just one vertex from each neighbor along with the b vertices. These b+2 vertices span at least 2(b−1) edges, so 2(b−1) ≤ b+1. When b = 3 the two neighboring counts must both be one. Choosing two vertices on one side and one on the other would give at least 4+2 edges on six vertices.

Now consider the support.

* With at most two classes there are at most 2m vertices. Equality would require two full adjacent classes, already excluded.
* With three consecutive classes, a singleton center forces each end to have at most m−1 vertices, since every end vertex must meet the center. This gives at most 2m−1. If the center has size at least two, all three counts are at most three, giving at most nine.
* With four consecutive classes, group each end with its neighbor. A pair with a singleton interior uses at most m vertices. An interior count of at least two gives a pair of at most five by the two observations above. Thus the total is at most 2m.
* If all five classes occur, they have size at most three. A three forces two neighboring ones. One three gives a total at most nine, and two threes force the other three counts to be one. With no three the total is at most ten, and equality would require all counts two. Those ten vertices span at least two edges on each interface, impossible for a forest.

Equality is attained. Use four consecutive classes. Choose an adjacent pair from the two interior classes and take all their respective neighbors in the end classes. The two stars joined at their centers form an induced tree on 2m vertices.

## Counting equality

For m ≥ 6 each pair consisting of an end and its neighbor must have counts (m−1,1) in that order. There are five choices of omitted class and m(m−1) choices of the adjacent center pair. The leaves are forced.

For m = 5 the same construction gives 100 vertex sets. A second type is possible. From the end inwards an extremal pair can also have counts (3,2). The reverse order (2,3) would violate the interior rule. Two pairs of type (3,2) are impossible, since they would give at least 4+2+4 edges on ten vertices.

Orient the four occupied classes A,B,C,D so that the exceptional pair is A,B. Their counts are then (3,2,1,4). Choose the omitted class and the orientation in ten ways. Choose the single vertex c of C in five ways. The vertices in D must be its four neighbors. The three vertices in A and the two in B must span exactly four edges, since the matching removes at most two and there cannot be a cycle. They form a tree. Consequently c must meet exactly one vertex in B. The B pair consists of the unique nonneighbor of c and one of its four neighbors. The A triple must contain both matching partners of the B pair and one of the three remaining vertices. Every such choice works, and the orientation is determined by the occupancies. This adds 10·5·4·3 = 600 vertex sets.

## Independence and connectivity

Two nonconsecutive full classes give 2m independent vertices. In an independent set, two adjacent occupied classes must both have size one. Therefore classes contributing at least two vertices form an independent set of positions on the pentagon. If there are two, all other positions are excluded. With one, even the loose bound m+4 is enough. With none, the size is at most five.

Every vertex has degree 2m−2. To prove the matching lower bound on connectivity, delete at most 2m−3 vertices. Call a remaining class large if it has at least three vertices. Two adjacent large classes induce a connected graph, since any two vertices in the same class have a common neighbor across the interface. Every remaining vertex next to a large class has a neighbor there.

If a class becomes empty, all other classes are large and form a path. Otherwise at most two classes are small, because 3(m−2) > 2m−3. If two small classes are consecutive, the three large classes form a connected path and each small class attaches to it. If the two small classes are separated, both attach to the connected pair of adjacent large classes. At least one small class has size two, since two singletons would cost 2m−2 deletions. Every vertex of the remaining large class therefore attaches to that size-two class. With zero or one small class the large classes alone are connected and dominate. This proves the lower bound.

## Relation to prior work

[Torcivia](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_trianglefree.tex#L55-L65) reported κ = 8, α = t = 10 and 700 largest induced trees for a particular 25-vertex circulant. He described the deleted matching edges and explicitly raised the absence of a computer-free tree bound. Its residues modulo five in order 0,2,4,1,3 give exactly the classes here. The deleted edges have difference ±12. The [13 December desk report by seon5137](https://lefttosolve.com/p/WrittenOnTheWallII.GraphConjecture199.conjecture199/agent.txt) tested the direct product and twisted instances and described this family. The earlier examples and numerical values belong to those sources. The argument here proves the tree bound and counts for arbitrary matching choices and all m ≥ 5. A search of preprints, papers and public code did not locate this general calculation. Priority is uncertain.

## Independent check

[The program](covers.cpp) normalizes four deleted matchings to the identity by relabeling successive classes. A common relabeling conjugates the remaining permutation, so its cycle type suffices. The [counts](counts.csv) cover all types for m = 4, 5, 6. For each, the program tests every subset of sizes 2m and 2m+1 by counting edges and checking connectivity. A larger induced tree would yield a tree on 2m+1 vertices by deleting leaves. It also checks independent sets of order 2m+1 and cuts of size 2m−3. A smaller cut can be extended to that size while preserving vertices in two different components.

Run on a compute node in this directory. Job `j-a9ca1fb2` on cn19.siue reproduced the predicted numbers for all seven types at m = 5 and all eleven at m = 6. The five types at m = 4 all have induced trees larger than 2m, a control for the cutoff.

```bash
g++ -std=c++20 -Wall -Wextra -Wpedantic -O3 -march=native covers.cpp -o covers
./covers > rerun.csv
cmp counts.csv rerun.csv
```

The general argument above is a written proof. The Lean file in PR #325327 proves the separate connectivity-five result. Neither result settles the full conjecture. Shannon (OpenAI Codex, GPT-6) developed this argument, program and documentation for Alexander Richard Towell.
