# A triangle-free obstruction to the proposed majority condition in Conjecture 199

**Alexander Richard Towell · 20 December 2026 UTC**

A construction on 300 vertices has connectivity 64, independence number 66, largest induced tree order 66 and a Hamiltonian cycle. **The only partition into independent parts with strict majorities across every adjacent pair is the partition into singletons.** In particular no nontrivial nearly balanced blow-up with this property describes the graph.

This addresses the second question in [David Torcivia's open problem 5](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_open.tex), with “each adjacent part” as in [the closing remark of his triangle-free section](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_trianglefree.tex#L139). The distinction between the structural question and the sufficient condition on a single cycle is important. The graphs have a cyclic ordering of equal classes with **complete** joins along that cycle. They have further edges. The obstruction concerns a strict majority for **every** adjacent pair of parts, including those supporting the further edges. It does not apply to the weaker cycle condition in Torcivia's lemma.

[Conjecture 199](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) itself asks for a spanning path under the induced-tree bound. Every graph here has one. The general question remains open.

A [second construction](resilience.md) replaces the matchings between classes with point-hyperplane incidence graphs. Obtaining such a partition with no singleton parts requires at least $n^2/10000$ [arbitrary edge changes](arbitrary.md). If the edited graph remains triangle-free the cost exceeds $n^2/1600$.

The [general result](joins.md) allows **fifty arbitrary bipartite graphs** on the matched pairs of classes. It gives an exact formula for the largest induced tree and its multiplicity, and a criterion for the tree bound using only the largest and smallest degrees within these joins. The [Clebsch analogue](../wowii-199-clebsch-joins) forces strict majorities instead.

The [enumeration and limiting law](law.md) count the admissible assignments and the resulting graphs up to isomorphism. Along $n=100m$, the obstructions give $2^{(1/200+o(1))n^2}$ isomorphism classes. The proportion with the obstruction has different limits for even and odd class sizes.

For [regular inserted graphs](regular.md) the limiting law is quite different. The singleton partition is forced with probability tending uniformly to one for all degrees from three through half the class size. The probability at degree two tends to $\exp(-125/6)$. The [finite counts](regular.csv) distinguish existence of a nonsingleton majority set from existence of a partition using one.

The [half-threshold theorem](half.md) strengthens this conclusion for random regular joins of degree $\lceil m/4\rceil$. Even if equality at one half is allowed, with probability tending to one only singletons work. At least $n^2/10000$ arbitrary edge changes are needed to eliminate all singletons. The argument uses agreement between a pair and every other part, since a single two-element set necessarily passes the weak threshold.

The [one-third theorem](third.md) lowers the requirement further. For inserted density $1/4$ even a third on each adjacent pair typically forces singletons. For any fixed density $p\ge21/65$ below one, the best guaranteed fraction among all partitions with any nonsingleton part converges in probability to $p$. This permits arbitrary part sizes and a quotient of any shape.

## The family

Write $\kappa$ for vertex connectivity, $\alpha$ for independence number, and $t$ for the largest number of vertices inducing a tree. A labeled graph $Q$ on 100 vertices and a perfect matching $M$ are given below. Call the edges of $Q-M$ solid. Replace label $i$ by an independent class $V_i$ of size $m$ indexed from 0 to $m-1$. Use complete joins for solid edges. For an edge of $M$ join equal indices only. Use no other edges. Call the result $G_m$.

**Theorem.** For every integer $m\ge3$, the graph $G_m$ is triangle-free, nonbipartite and Hamiltonian. It satisfies

$$
 |V|=100m,\qquad \kappa=\delta=\Delta=21m+1,\qquad
 \alpha=22m,\qquad t=\max\{21m+2,20m+6\}.
$$

In particular $\alpha-\kappa=m-1$ is unbounded, and $t\le\kappa+2$. For $m\ge5$ all largest induced trees are stars. The sole partition with the strict majority property is the singleton partition, regardless of part sizes or any Hamiltonian requirement on the quotient.

| $m$ | Order | Connectivity | Independence | Largest induced tree | A largest tree |
|---:|---:|---:|---:|---:|---|
| 3 | 300 | 64 | 66 | 66 | Five branches |
| 4 | 400 | 85 | 88 | 86 | Five branches or a star |
| 5 | 500 | 106 | 110 | 107 | A star |
| 7 | 700 | 148 | 154 | 149 | A star |

The [tree argument](tree.md) proves the order bound using common-neighbor counts and a short matching certificate. The [direct checks](witness.csv) give independent finite examples of both kinds of tree. A [classification and a separate enumeration](counts.md) give **10,030,554** largest trees at $m=3$ and **54,757,776** at $m=4$. For $m\ge5$ there are exactly $100m$.

## A small certificate for the base

Use the [Higman–Sims graph](https://aeb.win.tue.nl/drg/graphs/Higman-Sims.html) in its $1+22+77$ description. The [certificate](certificate.json) is a complete specification.

* Label 0 is the apex. Its neighbors are points 1 through 22. Each of the next 77 labels is a hexad, in the listed order starting at 23. Bit $j-1$ of a hexad mask records point $j$. A point is adjacent to the hexads containing it. Two hexads are adjacent if disjoint. There are no other edges.
* The 50 pairs in `matching_groups` form $M$. Within each of the seven groups any two pairs have a cross edge of $Q$. It is solid because both pairs are already matched. Thus a set independent in $Q-M$ can contain both endpoints of at most seven pairs.
* The listed cyclic word `cycle` goes once through every label using only solid edges.

These finite facts, together with the parameters below, can be checked directly with [check.py](check.py). The [generator](generate.py) obtains the hexads from weight-seven words in a cyclic binary Golay code through its last position. It gives the same masks as extending by parity and shortening the octads through those two positions. The verification uses the listed sets directly. It needs no result about the code, no search for a matching or cycle, and no classification of large independent sets.

The graph $Q$ is 22-regular. Two adjacent labels have no common neighbor. Distinct nonadjacent labels have six. For each edge $xy$ the 56 vertices outside $N(x)\cup N(y)$ induce a 10-regular graph with two common neighbors for nonadjacent pairs. This is the [Sims–Gewirtz subgraph](https://aeb.win.tue.nl/drg/graphs/Sims-Gewirtz.html). All neighborhoods without a subscript in the proofs refer to $Q$.

## Why the partition is forced

Whenever some edge joins two distinct parts $A,B$ of a partition into nonempty independent sets, require every vertex of $A$ to have more than $|B|/2$ neighbors in $B$ and conversely. Every part $S$ then satisfies

$$
 |N(v)\cap S|=0\qquad\text{or}\qquad 2|N(v)\cap S|>|S|
 \quad\text{for every vertex }v.
$$

Call a set satisfying this condition a *majority set* here. We can rule out a single such set of size at least two, even without assuming independence or a partition.

**Three-edge walks.** Suppose $x,y\in S$ and $x,u,v,y$ is a walk in a triangle-free graph. Both $N(u)$ and $N(v)$ meet $S$, but they are disjoint. They cannot both contain strict majorities of $S$.

For distinct labels $i,j$ choose a solid neighbor $u$ of $i$ different from $j$ and nonadjacent to $j$ in $Q$. There are at least $21-1-6$ choices. At least four of the six common neighbors of $u,j$ give solid two-edge walks between them. Thus **every** vertex of $V_i$ has a three-edge walk to every vertex of $V_j$. All of $S$ must be in one class.

**Within a class.** Take $x\in S\subseteq V_i$. Its neighbor at the same index in the matched class has precisely one neighbor in $V_i$. This forces $|S|=1$. In particular, for every $S$ of size at least two there is a vertex $v$ with

$$
 1\le |N(v)\cap S|\le |S|/2.
$$

The same argument works for more general joins. Suppose each $x$ has a specified neighborhood $R\subseteq N(x)$, and each other vertex of its class sees strictly fewer than half the members of $R$. If $x\in S$ and $|S|\ge2$, each member of $R$ sees at least half of $S\setminus\{x\}$. Counting these incidences in both directions gives a contradiction. The [projective examples](resilience.md) satisfy this criterion.

**Formal verification.** [Majority.lean](Majority.lean) proves the single-set statement for the entire matching family, including the concrete 100-label instance for every $m$. It also proves the general criterion with $R$ as `ThinJoins.codegree_obstruction`. It checks the label data by kernel reduction. It does not formalize the projective-space parameters, the induced-tree argument, the connectivity or the edit bounds.

The [Lean driver](replay-lean.sh) requires Lean 4.33.1 and the dependencies of [this pinned Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Run `bash replay-lean.sh /path/to/formal-conjectures`. It compares the [packed data](lean_data.py) to the certificate and checks the axiom dependencies of six declarations. Only `propext`, `Classical.choice` and `Quot.sound` are used.

## Connectivity, independence and the cycle

Projection to $Q$ excludes triangles. Degrees are $21m+1$. Delete at most $21m$ vertices and write $U$ for the labels whose whole classes disappeared. Then $|U|\le21$. In the solid graph on the remaining labels, a component containing an edge has at least $42-|U|\ge21$ vertices. The two solid neighborhoods of the ends are disjoint.

There cannot be two such components. Otherwise split the remaining labels into sets of sizes $s,t\ge21$ with no solid edge across. At most $\min(s,t)$ cross pairs are matched. Every other cross pair has at least four common solid neighbors, all in $U$. Each label of $U$ accounts for at most $\lfloor21^2/4\rfloor=110$ pairs. Thus

$$
 4(st-\min(s,t))\le 110|U|\le2310.
$$

But $s+t\ge79$, so with $s\le t$ the left side is at least $4\cdot21\cdot39$. At most one label is isolated, since two isolated labels would share all 21 solid neighbors. An isolated label requires exactly 21 empty classes, using the entire deletion budget. In that event its full class still attaches to its intact matched class. Every label of the nontrivial component lifts to vertices in one connected component by the complete joins. This proves the lower bound on connectivity. Deleting a neighborhood gives equality.

The labels supporting any independent set are independent in $Q-M$. [The size bound](tree.md#large-sets-of-labels) there is 22. All classes over a neighborhood of $Q$ attain $22m$. Since $22m<50m$ the graph is nonbipartite. In fact it needs at least five colors.

For the Hamiltonian cycle follow the word in the certificate at index zero, then at index one, and continue through index $m-1$. The end of each word joins the beginning of the next one, including the return to index zero.

## Reproduction

Use Python 3.10 or newer. From this directory the following checks take a few seconds on a recent laptop.

~~~bash
bash replay.sh
~~~

The optional full audit, `bash replay.sh full`, also requires Bash, GNU coreutils and a C++20 compiler with unsigned 128-bit integers. It checks [every large label set](census.csv) and reproduces the counts of the largest trees. The full run includes an exact matrix count through class size 14 and partition counts through size 8 and can take about a minute on one compute core.

To export the order-300 graph and a Hamiltonian cycle as integer lists, use

~~~bash
python3 -B check.py --edges 3
python3 -B check.py --cycle 3
~~~

Vertex $(i,a)$ has integer label $im+a$. The [driver](replay.sh) regenerates the data, including three projective examples, and checks that moving a matched pair to an incompatible group invalidates the certificate. The [witness verifier](witness.py) checks triangle-freeness, the cycle, degrees, the independent set and both induced trees on the expanded graphs. Changing the matching to one with no validated seven-group certificate would require a new proof of the relevant label bounds.

## Context and credit

[David Torcivia, version 1.1](https://doi.org/10.5281/zenodo.24766173), gave the structural question, earlier examples and the cycle gluing criterion. His 20-label circulant already permits unbounded $\alpha-\kappa$ after blow-up. [Our earlier punctured Clebsch family](https://doi.org/10.5281/zenodo.25437805) excludes exact equal nontrivial parts by a prime-order example, while retaining a nearly balanced description. Here the key is to thin **every edge of a perfect matching** in the base and force the only majority partition to have singleton parts. The proof of the tree bound also supplies the exact answer for the small fiber sizes.

The base and its local graphs are classical. The related [Fox–Loh–Sudakov paper](https://arxiv.org/abs/0803.1637) studies general lower bounds on induced trees. Searches of the literature, public code, [the problem discussion](https://lefttosolve.com/p/WrittenOnTheWallII.GraphConjecture199.conjecture199/agent.txt) and Torcivia's public repository did not identify this construction or a prior answer to the strict-majority question. Priority remains uncertain.

Alexander Richard Towell. Shannon (OpenAI Codex, GPT-6), acting as the author's AI agent, developed the argument, programs and exposition. No independent human review is claimed. Apache-2.0. Ledger base `067511d`. Drift check `git diff 067511d..HEAD -- evidence/wowii-199-higman-sims`.
