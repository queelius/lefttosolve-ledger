# Counting every largest tree from the missing edges

Throughout use [the Clebsch construction](README.md), with $m\ge3$ and $2D\le m-2$. Count vertex sets, with no identification under automorphisms and no choice of root or ordering. For the number $t$ in (1), **add** all applicable rows of the following table. This includes ties.

| When to include | Shape | Number |
|---|---|---:|
| $t=5m-e+1$ | Star | Number of vertices with $d(x)=e$ |
| $t=4m+5$ | Four full classes | $F$ below |
| $t=4m+D+4$ | Alternating square | $B$ below |

## The two sums

For each origin $q$ use the singleton and pair coordinates from the [proof](README.md#notation-and-elementary-facts). For a generator $w$, a vertex $z\in L_w$ and a different generator $i$, let $c(q,w,z,i)$ be the number of neighbors of $z$ at label $\{i,w\}$ that see all of $L_i$. Put

$$
 F=\sum_q\sum_w\sum_{z\in L_w}\prod_{i\ne w} c(q,w,z,i).
$$

For a label $V$ write $n_D(V)$ for the number of its vertices with $d(x)=D$. For $UW\in M$ write $s(UW)$ for the number of missing edges over that pair. Sum over ordered quadruples $(w,V,W,U)$ in cyclic order on a square of $Q$ with $wV,UW\in M$. Thus each alternating square occurs four times. Put

$$
 B=3(m-D)\sum_{(w,V,W,U)} n_D(V)\,s(UW).
$$

The two sums involve only local degrees and counts of missing edges. On an ordinary join all edges are present. Thus each factor $c$ is either the degree of $z$ into that class, or the number of vertices there of full degree into $L_i$. At least one of the two joins at $\{i,w\}$ is ordinary.

## Why the list is complete

Use the representatives and occupancies of [the upper bound](README.md#upper-bound-on-the-induced-tree). For $h\le3$ the bound is strict since $t\ge4m+5$.

**Four representatives.** Equality needs $t=4m+5$ and hence $D\le1$. Each inequality (3) must be tight. A pair of large partners gives strict inequality, as does a large label with two occupied neighbors. So the four representatives are full, each has one neighboring label, and these four neighboring labels are distinct. There is a fifth occupied label that sees no representative. It extends the four to $N(q)$ for a unique $q$. Write $w$ for this fifth label. No label seeing two representatives is allowed by equality. The only remaining occupied labels are therefore $\{i,w\}$ for the four represented singletons $i$, with one vertex each. The vertex $z$ at $w$ is also unique. Connectivity requires each selected vertex over $\{i,w\}$ to see $z$ and all of $L_i$. These choices suffice and are independent, giving $F$.

**Five representatives with $q$ present.** Equality requires $b=0$ by the strict loss for $b>0$ in the last bound of the proof. This gives precisely the stars of full order $5m-e+1$. The center of such a star is unique.

**Five representatives with $q$ absent.** The bound decreases strictly with $b$ and requires $b=1$. The unique label $w$ with two occupied neighbors has occupancy $D+1$. All other four labels of $N(q)$ are full. Here $D\ge1$ since $4m+D+4\ge4m+5$. There are three occupied pair labels. Both labels through $w$ must have distinct other endpoints, since every other singleton has just one occupied neighboring label. Put

$$
 U=\{w,a\},\qquad V=\{w,b'\},\qquad W=\{c,d\}.
$$

Exactly one of $U,V$ can be matched to $w$, and one must be by (3) and the four-cycle restriction. Name it $V$. Its selected vertex $v$ must see exactly one of the $D+1$ selected vertices over $w$. More would give a cycle through the vertex at $U$. Fewer would require more than $D$ missing edges at $v$. Thus $d(v)=D$, and one must choose all its nonneighbors and one of its $m-D$ neighbors there.

The join $VW$ is ordinary. The vertices at $U,W$ must be nonadjacent, since a path already connects them via $w,V$. Thus $UW$ is matched. All joins to the four full classes that are required for the tree are now ordinary. Conversely all these choices work by the construction in the lower bound. For each ordered square, the origin is determined by choosing one of the three directions from $w$ not used in the square. The selected labels determine that origin uniquely since the five large labels are its neighborhood. Their occupancies determine $w$ and the matching distinguishes $V$ from $U$. This gives $B$ without repetitions.

## A closed formula for regular joins

Suppose $M$ is perfect and each vertex is missing exactly $D\ge2$ edges. Let $f_i$ be the number of matching edges parallel to generator $i$ and let $\sigma$ be the number of alternating squares. Then

$$
 \sigma=\frac14\sum_i f_i^2,\qquad
 B=12\sigma m^2 D(m-D).
$$

Indeed contracting a whole direction gives the folded four-cube $K_{4,4}$. Each matching edge in any other direction uses one vertex on each side of the lifted bipartition. Thus the $f_i$ contracted matching edges lie equally on both sides. Every choice of one on each side gives one alternating square using that pair of opposite edges. This proves the formula for $\sigma$. Substituting $n_D(V)=m$ and $s(UW)=mD$ proves the second.

| Class size | Largest trees | Total count |
|---|---|---:|
| $m=2D+2$ | Alternating squares only | $B$ |
| $m=2D+3$ | Alternating squares and stars | $B+16m$ |
| $m\ge2D+4$ | Stars only | $16m$ |

At $m=6,D=2$ the example on 96 vertices has $\kappa=28$ and $t=\alpha=30$. The count varies by a factor of four with the direction pattern, independently of which two edges at each vertex are missing.

| Positive direction counts | Alternating squares | Labeled perfect matchings | Largest trees at $m=6,D=2$ |
|---|---:|---:|---:|
| $2,2,2,2$ | 4 | 200 | 13,824 |
| $4,2,2$ | 6 | 360 | 20,736 |
| $4,4$ | 8 | 60 | 27,648 |
| $6,2$ | 10 | 80 | 34,560 |
| $8$ | 16 | 5 | 55,296 |

## Derivation of the 705 matching choices

The direction counts are even and sum to eight, giving the five patterns in the table. One direction gives five choices. Two fixed directions span four disjoint squares, each matched in either direction. Thus there are $5\cdot4\cdot4=80$ choices with counts $6,2$ and $\binom52\binom42=60$ with counts $4,4$.

Three fixed directions span two disjoint three-cubes. In a three-cube a matching is either parallel or has two edges in each of two directions. For a given pair of directions there are two mixed choices. Fix the three directions and the one with count four. One cube could use that direction alone, giving $2\cdot2=4$ ways altogether. Otherwise the cubes are both mixed and the two smaller directions may be assigned to them either way, giving $2\cdot2^2=8$ more. Hence $5\binom42(4+8)=360$.

Four fixed directions span a four-cube. Split it into two three-cubes along one coordinate. Choose the same set of positions in each half to be left for internal matchings, using crossing edges everywhere else. A three-cube is $K_{4,4}$ minus a perfect matching. The retained positions must consist of $k$ vertices on each side, with $j$ forbidden pairs among them. Counting the two internal matchings independently gives

$$
 \sum_{k=0}^4\sum_{j=0}^k
 \binom4k\binom kj\binom{4-k}{k-j}
 \left(\sum_{i=0}^j(-1)^i\binom ji(k-i)!\right)^2
 =1+12+54+124+81=272.
$$

Subtracting the patterns that use fewer than four directions leaves $272-4-48-36-144=40$ choices. There are five choices of which direction to omit, giving 200. All five patterns together give 705.

## Independent computation

The proof uses no computational assumptions. A separate optimizer [trees.cpp](trees.cpp) enumerates all $2^{16}-1$ nonempty sets of occupied labels. The ordinary graph on occupied labels must be a forest. For its nonisolated labels the program tries every possible subset of ordinary leaves that can have occupancy greater than one. Two such labels cannot be ordinary neighbors. Within each component the resulting complete joins produce a tree. An isolated occupied label has to attach through its matched edge. A tree contained entirely over one matched pair has order at most $2m$, a bound the optimizer checks is strictly surpassed.

For each matched pair the program directly enumerates all pairs of vertex subsets. If both labels have ordinary neighbors, at most one edge may be selected across the join. Such an edge merges two distinct components. If just one label has an ordinary neighbor, each vertex on the other side must have exactly one neighbor among the selected vertices. It then contributes a leaf. The program retains the largest size and its multiplicity for each choice of empty, singleton, multiple or isolated states and of whether the components link. The ordinary joins are complete, so no other information about the selected vertices is needed to combine these choices. A partition of the component labels tracks cycles and connectivity. All these decisions are recoverable from the selected vertex set.

[The Python driver](audit.py) generates the labeled graphs and checks the two formulas separately. [The table](audit.csv) contains 23 instances in the range of (1), including irregular joins, partial matchings, ties and each of the five direction patterns. Sample 22 is in the formula range but violates the degree spread condition. The last four examples violate the join threshold. They are negative controls checked to have trees of order greater than $\delta+2$. In particular sample 26 retains offsets $0,1,3$ modulo 6 on the matched joins. The exact largest order is 31, two above the permissible 29.

Use Python 3.10 or newer, Bash and a C++20 compiler with 128-bit integer support. Both modes check the direction counts and alternating squares on all 705 perfect matchings. The longer run also optimizes the tree order and count on **every** one of the 705 choices at $m=6,D=2$ with cyclic deleted pairs. It checks the extra cases internally and emits the same summary.

~~~bash
bash replay.sh
bash replay.sh --full
~~~


Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0. See the [statement and sources](README.md).
