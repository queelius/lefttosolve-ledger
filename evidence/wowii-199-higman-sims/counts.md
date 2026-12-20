# Counting the largest induced trees

For the [specified matching](certificate.json) the counts of vertex sets are

| Fiber size | Five-branch trees | Stars | All largest trees |
|---|---:|---:|---:|
| 3 | 10,030,554 | 0 | **10,030,554** |
| 4 | 54,757,376 | 400 | **54,757,776** |
| $m\ge5$ | 0 | $100m$ | **$100m$** |

The first two rows use the polynomial $12196m^6+4690m^5$ for the nonstars. The [tree bound](tree.md) already proves the last row. We give two routes to the first two. The proof below classifies equality using two small finite checks. The [second method](#a-second-method) checks coarser necessary conditions on all large label sets and counts trees without using the classification.

## Two small checks

We keep the notation and equation numbers of [the tree proof](tree.md). The seven groups of matched edges give the slightly stronger bound $e\le6$. In order to use seven edges in a set independent in $Q-M$ we would need one from each group. Try the groups in the order 7, 6, 3, 1, 2, 4, 5, numbered from one. Extend each choice by every edge in the next group having no cross edge to the earlier endpoints. The successive numbers of choices are $5,9,5,1,0,0,0$. The [counter](maxima.py) checks these numbers and the block patterns at the end of the proof. See [the finite counts](maxima.json).

For either $m=3$ or $4$ a largest nonstar must have $3h+w-D=66$ by (2). In the case $m=4$ it must also have $h=20$. We first eliminate all smaller $h$ for $m=3$.

### At most 14 heavy labels

Here $w\ge66-3h$. Choose $I\subseteq F$ independent in the solid graph, of size $33-2h$. Then $S=H\cup I$ has size $33-h\ge19$. If $S$ lies in a neighborhood $P$, at least 19 occupied labels lie there. When exactly 19 do, the forest argument in the tree proof bounds the support size by $19+18=37$. With more it gives 29. Thus $3h+w\le28+37=65$. A set of size at least 20 cannot contain a matched pair, by (1) and $e\le6$.

The remaining case has $h=14$, $|I|=5$, $|S|=19$ and $4\le e\le6$. For an outside label with $a\le2$ solid neighbors in $S$, at least $e-2$ of the matched pairs have neither end adjacent to it. For each of these it contributes at least $2(3-a)$ to (1), since its degree into $S$ is at most $a+1$. Hence over outside labels

$$
 \sum (3-a)_+\le\frac{e(12e-48)}{2(e-2)}\le18 .
$$

Now (6) gives $3(w-5)-18\le14+w-1$. This contradicts $w\ge24$.

### A matched pair in H

For $h=16,17,18$ use $e\le6$ in (5). The bounds on $w-D$ become 17, 14, 11 respectively, too small. The size 20 case is already excluded by (1).

For $h=15$ the only possibility in (5) is $e=6$, $D=0$ and $w=21$, with equality at every stage. By (4) at least 12 labels of $W$ have $t_v=0$. At most three can be matched to $H$ since only three heavy labels have their mates outside it. A label with no neighbor in $H$ contributes 20 in (1) for the chosen pair, strictly more than the 12 used in (5).

For $h=19$, a label with $t_v\le1$ misses at least $e-1$ pairs, since any edge to their endpoints is solid. In each such budget it contributes at least $6(2-t_v)$. Summing over pairs and using (4),

$$
 2w\le19-e+D/2+\frac{e(12e-48)}{6(e-1)}<18+D/2
 \quad(4\le e\le6).
$$

Thus $w-D<9$.

### Independent heavy labels in Q

For $h=16,17$ with at least $h-1$ heavy labels in $P$, the bounds using (3) can be tight at 66 only if $q$ is occupied. But it then consumes all but at most one of the available solid incidences at the $a$ heavy points. In deriving (3) we may replace $3a$ by 3 in its first right side. This gives a strict improvement. In particular this settles $h=17$.

For $h=18$, (3) gives $b\le7$ when $q$ is absent, so $3h+w\le65$. For $h=19$ with $q$ absent we would need $b=6$, $\ell=3$ and $D=0$. The six blocks have 36 incidences in $P$. All points are occupied. After the 19 solid incidences at heavy labels there are at least $36-19-3=14$ further edges, more than the eight available. The cases with $q$ present have already been settled in the tree proof.

**Sixteen heavy labels with no such neighborhood.** Every member of $F$ has its mate in $H$ as in the proof of (2), and $w\ge18$. The same two-edge argument there excludes an adjacent pair in $F$, since it gives $2w\le16+6+80/6<36$. Three pairwise nonadjacent members would give $C(19,3)<0$. Thus $F=\{y_1,y_2\}$, their mates are $x_1,x_2\in H$, and $w=18$. Each of the other 16 labels has exactly one solid neighbor in $H$. At most two meet $x_1,x_2$, and at most one meets both $y_1,y_2$ by acyclicity of the solid forest. Each of the remaining at least 13 misses a whole pair and has degree at most three into $H\cup F$. This costs at least 26 across the two budgets $C(18,2)=12$, impossible.

**Fifteen heavy labels.** We have $w\ge21$, so $|F|\ge6$. If $F$ has four members independent in the solid graph, the fifteen-label argument following (6) still excludes them with this value of $w$. Thus $|F|=6$, $w=21$, and the other fifteen labels each have exactly one solid neighbor in $H$. Bipartition the solid forest on $F$ into two independent triples. It has at least three edges, since with two edges we could cover them with two vertices and leave four independent.

For either triple $I$, the 18-set $S=H\cup I$ has at most three matched pairs. Zero would put $H$ in a neighborhood, giving the earlier strict bound for 15. Count labels of $W\setminus F$ with no solid neighbor in $I$. Each has exactly one solid neighbor in $S$. If $e=2$ or 3, each misses at least $e-1$ pairs, costing at least six per missed pair. Thus there are at most $e C(18,e)/(6(e-1))\le6$. For $e=1$ the budget is zero, so each such label must see an endpoint of the pair. It cannot see an endpoint in $I$. At most one can see the possible endpoint in $H$. In all cases at least nine of the fifteen labels have a solid edge to the triple. The two triples therefore require at least 18 edges to the rest of $W$, in addition to at least three edges within $F$. This contradicts the forest bound of 20.

## The equality patterns at 20 heavy labels

There are two points outside $H$ in $P$, called holes here even if occupied once. The edge bound for $h=20$ in the tree proof gives $w-D<6$ whenever $w>6$. Thus all 20 heavy classes are full and $w=6$. The central label $q$ is absent. Four blocks cannot cover 22 points. This leaves five or six blocks.

**Six blocks and no occupied hole.** Each heavy point has exactly one solid incidence. It may also have a matched incidence, which gives an additional edge since the class is full. There are only five additional edges available in the tree, so at least $36-20-5=11$ incidences go to the holes. One hole is in all six blocks and the other in five, as exactly five blocks contain a specified pair.

The sixth block intersects each of those five in the common hole and a distinct heavy point. At each such point exactly one of the two incidences is matched, so at least four of the five original blocks are matched to heavy points. The finite check enumerates all 100 neighborhoods and all $\binom{22}2$ hole pairs in each. Of the 23,100 choices, 103 have four such matches and two have five. Trying every additional block through exactly one hole yields no case in which each heavy point has exactly one solid incidence.

**Five blocks and one occupied hole.** Write $a$ for the number of blocks through the unoccupied hole, $c$ for the number through the occupied one. The number of repeated heavy incidences is $10-a-c$, all giving extra edges. At the occupied hole we obtain $c-\epsilon$ edges, where $\epsilon\in\{0,1\}$ records a possible missing matched edge. Thus the number of edges among the five selected block vertices is

$$
 5-(10-a-c)-(c-\epsilon)=a+\epsilon-5 .
$$

Hence $a\ge4$. If $a=4$ then $\epsilon=1$ and there are no edges among the five vertices. Any two disjoint blocks must therefore be matched to each other, so the number $p$ of such pairs is at most two. An intersecting pair shares two points, and a heavy point is in at most two blocks. Counting shared points gives

$$
 2(10-p)=\binom42+\binom c2+6-c,\qquad
 2p=8+c-\binom c2 .
$$

For $1\le c\le5$ this is impossible with $p\in\{0,1,2\}$. If $a=5$ there is no disjoint pair. Now $20=\binom52+\binom c2+5-c$, so $c=5$. These are precisely the five blocks through the holes, with all twenty joins to heavy classes solid. The occupied hole must be adjacent to all five selected blocks.

**Lifting the labels.** Each choice gives a tree with five branches, each supporting $4m$ leaves. The center $q$ of the neighborhood is unique since a pair of labels cannot have 20 common neighbors. The heavy labels, chosen block labels and occupied hole can therefore be recovered from the vertex set. For 8,443 unordered hole pairs over the 100 neighborhoods all twenty required joins are solid. Either hole can be occupied. In 4,690 of the resulting ordered choices its mate is one of the five blocks, forcing equality of two indices. In the other 12,196 cases all six indices are free. This proves the polynomial. For $m=4$ add the 400 stars, which have a different degree sequence.

## A second method

The [C++ audit](audit.cpp) receives only the base neighborhoods with the mate listed last. It uses no table of the two hole patterns and no seven-group bound. The [output](census.csv) records one row for each number of heavy labels.

1. Include or exclude a label of largest residual solid degree. On inclusion discard its solid neighbors. Record each independent set at the inclusion of its last member. Prune only if even taking all remaining labels cannot reach 15. Any set of size 23 would stop the program. Every set of size at least 19 lies in exactly one neighborhood in this calculation.
2. For $h\le14$ a tree with $3h+w-D\ge66$ would have at least 38 occupied labels. A solid forest of that order has an independent set of size 19. But the neighborhood argument above gives support at most 37. For $15\le h\le18$ sort the remaining labels by how many solid incidences they need at $H$, capping each cost at five. Take the cheapest costs up to budget $h$. The resulting bounds on $3h+w$ are 61, 63, 64 and 65.
3. For $h\ge19$ consider nonstars, so $q$ is absent. Choose the unique solid neighbor of the first uncovered heavy label. It covers its whole solid neighborhood in $H$. Reject overlap with earlier choices. Every possible block meets at least two heavy labels by solid edges, so the recursion accounts for all selected blocks. Inspect all subsets of the light points they can reach.
4. Besides one edge per occupied heavy vertex, count the solid edges among block vertices and at least one edge at each occupied light point, or its solid degree if larger. Add the matched incidences into heavy classes. Each such incidence can fail only at the cost of one omission. Subtract the resulting minimum omissions in bounding $3h+w-D$.
5. For all 16,886 remaining possibilities the program checks that $h=20$, $w=6$ and no omission is possible at equality. It builds the actual induced graph for each equality pattern of matched singleton indices and tests edge count and connectivity at both sizes. Within each matched pair the indices may be permuted jointly, with no effect on any other pair. Equal indices give $m$ choices, unequal indices $m(m-1)$. An unpaired singleton has $m$ choices. These weighted counts reproduce both nonstar totals.

The first complete C++ run was Rackmutt job `j-a0bc68df` on cn19.siue. Job `j-c890328f` replayed both programs and checked the archived tables. Run `bash replay.sh full` to repeat it. Ordinary compilation and integer arithmetic are part of this check. Both methods use the same base graph and were written by the same agent.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. See the [statement and credits](README.md). Apache-2.0.
