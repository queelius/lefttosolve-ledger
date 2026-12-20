# How many edges must change before the majority condition can hold?

The [first construction](README.md) leaves a perfect matching between certain pairs of classes. One could delete those edges and use the original classes. Here we replace these sparse joins with incidence graphs of finite projective spaces. This gives examples in which repairs affecting a positive proportion of the vertices require a quadratic number of edge changes.

Let $d\ge3$, $m=(4^d-1)/3$ and $n=100m$. As before, use independent classes of size $m$ and complete joins on all solid edges of the 100-label graph. For each matched pair put the projective points of $\mathbb F_4^d$ on one side and its hyperplanes on the other. Join incident pairs. Denote the resulting graph by $J_d$.

**Theorem.** The graph $J_d$ is triangle-free, nonbipartite and Hamiltonian. It has

$$
 \delta=\Delta=\kappa=21m+\frac{m-1}4,\qquad
 \alpha=22m,\qquad t=\kappa+1.
$$

Let $G$ be a graph on the same vertices obtained by deleting $R$ edges. Consider any partition of $G$ into nonempty independent parts with strict majorities across every adjacent pair of parts. Write $K$ for the number of vertices belonging to parts of size at least two. Then

$$
 K\le\frac{1600R}{n}.
$$

In particular a partition with no singletons requires $R\ge n^2/1600$. If every vertex loses fewer than $(m+3)/8$ edges, **only the singleton partition is possible**. For arbitrary additions and deletions preserving triangle-freeness, with $R$ now the size of the symmetric difference of the edge sets, the corresponding bounds are $K\le3200R/n$ and a local threshold of $(m+3)/16$ incident changes.

These are lower bounds on the required changes. The statement imposes the strict-majority condition on every pair of classes that still shares an edge. The original Hamiltonian cycle through the complete joins is available even before any changes. The connectivity and induced-tree claims concern the original graphs.

## Parameters and induced trees

A nonzero vector modulo multiplication by a nonzero scalar represents a projective point. A hyperplane is represented by a nonzero linear form up to the same equivalence. Incidence means that the form vanishes at the point. The degree and the common-neighbor count for two distinct vertices on the same side are

$$
 r=\frac{4^{d-1}-1}{3}=\frac{m-1}{4},\qquad
 \lambda=\frac{4^{d-2}-1}{3}=\frac{m-5}{16}.
$$

One linear equation has a kernel of dimension $d-1$ and two independent equations have a common kernel of dimension $d-2$. Counting nonzero solutions up to scalar gives both formulas in either direction. In particular $r-2\lambda=(m+3)/8$.

The [cycle, independence and connectivity proofs](README.md#connectivity-independence-and-the-cycle) apply with one adjustment. Up to $21m+r-1$ deletions can empty at most 21 classes. If a surviving label is isolated in the solid graph, all its solid neighboring classes have disappeared. At most $r-1$ other vertices were deleted. Its surviving vertices therefore have neighbors in the matched class, which belongs to the main component. This gives the asserted connectivity.

Use the notation of the [induced-tree proof](tree.md#counting-an-induced-tree). If $h\le20$, at most $h$ selected vertices outside the heavy classes have a solid edge into one. The other selected labels form a solid forest, so at least half of them can be adjoined to $H$ preserving independence in $Q-M$. The bound of 22 gives

$$
 |T|\le hm+h+2(22-h)\le20m+24<21m+r+1.
$$

Here $m\ge21$ and $r\ge5$. If $h\ge21$, all heavy labels lie in $P=N(q)$. The argument excluding this case when $q$ is absent uses only that the occupied blocks cover the heavy labels and that a heavy label has at most one selected solid neighbor. Both facts still hold. In detail, four blocks cover at most 20 points. Five would require at least four to contain the unique missing point, forcing six matched incidences on four blocks. With $q$ present no block can occur, since every block needs at least four solid incidences and $q$ uses all but at most one. Thus the tree is a star. A full neighborhood and its center give equality. All $n$ largest induced trees are stars.

## Preserving the separation of classes

For deletions only, the bound on $K$ holds trivially when $R\ge n^2/1600$. For the rest of the argument assume $R<n^2/1600=25m^2/4$. This assumption also suffices for the general edit bound, since it is trivial already at $n^2/3200$.

Call a vertex good when it has lost at most $5m/8$ original edges. For distinct base labels $i,j$ take a solid neighbor $u$ of $i$ different from $j$ and nonadjacent in $Q$ to $j$. There are at least 14 choices. For each there are at least four common solid neighbors $v$ of $u,j$. The two pools of intermediate labels are disjoint. Therefore these at least 56 ordered pairs $(u,v)$ correspond to different complete joins.

Take good vertices $x\in V_i$ and $y\in V_j$. At least $3m/8$ original neighbors of $x$ remain in each $V_u$ and at least $3m/8$ original neighbors of $y$ remain in each $V_v$. To destroy all these length-three walks costs at least

$$
 56(3m/8)^2=63m^2/8>25m^2/4
$$

deletions of middle edges alone. Thus a walk remains. The quotient of a triangle-free graph under the specified majority condition is triangle-free, as in the [partition proof](README.md#why-the-partition-is-forced). All good vertices in any one part must belong to the same original class.

## Charging the changes to each part

Fix a part $A$ of size $s\ge2$ containing $g$ good and $b$ other vertices. For each vertex $x$ write $D_x$ and $B_x$ for its numbers of incident deletions and additions respectively. We will charge at least $ms/8$ incident deletions to $A$ in the deletion case and at least $ms/16$ incident changes in the general case.

If $b\ge g/4$, the deletions at the $b$ vertices alone exceed $5mb/8\ge ms/8$. Otherwise $g>4b$ and $g\ge2$. For a good $x\in A$ consider its original neighbors in the matched class that retain their edge to $x$. There are at least $r-D_x$. Any such neighbor lies outside $A$ and must see at least

$$
 L=\lfloor s/2\rfloor-b\ \ge\ (g-1-b)/2>0
$$

**other good vertices** of $A$. All good vertices here are on the same side of the projective incidence graph. Each other good $x'$ can account for at most $\lambda+B_{x'}$ of these neighbors, by the codegree in the original graph. Hence

$$
 (r-D_x)L\le(g-1)\lambda+\sum_{x'\text{ good in }A,\ x'\ne x} B_{x'}.
 \tag{1}
$$

With no additions this gives

$$
 D_x\ge r-2\lambda-\frac{2\lambda b}{g-1-b}.
$$

Since $g/(g-1-b)\le2$, summing and including the other $b$ vertices yields

$$
 \sum_{x\in A} D_x\ge g\frac{m+3}{8}
                    +b\left(\frac{5m}{8}-4\lambda\right)\ge\frac{ms}{8}.
$$

With additions allowed, sum (1) using the lower bound $(g-1-b)/2$ in place of $L$. This replacement is valid even if $r-D_x<0$, since the right side is nonnegative. Divide by $g-1$. As the coefficient of each $D_x$ on the cost side is at most one, this gives

$$
 \sum_{x\text{ good in }A}(D_x+B_x)
 \ge g(r/2-\lambda)-\frac{grb}{2(g-1)}
 \ge g\frac{m+3}{16}-rb .
$$

Adding the contribution of the other $b$ vertices gives at least $ms/16$. Summing over all nonsingleton parts charges each changed edge at most twice. Using $n=100m$ proves the two bounds on $K$.

## Local thresholds

Under either local hypothesis every pair of vertices in distinct original classes is still joined by a length-three walk. Indeed, in any of the original solid three-step routes, each endpoint retains more than half its neighbors in the next class. Each surviving first intermediate vertex also keeps more than half its neighbors in the next class, so a middle edge survives. This uses no bound on the total number of deletions.

Thus all parts refine the original classes. Apply (1) with $b=0$. Without additions each member of a nonsingleton part must lose at least $r-2\lambda$ edges. With additions, the sum of incident changes over such a part is at least $s(r/2-\lambda)$. These give the claimed strict thresholds.

## Checks and sources

[projective.py](projective.py) constructs the incidence matrices explicitly over $\mathbb F_2[X]/(X^2+X+1)$ and checks degrees and every pair codegree at $d=3,4,5$. On the given label graph it finds a minimum of 75 possible intermediate label pairs, above the 56 used in the proof. The [table](projective.csv) includes the graph parameters derived from these counts. Run `python3 -B projective.py`. The argument for all dimensions uses the written proof.

The point-hyperplane design is classical. See [Key, Projective and affine geometries](https://cecas.clemson.edu/~keyj/Key/chapterAp.pdf#page=11). [Torcivia's question](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_trianglefree.tex#L139) motivates the obstruction. Searches of papers and public code did not identify this quantitative version. The constants are sufficient and may be improvable. No priority determination or external review is implied.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
