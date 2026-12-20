# How many edges must change before the majority condition can hold?

The [first construction](README.md) leaves a perfect matching between certain pairs of classes. One could delete those edges and use the original classes. Here we replace these sparse joins with incidence graphs of finite projective spaces. This gives examples in which repairs affecting a positive proportion of the vertices require a quadratic number of edge changes.

Let $d\ge3$, $m=(4^d-1)/3$ and $n=100m$. As before, use independent classes of size $m$ and complete joins on all solid edges of the 100-label graph. For each matched pair put the projective points of $\mathbb F_4^d$ on one side and its hyperplanes on the other. Join incident pairs. Denote the resulting graph by $J_d$.

**Theorem.** The graph $J_d$ is triangle-free, nonbipartite and Hamiltonian. It has

$$
 \delta=\Delta=\kappa=21m+\frac{m-1}4,\qquad
 \alpha=22m,\qquad t=\kappa+1.
$$

Let $G$ be a graph on the same vertices obtained by changing $R$ edges, with additions and deletions both allowed. Assume $G$ is triangle-free. Consider any partition of $G$ into nonempty independent parts with strict majorities across every adjacent pair of parts. Write $K$ for the number of vertices belonging to parts of size at least two. Then

$$
 K\le\frac{16R}{m+3}<\frac{1600R}{n}\quad (R>0).
$$

In particular a partition with no singletons requires $R\ge n(m+3)/16>n^2/1600$. If every vertex has fewer than $(m+3)/8$ incident changes, **only the singleton partition is possible**. Both statements also hold for collections of disjoint majority sets as defined [here](README.md#why-the-partition-is-forced), counting only those of size at least two. With no edits, $K=0$. A [separate argument](arbitrary.md) gives a quadratic lower bound even for edits that create triangles.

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

The bound on $K$ is immediate if $R\ge n(m+3)/16$. For the rest of the global argument assume $R<n(m+3)/16$.

Call a vertex good when it has lost at most $5m/8$ original edges. For distinct base labels $i,j$ take a solid neighbor $u$ of $i$ different from $j$ and nonadjacent in $Q$ to $j$. There are at least 14 choices. For each there are at least four common solid neighbors $v$ of $u,j$. The two pools of intermediate labels are disjoint. Therefore these at least 56 ordered pairs $(u,v)$ correspond to different complete joins.

Take good vertices $x\in V_i$ and $y\in V_j$. At least $3m/8$ original neighbors of $x$ remain in each $V_u$ and at least $3m/8$ original neighbors of $y$ remain in each $V_v$. To destroy all these length-three walks costs at least

$$
 56(3m/8)^2=63m^2/8>25m(m+3)/4=n(m+3)/16
$$

deletions of middle edges alone, since $m\ge21$. A surviving walk excludes $x,y$ from a common majority set by [triangle-freeness](README.md#why-the-partition-is-forced). All good vertices of any such set belong to one original class.

## A counting inequality for edits

Call a set $A$ a majority set in the edited graph if every vertex meeting it sees more than half of it, in the sense of the [single-set condition](README.md#why-the-partition-is-forced). Each part of a partition as above is a majority set. Let $s=|A|\ge2$. Separate $b$ exceptional vertices of $A$ from the rest, and put $L=\lfloor s/2\rfloor-b$. Assume $L>0$.

Suppose exactly $a$ of the nonexceptional vertices come from label $i$. Assume none of the remaining nonexceptional vertices had any edge into the class $V_{i^*}$ matched to $i$. Write $t_z$ for the original number of neighbors of $z\in V_{i^*}$ among the $a$ vertices. After the edits, the count for $z$ among **all** nonexceptional vertices of $A$ is zero or at least $L+1$. Each incidence that changes is charged to its endpoint in $A$. For each $z$ this costs at least

$$
 \min\{t_z,\max(0,L+1-t_z)\}
 \ \ge\ \frac{t_z(L+1-t_z)}{L}.
$$

Indeed, the right side is nonpositive outside $1\le t_z\le L$. Inside this interval each factor in the numerator is at most $L$. Since

$$
 \sum_z t_z=ar,\qquad \sum_z t_z(t_z-1)=a(a-1)\lambda,
$$

the number of incident changes charged to the nonexceptional vertices is at least

$$
 ar-\frac{a(a-1)\lambda}{L}. \tag{1}
$$

This counts ordered incidences with their first endpoint in $A$. If both orientations of an edited edge are counted they charge different endpoints. No edge is charged twice at the same endpoint. The inequality works with arbitrary additions and deletions.

## When one label accounts for the good vertices

Write $I(A)$ for the sum over vertices of $A$ of their numbers of incident changes. Suppose all $g=s-b$ nonexceptional vertices are in one original class and each exceptional vertex has at least $5m/8$ incident changes. Then

$$
 I(A)\ge \frac{m+3}{8}s. \tag{2}
$$

First dispose of $b\ge s/4$, for which $5m/32\ge (m+3)/8$ as $m\ge21$. Otherwise $g>3b$, $L\ge(g-1-b)/2>0$ and $g/(g-1-b)\le2$. Apply (1) with $a=g$. We obtain

$$
 \begin{aligned}
 I(A)&\ge g(r-2\lambda) - \frac{2g\lambda b}{g-1-b}+\frac{5mb}{8}\\
 &\ge g\frac{m+3}{8} + b\left(\frac{5m}{8}-4\lambda\right)
 \ge \frac{m+3}{8}s.
 \end{aligned}
$$

## Applying the inequality

For $R<n(m+3)/16$ the walk argument puts all good vertices of any majority set in one class. Take the other vertices as exceptional. They have each lost more than $5m/8$ edges, so (2) applies. In particular the estimate

$$
 K\le\frac{16R}{m+3}
$$

holds in this range, by summing over any disjoint collection of nonsingleton majority sets of total size $K$. Each changed edge contributes at most twice.

For the local statement assume each vertex has fewer than $(m+3)/8$ incident changes. In any original solid three-step route, each endpoint retains more than half of its neighbors in the next class. Each surviving first intermediate vertex also keeps more than half of its neighbors in the next class, so a middle edge survives. All vertices of a majority set must lie in one original class. Now (2) with $b=0$ excludes every nonsingleton majority set without any bound on the total number of changes.

## Checks and sources

[projective.py](projective.py) constructs the incidence matrices explicitly over $\mathbb F_2[X]/(X^2+X+1)$ and checks degrees and every pair codegree at $d=3,4,5$. On the given label graph it finds a minimum of 75 possible intermediate label pairs, above the 56 used in the proof. The [table](projective.csv) includes the graph parameters derived from these counts. Run `python3 -B projective.py`. The argument for all dimensions uses the written proof.

The point-hyperplane design is classical. See [Key, Projective and affine geometries](https://cecas.clemson.edu/~keyj/Key/chapterAp.pdf#page=11). [Torcivia's question](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_trianglefree.tex#L139) motivates the obstruction. Searches of papers and public code did not identify this quantitative version. The constants are sufficient and may be improvable. No priority determination or external review is implied.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
