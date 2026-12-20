# Exactly which matching deletions work in a Clebsch blow-up?

**Alexander Richard Towell · 20 December 2026 UTC**

The [Higman–Sims construction](../wowii-199-higman-sims) thins a matching so much that no nonsingleton majority part survives. For the 16-label Clebsch graph, the same strategy always fails. In fact the two extreme vertex degrees decide exactly when the resulting graph satisfies the induced-tree hypothesis of [Written on the Wall II, Conjecture 199](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/). No symmetry of the deleted edges is required.

## Statement

Write $Q$ for the folded 5-cube (the 5-regular Clebsch graph). Replace its labels by independent classes $L_i$ of equal size $m\ge2$. Start with complete joins along the edges of $Q$. Choose any matching of base edges and delete arbitrary edges of the corresponding joins. Let $G$ be the resulting graph. Discard from the matching any base edge on which nothing was deleted, and call the remaining matching $M$. It can be partial or empty. The edges of $Q-M$ are called ordinary.

Write $d(x)=5m-\deg_G(x)$, the number of deleted edges incident to $x$. Put $D=\max d(x)$ and $e=\min d(x)$. Let $t$ be the maximum order of an induced tree and $\kappa$ the vertex connectivity, taken as zero in a disconnected graph.

**Theorem.** The inequality $t\le\kappa+2$ holds exactly in the following cases.

* $m=3$ and $D=0$.
* $m\ge4$, $2D\le m-2$ and $D-e\le1$.

In every such case $G$ is triangle-free and Hamiltonian, with $\alpha=5m$, $\kappa=\delta=5m-D$ and $\Delta=5m-e$. Every vertex sees at least $m/2+1$ vertices in every neighboring class. In particular the all-adjacent-pairs form of [Torcivia's majority condition](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_trianglefree.tex#L139) holds.

**Exact tree order.** In the entire range $m\ge3,\ 2D\le m-2$, with no restriction on $D-e$, the same formulas for $\kappa$ and $\alpha$ hold, as does Hamiltonicity. Moreover

$$
 t=\max\{5m-e+1,\ 4m+5,\ 4m+D+4\}. \tag{1}
$$

For example, take $D\ge1$, put $m=2D+2$ and delete any $D$-regular bipartite graph on each pair of a perfect matching. Then $t=\kappa+2$ and $\alpha-\kappa=D$, which is unbounded. Each thinned join has degree exactly $m/2+1$. Dropping the degree on those joins by one violates the hypothesis.

A [full classification and count of the largest induced trees](counts.md) includes irregular joins. At the threshold on 96 vertices, the counts range from 13,824 to 55,296 for regular deletions. The [replay driver](replay.sh) checks explicit instances independently.

## Notation and elementary facts

Use the five generators of $\mathbb F_2^4$ consisting of the four coordinate vectors and their sum. Any four are a basis and their only nonempty zero sum uses all five. Permuting the generators and translating labels are graph automorphisms. Relative to a specified origin $q$, the labels are $q$, five singletons (its neighbors), and ten unordered pairs of generators. A singleton and pair are adjacent just for incidence. Two pairs are adjacent just when disjoint. Thus $Q$ has no triangles and distinct nonadjacent labels have two common neighbors.

Consider an independent set $H$ of $h\ge1$ labels. Translate one to the origin. The others are pairwise intersecting pairs. Such a family is contained in a star or consists of the three edges of a triangle. Consequently $h\le5$, with equality precisely for a neighborhood. For $1\le h\le5$ the number of labels outside $H$ with no neighbor in it is at most

$$
 A_h=10,\ 6,\ 3,\ 1,\ 0,
$$

respectively. Indeed the candidates are unused pairs meeting every chosen pair. For three chosen pairs forming a triangle there are none.

## Lower bounds and necessity

A star gives $t\ge\Delta+1$. Since $\kappa\le\delta$, the desired inequality requires $D-e\le1$.

**Four full classes.** Suppose every vertex has a neighbor in every adjacent class of $Q$, as happens when $D<m$. If $M$ is nonempty take the origin $q$ incident with it. Otherwise take any origin. Of its five singleton neighbors at most four can be matched to pair labels. Each such match $i,\{i,w\}$ forbids one choice of $w$. Take an unforbidden generator $w$. Use all $m$ vertices of each singleton label $i\ne w$, one vertex in $L_w$, and one neighbor of that vertex in each $L_{\{i,w\}}$. The latter labels are pairwise nonadjacent. Their joins to their respective $i$ are ordinary. This gives a tree of order $4m+5$.

**An alternating square through every matched edge.** When $M$ is perfect, fix any matched edge of direction $u$ and translate it to $0,u$. The other neighbors of its two ends are the four labels $a$ and the four labels $u+a$, for $a\ne u$. Within those eight labels the only edges are the four pairs $a,u+a$. There are just six further labels. Hence at least one of the four pairs is matched. Together with the chosen edge it gives an alternating square.

**The larger tree.** Assume $M$ is perfect. Choose a vertex $v$ on one end of a matched edge that has $r>0$ neighbors in the opposite class. Take an alternating square through this matched edge. Denote the labels around the square by $w,V,W,U$ in order, with $v\in L_V$, and matched pairs $wV,UW$. In coordinates based at a suitable origin $q$ the labels can be written

$$
 w,\qquad V=\{w,b\},\qquad W=\{c,d\},\qquad U=\{w,a\}.
$$

Indeed, the directions of $wV$ and $wU$ are $b$ and $a$. Choose any third generator $w$ for the displacement from the first label to $q$. The two remaining generators are $c,d$.

Take all four classes at $a,b,c,d$. In $L_w$ take all $m-r$ nonneighbors of $v$ and one neighbor. Include $v$ and the two endpoints of any missing edge over $UW$. The ordinary joins from $U,V,W$ to the four full classes give four bunches of leaves. The selected vertices at $w$ are the leaves of a star centered at the vertex over $U$. One leaf meets $v$, and $v$ meets the selected vertex over $W$. These are all the edges. Thus

$$
 t\ge 5m-r+4. \tag{2}
$$

Taking $r=m-D>0$ gives the third bound in (1) when $M$ is perfect. Otherwise $e=0$ and $4m+D+4\le5m+1$ for $m\ge4,\ 2D\le m-2$. For $m=3,D=0$ the four-full-class bound suffices.

**Empty joins.** Suppose $t\le\kappa+2$ but $D=m$. The degree bound $e\ge m-1$ forces $M$ perfect. If any matched join is nonempty then (2) gives $t\ge4m+4$ while $\kappa\le4m$. It remains to exclude $G=(Q-M)[m]$.

If some edge of $M$ has at most two opposite matched edges on squares through it, translate it to $0,u$. Choose two generators $a,b\ne u$ with $a,u+a$ and $b,u+b$ both ordinary. Use the origin and all four singleton labels other than $u$, together with $\{u,a\},\{u,b\}$. In $Q-M$ these induce a tree on seven labels with four leaves. Using full classes at the leaves gives $4m+3$ vertices.

Otherwise each used direction occurs at least four times, since opposite edges have the same direction. If two directions are used, each occurs exactly four times. The four edges in either direction would have to be pairwise opposite on squares. This is impossible. Contract all edges in that direction in $Q$. The other four generators in the quotient give a bipartite graph, since the only nonempty relation now uses all four. Even three pairwise opposite edges would give a triangle there. Thus $M$ is a whole direction $u$. For the other four generators $a,b,c,d$, take the path $a,0,b$ and attach $\{a,c\},\{a,d\}$ to $a$ and $\{b,c\},\{b,d\}$ to $b$. The only possible extra edges have direction $u$ and are absent. Again $t\ge4m+3$, a contradiction.

**Necessity.** Now $D<m$. The four-full-class bound excludes $m=2$ and forces $D=0$ at $m=3$. For $m\ge4$ we need only consider $D\ge2$. Then $e\ge D-1\ge1$ forces $M$ perfect, so (2) yields

$$
 4m+D+4\le t\le5m-D+2.
$$

This is the claimed bound on $D$.

## Connectivity, independence and Hamiltonicity

From now on assume $m\ge3,\ 2D\le m-2$. Projection to $Q$ excludes triangles.

**Connectivity.** Deleting three labels leaves $Q-M$ connected. Otherwise take a smallest component, with $s\le6$ vertices and $f\ge s-1$ edges. Every surviving label still has a neighbor. The ends of a surviving edge have disjoint ordinary neighborhoods of size at least four, so $s\ge5$. For each label of the component and each of the three deleted labels let $z$ count its ordinary neighbors in the component. Then

$$
 \sum z\ge4s,\qquad
 \sum\binom z2\le2\left(\binom s2-f\right).
$$

The first bound sums the ordinary degrees of members. For the second, a pair in the component has at most two common neighbors, and adjacent pairs have none. For $s=5,6$ the first bound, by balancing $s+3$ integers, gives at least $16,21$ on the left of the second. The right side is at most $12,20$, respectively. This also rules out smaller cuts, which could be enlarged to three deletions while leaving vertices on both sides.

The graph $Q$ stays connected on deleting four labels. For instance split the four-bit representation on the high bit. Both halves contain a cube of dimension three and each label has two neighbors across the split. If one side loses at least three labels, every survivor there meets the other connected side. Otherwise both cubes remain connected and a cross edge survives. To see the cube assertion, split a three-cube into two squares joined by a matching.

Delete fewer than $5m-D$ vertices from $G$. At most four classes disappear. With at most three empty classes the connected ordinary graph on the surviving labels lifts to a connected graph by complete joins. With four empty classes, fewer than $m-D$ further vertices were deleted. Each vertex in a surviving class still has a neighbor in each remaining adjacent class. At most one label is isolated in the ordinary graph, since two isolated labels would have four common neighbors. All vertices of every other class are connected within that class through an ordinary neighbor. A possible isolated class attaches through its matched join. Connectivity now follows from that of the surviving part of $Q$. Removing a minimum neighborhood proves equality.

**Independence.** Two occupied labels of an independent set can only be adjacent along a matched edge. If both ends of such an edge occur, each contributes at most $D$ vertices and together they contribute at most $2D\le m-2$. Retain one representative label of each such pair. The resulting independent label set has size at most five. This gives $\alpha\le5m$, attained over any neighborhood of $Q$.

**Hamiltonicity.** Take a Hamiltonian cycle of the four-cube in $Q$, for instance the cyclic reflected Gray code. At least one of its edges is ordinary. Break the cycle there. Along each remaining step the bipartite minimum degree exceeds $m/2$, so there is a perfect matching by Hall's theorem. A set of at most half a class sees at least that many vertices, and a larger set sees the whole opposite class. The matchings give $m$ disjoint paths. The reserved complete join connects their ends in cyclic order.

## Upper bound on the induced tree

Let $T$ be a tree of order at least two induced by vertices of $G$. A label is occupied if its class meets $T$. Call it large if at least two selected vertices are there. A large label sees at most one selected vertex through ordinary joins, since two give a four-cycle. Thus neighboring large labels can occur only along a matched edge.

Select a representative for each large label, using just one for a matched pair of large labels. If one of the pair has no occupied ordinary neighbor, choose that one as representative. The representatives $H$ form an independent set. Write $h=|H|$. If the tree lies in two matched classes it has at most $2m$ vertices, so assume it does not.

For each representative $i$ let $p_i$ be its number of occupied neighboring labels in $Q$. Let $u_i$ be the excess over one selected vertex at its label, adding also the excess at its partner if the partner is large. We claim

$$
 u_i+p_i\le m. \tag{3}
$$

* For an unpaired representative, meaning one with no large partner, $p_i\le2$. If $p_i=1$ the claim is immediate. If $p_i=2$, a selected neighbor across the matched join can see at most one selected vertex in this class, since an ordinary neighbor sees them all. Thus the occupancy is at most $D+1$.
* Suppose two large partners have occupied ordinary neighbors on both sides. Each side is connected by a star through its ordinary neighbor. These two outside neighbors are distinct by triangle-freeness. Two edges between the sides would make a cycle. As each side contains at least two vertices, each has a vertex missing the whole other side. Both occupancies are at most $D$, so $u_i+p_i\le2D$.
* Otherwise exactly one side has an occupied ordinary neighbor. Let the two counts be $a$ on that side and $b$ on the other. Every vertex counted by $b$ sees exactly one among the $a$, by connectivity and acyclicity. Thus $2\le a\le D+1$ and $b(a-1)\le aD$. It follows that $a+b\le 2D+2\le m$. Indeed $(a-2)(D+1-a)\ge0$ gives $a+aD/(a-1)\le2D+2$. Our representative has $p_i=1$.

If $h=0$ then $|T|\le16$. For $1\le h\le4$ there are at most $A_h+\sum_i p_i$ occupied labels outside $H$. Counting one vertex per occupied label and then all excesses gives

$$
 |T|\le h+A_h+\sum_{i\in H}(p_i+u_i)\le h(m+1)+A_h.
$$

The four bounds are $m+11,2m+8,3m+6,4m+5$, all at most $4m+5$.

**Five representatives.** Now $H=N(q)$ for some origin $q$. Each other label has at least two neighbors in $H$, so if occupied it contributes only one vertex. Every label of $H$ has one or two occupied neighboring labels. If it has two, its occupancy is at most $D+1$ as in (3). Let $b$ be the number with two.

If $q$ is absent, each other occupied label is a pair and contributes two incidences. Thus $5+b$ is even, $b\ge1$ and

$$
 |T|\le 5m-b(m-D-1)+(5+b)/2\le4m+D+4.
$$

If $q$ occurs, there are $b/2$ occupied pairs. A matched neighbor of $q$ is missing at least $e$ selected vertices from its full class if it has no second occupied neighbor. Its selected vertices can then connect only to the vertex at $q$, which has at most $m-e$ neighbors in the matched class. If $q$ is unmatched then $e=0$. Each of the $b$ labels with a second neighbor loses at least $m-D-1\ge e+1$ vertices from its full class. Thus even if the matched neighbor is among those $b$ labels we have

$$
 |T|\le 5m-e-b+1+b/2\le 5m-e+1.
$$

This proves (1). Substitution of $\kappa=5m-D$ proves sufficiency in the theorem. The argument uses no enumeration.

## Sources and scope

[Torcivia, version 1.1](https://doi.org/10.5281/zenodo.24766173), showed by enumeration that the unmodified Clebsch blow-up works precisely for $m\ge3$ and proposed the structural question. See [the source section](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_trianglefree.tex). [Towell, Theorem D](https://doi.org/10.5281/zenodo.25437805), dealt with a fixed direction, one deleted matching on every join in that direction, and one further vertex deletion. The current theorem keeps class sizes equal and allows arbitrary deletions on any matching of base pairs. The [Higman–Sims examples](../wowii-199-higman-sims) explain why the resulting majority conclusion cannot be extended to arbitrary triangle-free bases. The original traceability conjecture is open.

Literature and implementation searches for the specific extremal formula and the two-degree criterion found no earlier proof. That leaves priority uncertain. No external review is claimed.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0. Ledger base `5af1936`. Drift check `git diff 5af1936..HEAD -- evidence/wowii-199-clebsch-joins`.
