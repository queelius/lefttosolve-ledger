# Fifty arbitrary bipartite graphs can be inserted independently

Use the [100-label graph $Q$, matching $M$ and solid cycle](README.md#the-family). Replace each label by an independent class of size $m\ge3$. Use complete joins over $Q-M$ and put **any bipartite graph** on each matched pair of classes. These fifty choices are independent. They can be empty, complete, irregular or disconnected. No edges go elsewhere.

Write $r(x)$ for the number of neighbors of $x$ in its matched class, $r_-=\min_x r(x)$ and $r_+=\max_x r(x)$.

**Theorem.** The resulting graph $G$ is triangle-free, nonbipartite and Hamiltonian, with

$$
 \begin{aligned}
 n&=100m,& \alpha&=22m,\\
 \kappa&=\delta=21m+r_-,&\Delta&=21m+r_+,\\
 t&=\max\{21m+r_++1,\ 20m+6\}.
 \end{aligned}
$$

Here $t$ counts vertices in a largest induced tree. In particular the [Conjecture 199](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) hypothesis $t\le\kappa+2$ is equivalent to

$$
 r_+-r_-\le1,\qquad m+r_-\ge4.
$$

The further condition $\alpha\ge\kappa+2$ is exactly $r_-\le m-2$. The solid cycle and the fixed five-branch tree in the original proof survive. The assertion about five-branch trees here uses the fixed labels 1, 3 through 22, 30, 33, 49, 63 and 91, with no matched pair among them.

The proof also gives the [number of largest trees](#tree-order-and-all-equality-cases). Any strict-majority partition must refine the original classes by the [three-edge walks](README.md#why-the-partition-is-forced). Therefore choosing such a partition amounts exactly to solving the corresponding two-sided partition problem in each of the fifty bipartite graphs separately. There is no compatibility condition between different matched pairs, since the solid joins are complete.

## Degree, paths and independent sets

The [connectivity argument](README.md#connectivity-independence-and-the-cycle) covers the only complication. Fewer than $21m+r_-$ vertex deletions can empty at most 21 classes. The surviving solid graph has one component containing edges and at most one isolated label. Such a label requires 21 empty classes, leaving at most $r_--1$ additional deletions. Every surviving vertex of the isolated class thus reaches the main component through its matched class. When $r_-=0$ isolation cannot occur. Removing a minimum neighborhood proves equality.

The fixed solid cycle still lifts to a Hamiltonian cycle. Projection to $Q$ excludes triangles. The labels of an independent set are independent in $Q-M$, where the largest size is 22 as shown below. A full neighborhood of $Q$ supplies 22 classes attaining equality, and $22m<50m$ excludes bipartiteness.

## Two finite checks

We reuse [the local design and moment calculation](tree.md#two-local-counts). Write $P=N_Q(q)$ for the 22 points around any label $q$. The other 77 labels are blocks. Two blocks either meet in two points or are adjacent in $Q$ and disjoint. Each triple of points lies in one block. Each pair lies in five blocks, seen also from its six common neighbors including $q$.

For a set $S$ independent in $Q-M$ with $s=|S|$, let $e$ count matched pairs contained in $S$. Recall [equation (1) of the first proof](tree.md#large-sets-of-labels). For **each** of these pairs, sum over outside labels $v$ missing both ends in $Q$. Then

$$
 \sum_v(d_v-4)(d_v-5)=C(s,e),
 \qquad d_v=|N_Q(v)\cap S|,
$$

where $C(s,e)=2(s-2)^2-102(s-2)+1120+12(e-1)$. The summands are nonnegative integers. We need two further facts about the specified matching. The [verifier](packing.py) produces [these finite counts](packing.json).

* If $e\ge4$ then $s\le17$. Choose the $e$ matched pairs successively in increasing order, disallowing cross edges between endpoints. For $e=4,5,6$ there are respectively 238, 33 and 2 choices, and none for seven. Each additional label must avoid all endpoints and their neighbors. The additional labels form an independent set of $Q$ in this remaining domain. Its maximum over the three families is respectively 8, 7 and 4. For this small check, branch on the first remaining label, either omitting it or taking it and excluding its neighbors.
* Fix two points $x,y\in P$ and take the five blocks through them. No sixth block through exactly one of the two points has solid neighbors in $P\setminus\{x,y\}$ disjoint from those of all five. Indeed, each of the five intersections with the sixth block repeats one more point. These five points are distinct. At least four of the five blocks must have a matched incidence at those points, since the sixth block can account for at most one. Of the $100\binom{22}2=23100$ choices, just 105 have four or more matched incidences away from $x,y$. Testing the 32 possible sixth blocks in each gives zero survivors in 3,360 tests. This version does not require that the solid incidences cover every point.

In particular any solid-independent 19-set must be independent in $Q$. Indeed $C(19,e)=-48+12e<0$ for $1\le e\le3$. Every larger set with an edge would contain a 19-set with that edge. Every independent set of $Q$ of size at least 18 lies in a neighborhood, by [the independent-set argument](tree.md#large-sets-of-labels). Thus every solid-independent set of size at least 19 lies in a neighborhood and has at most 22 members.

## A bound independent of the inserted edges

For an induced tree of order at least two let $H,W$ denote the labels contributing at least two vertices and exactly one vertex, respectively. Write $h=|H|,\ w=|W|$. Every label of $H$ has at most one selected solid neighbor by the four-cycle obstruction. Thus $H$ is solid-independent. The solid graph on the occupied labels is a forest, by choosing one selected vertex per label. Set
$$
 t_v=|N_{Q-M}(v)\cap H|\quad(v\in W),\qquad F=\{v\in W:t_v=0\}.
$$
Then $\sum t_v\le h$ and $|F|\ge w-h$.

We prove that every nonstar satisfies
$$
 h\le20,\qquad 3h+w\le66, \tag{1}
$$
with equality in the second inequality possible only for $h=20$. This counts labels before any allowance for omitted vertices.

**A moment bound when $H$ contains a matched pair.** Let $e>0$ be the number of such pairs. For $v\in W$ let $k_v$ count its neighbors among their endpoints and let $\eta_v=d_v-t_v$. An edge to any endpoint is solid. Thus $\sum k_v\le2e$ and $\sum\eta_v\le h-2e$. Triangle-freeness ensures that $v$ occurs in exactly $e-k_v$ of the moment sums. Use

$$
 (d-4)(d-5)\ge18-6d.
$$

If $k_v>0$, the right side at $d_v$ is at most 12. Consequently

$$
 \begin{aligned}
 eC(h,e)&\ge \sum_{v\in W}\big(e(18-6d_v)-12k_v\big)\\
 &\ge e(18w-12h+12e-24).
 \end{aligned}
$$

At $h=15,16,17$ this gives $w\le18,16,14$ respectively. At $h=18$ we have $e\le3$. Since $d_v\le t_v+1$, we may instead use $(d_v-4)(d_v-5)\ge10-4t_v$, whose right side is at most six if $k_v>0$. This gives $10w\le C(18,e)+4h+12\le108$. All four bounds give $3h+w<66$. Larger $H$ cannot contain a matched pair.

**Few heavy labels.** Assume $3h+w\ge66$. For $h\le14$ take a solid-independent subset of $F$ of size $33-2h$ using the forest. Adding it to $H$ gives a solid-independent set of size at least 19, so at least 19 occupied labels lie in some $P$. If exactly $s\ge19$ lie there, each other occupied label has at least $s-17$ solid neighbors there. With $b$ outside labels, $(s-17)b\le s+b-1$ by acyclicity, hence $s+b\le37$. Now $3h+w\le28+37=65$, impossible.

**Independent heavy labels at sizes 15 through 17.** The remaining arguments for these sizes are the [incidence bounds for independent heavy labels](counts.md#independent-heavy-labels-in-q). We spell out their use because no condition on the inserted edges may be assumed.

If $a$ heavy labels are points in some $P$ and $b$ blocks are occupied, then [the triple count](tree.md#many-occupied-labels-in-a-neighborhood) gives
$$
 7b\le3a+\binom{22-a}3,\qquad
 3b\le a+\binom{22-a}3.
$$
For $h=15,16,17$ respectively, $a\ge15,15,16$ suffices to give $3h+w<66$. Indeed $h+w\le22+b$ when $q$ is absent. If $q$ is present, replace $3a$ on the right of the first inequality by 3, since $q$ uses all but at most one solid incidence. This more than compensates for adding $q$ to the support bound. The independent 17-set lemma supplies $a\ge16$ when $h=17$.

For $h=16$ assume there is no such neighborhood. Then every member of $F$ is matched to $H$, since adjoining a label with no neighbor in $H$ gives an independent 17-set. We have $w\ge18, |F|\ge2$. Two nonadjacent $y_1,y_2\in F$ give a solid-independent 18-set with two matched pairs and budget $C(18,2)=12$ per pair. Alternatively if two members are adjacent, use the two budgets $C(17,1)=40$ for adjoining them separately. In this latter case, aside from $y_1,y_2$ and at most two labels seeing their mates, every remaining $v\in W$ misses both ends of at least one of the two pairs, since it cannot see both adjacent labels. Its degree there is at most $t_v+1$. As in the moment bound the cost is at least $6(2-t_v)$ for $t_v\le1$. Hence $2w\le16+4+2+80/6<36$. We may therefore assume $F$ independent in $Q$. Three members would give a 19-set with matched pairs. Thus $|F|=2,w=18$, and each other singleton label has one solid neighbor in $H$. At most two meet the two mates and at most one meets both members of $F$ by acyclicity. The remaining at least 13 labels each miss a pair and see at most three members of the 18-set. Their cost of at least 26 exceeds the two budgets totaling 24.

For $h=15$ we have $w\ge21, |F|\ge6$. Four solid-independent members of $F$ would put $H$ in a neighborhood, so $|F|=6,w=21$. Bipartition the solid forest on $F$ into two independent triples. Each of the other fifteen labels of $W$ has one solid neighbor in $H$. For either triple $I$, $H\cup I$ has size 18 and between one and three matched pairs, since zero would put it in a neighborhood. A label among the fifteen with no solid neighbor in $I$ misses at least $e-1$ pairs and costs at least six per missed pair. For $e=2,3$ their number is at most $e C(18,e)/(6(e-1))\le6$. For $e=1$ the budget is zero, so each must see an endpoint of the pair. It cannot see an endpoint in $I$ and at most one can see a possible endpoint in $H$. Thus there are at least 18 solid edges from the two triples to the fifteen labels combined. Within $F$ there must be at least three edges, since two edges can be covered by two vertices. This contradicts the forest bound of 20 on $W$.

## At least eighteen heavy labels in a neighborhood

We have $H\subseteq P$. Each occupied label outside $P$ supplies only one vertex. Each heavy point must lie in some occupied block if $q$ is absent, by connectivity. This coverage statement concerns $Q$ and need not use a solid incidence.

With $q$ present it uses all but at most one solid neighbor allowed at $H$. Each occupied block requires at least $h-17$ such incidences. Thus for $h\ge19$ there are no blocks and the tree is a star. For $h=18$ there is at most one occupied block and $3h+w\le60$.

Suppose $q$ is absent. Write $b$ for the number of occupied blocks and $\ell$ for the number of occupied points outside $H$. Then $w=b+\ell$. The triple count gives $b\le7,6$ respectively at $h=18,19$. The first bound gives $3h+w\le65$ and equality at 66 in the second case would require six blocks and all 22 points. This gives at least 30 solid edges on 28 labels, impossible.

Four blocks cover at most 20 points. If three meet pairwise they cover at most 14, leaving at most six more. Otherwise there are no triple intersections and at least two intersecting pairs, as no three blocks can be pairwise disjoint. For $h\ge21$ we therefore need at least five blocks. Each needs at least $h-17$ solid incidences, forcing $h=21,b=5$. At least four of the five must contain the missing point, since otherwise the demand is at least $3\cdot4+2\cdot5=22$. These four meet pairwise in six additional points. They are distinct, since three blocks through a heavy point would require two matched edges at that point. Each repeated point needs one matched incidence. The four blocks cannot supply six. This proves $h\le20$ for nonstars.

### Twenty heavy points

Let $x,y$ be the two remaining points, called holes whether occupied or not. Every block needs at least three solid incidences at $H$, so $b\le6$. To have $3h+w\ge66$ we need $b+\ell\ge6$. Four blocks cannot suffice, as they would have to cover all 22 points.

**Six blocks cannot occur.** At least four must contain both holes. Otherwise at least $3\cdot3+3\cdot4=21$ solid incidences are needed. If exactly four do so, each remaining block has to contain one hole and meets each of the four at a further heavy point. These eight repetitions are distinct, since no point of $H$ is in three blocks. Each requires a matched incidence and there are only six blocks.

If five contain both holes, they partition $H$ into five quartets. A sixth block missing both holes would meet three quartets in two points apiece. For each of these three intersections the sixth block would have to supply at least one matched incidence itself. A sixth block through exactly one hole is excluded by the second finite check. Only five blocks contain both holes.

**Five blocks must all contain both holes.** Let $a,c$ count the blocks through $x,y$ respectively. All 20 heavy points are covered. Each occurs at most twice, and each repeated point uses up a matched incidence. Thus the number $f$ of repeated heavy points is
$$
 f=10-a-c\le5.
$$

If any of the five blocks through both holes is missing, look at its quartet. Every selected block through both holes misses the quartet. A block through just one hole covers at most one point of it, and a block through neither covers at most two. The sum of these capacities is $10-a-c$, so $f\ge4$.

Let $j$ be the number of disjoint pairs among the five selected blocks. Counting pairwise intersections gives
$$
 2(10-j)=\binom a2+\binom c2+f.
$$
If $f=5$ then $a+c=5$, so the right side is odd. If $f=4$ then $a+c=6$ and both $a,c$ are odd. Neither can be five, since that would force $j=0$ while the equation gives $j=3$. Hence $a=c=3$ and $j=5$. Four blocks already use their matching at repeated heavy points, so all five disjoint pairs give solid edges. This is a cycle in the solid graph on five blocks, a contradiction.

Therefore the five selected blocks are the five through $x,y$. Both holes cannot be occupied. At least three of the five blocks have solid joins to both, producing a four-cycle. We have $w\le6$, completing (1). The proof only used the fixed solid joins and the possible locations of other edges.

## Tree order and all equality cases

For a nonstar, (1) gives
$$
 |T|\le 3h+w+(m-3)h\le 66+20(m-3)=20m+6.
$$
The [fixed five-branch tree](tree.md) realizes the last quantity for every assignment. A star at a vertex with $r(x)=r_+$ has order $21m+r_++1$. This proves the theorem.

A maximum nonstar requires $m+r_+\le5$, equality in (1), all twenty heavy classes full, five blocks through the holes and one occupied hole. In particular $r_+<m$. Each of the twenty point-to-block joins from the full classes must be solid. Each such point is covered only once, so otherwise at least one selected vertex would be isolated. All five chosen block vertices must be adjacent to the selected vertex of the occupied hole. These conditions are sufficient.

Count vertex sets as follows. Include **both** contributions at a tie.

* If $m+r_+\ge5$ take one star for each vertex with $r(x)=r_+$.
* If $m+r_+\le5$ take each ordered choice of $q$, an occupied hole and a second hole for which the twenty joins are solid. It contributes $m^6$ when all joins from the occupied hole to the five blocks are solid. Otherwise it contributes $m^4$ times the number of edges actually present in its one matched join. Thus the nonstar count is
  $$
   12196\,m^6 + m^4\sum_{a\in M} c_a\,|E_a|.
  $$
  Here $c_a$ counts the ordered choices using matched join $a$ and $|E_a|$ counts its edges. The [finite hole count](counts.md#the-equality-patterns-at-20-heavy-labels) gives $\sum_a c_a=4690$. The [coefficient table](packing.json) gives each value, ranging from 75 to 129. There is no overcount since the heavy labels determine the origin, the holes and, from the selected set, which hole is occupied.

When all matched joins are $r$-regular this specializes to $12196m^6+4690r m^5$ whenever nonstars are maximal. This recovers the [matching counts](counts.md) at $r=1$. At $m=3$ one can take $r=2$ instead, obtaining a tie between stars and five-branch trees. At $m=4$ one can remove all matched joins and still satisfy the induced-tree hypothesis.

## Context

See [Torcivia's triangle-free section](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_trianglefree.tex), the [earlier construction and prior-work discussion](README.md#context-and-credit) and the [matching-deletion theorem for the Clebsch graph](../wowii-199-clebsch-joins). The contrast between the two bases concerns the necessity of local majorities. Both families have Hamiltonian cycles. The original traceability question remains open.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
