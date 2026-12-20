# The largest induced tree has order max(21m + 2, 20m + 6)

We use the graph $Q$, the matching $M$ and the expanded graph $G_m$ in the [construction](README.md). A solid edge belongs to $Q-M$. A matched edge belongs to $M$. Put $m\ge3$.

A star at any vertex has order $21m+2$. For a second tree take every vertex at the twenty labels 3 through 22, and one vertex at index zero at each of

$$
 1,\quad 30,\quad 33,\quad 49,\quad 63,\quad 91.
$$

The five hexads are those through points 1 and 2. Outside those two points they partition the other twenty points into sets of four. All five joins to 1 and the twenty joins to these other points are solid by the [matching list](certificate.json). The hexads have no edges to one another. This gives five branches with $4m$ leaves each and order $20m+6$.

We prove the upper bound by counting how many different base labels can supply vertices to an induced tree. The largest cases rely on the difference between the two sorts of edges. The smaller cases use a second moment on 56 labels.

## Two local counts

Fix $q$ and put $P=N(q)$ in $Q$. Call the 77 labels outside $P\cup\{q\}$ blocks, identifying a block with its six neighbors in $P$. Two blocks intersect in zero or two points according as they are adjacent or nonadjacent. Every triple of points is in exactly one block.

For completeness, fix a block $B$ and write $j_C=|B\cap C|$ for another block $C$. There are 60 other blocks nonadjacent to $B$, since $B$ has 16 neighbors among the blocks. Over these 60 blocks,

$$
 \sum j_C=6\cdot20=120,\qquad
 \sum j_C(j_C-1)=6\cdot5\cdot4=120.
$$

For the first count, each point is in 21 blocks. For the second, each pair of points has six common neighbors including $q$ and $B$. Adjacent blocks make zero contribution. Hence $\sum(j_C-2)^2=0$. The 77 blocks now account for $77\binom63=\binom{22}3$ triples without repetition. This holds around **every** label.

For an edge $xy$ let $R$ be the 56 labels outside $N(x)\cup N(y)$. Here $R$ induces a 10-regular triangle-free graph in which nonadjacent pairs have two common neighbors. To see this using the preceding counts, take $q=x$ and remove the 21 blocks through the point $y$. They form an independent set $U$ in the 16-regular graph on 77 blocks. Each remaining block sees six members of $U$, its common neighbors with $y$ in $Q$. For a fixed remaining block $B$ there are 45 other remaining blocks nonadjacent to it. For each such $C$ put $j_C=|N(B)\cap N(C)\cap U|$. Then

$$
 \sum j_C=6\cdot15=90,\qquad
 \sum j_C(j_C-1)=6\cdot5\cdot3=90.
$$

Indeed, two nonadjacent blocks have four common neighbors within the 77, since two of the six common neighbors lie in $P$. Thus a pair in $U$ has three such common neighbors besides $B$, all outside $U$. Again $j_C=2$ throughout. The other two common neighbors within the 77 lie in $R$.

## Large sets of labels

First, every independent set of $Q$ of size 17 has at least 16 members in some $P=N(q)$. To prove this let $A$ be such a set. If $q\notin A$ has $d$ neighbors in it, the other $s=17-d$ members are blocks on $P$ meeting pairwise in two points. They avoid the $d$ occupied points. Counting incidences and their squares and applying Cauchy–Schwarz gives

$$
 (6s)^2\le(22-d)(6s+2s(s-1)).
$$

For $s>0$ this says $(s-1)(s-10)\ge0$. Unless the conclusion already holds, every outside degree into $A$ is at most seven. Fix $a\in A$. The other 16 labels are pairwise intersecting blocks on $N(a)$. Their point multiplicities $f$ satisfy

$$
 \sum f=96,\qquad \sum f(f-1)=480,\qquad 0\le f\le6.
$$

The two sums force all $f$ to be 0 or 6. Exactly six points have multiplicity zero, so six neighbors of $a$ see no other member of $A$. This would require $6\cdot17$ distinct labels outside $A$, more than 83.

Every independent set of $Q$ of size at least 18 is therefore contained in a neighborhood. Take the 16 points supplied by a 17-subset. A block avoiding these 16 has to be exactly the other six points, and is unique if it exists. It could not coexist with a seventeenth occupied point. Also $q$ cannot belong to the set.

Now let $S$ be independent in $Q-M$ and suppose it contains both ends of $e>0$ matched edges. The graph $Q[S]$ consists of those edges and isolates. The seven groups of the certificate give $e\le7$. Fix one of the edges $xy$. The other $r=|S|-2$ labels form a set $L\subseteq R$ inducing $e-1$ edges. For $v\in R\setminus L$ put $d_v=|N(v)\cap L|$. Then

$$
 \sum d_v=10r-2(e-1),\qquad
 \sum d_v(d_v-1)=2r(r-1)-4(e-1).
$$

For the second count each ordered nonadjacent pair in $L$ has two common neighbors in $R$, both outside $L$ because its induced maximum degree is one. In particular the following **nonnegative integer sum** will be useful. Use $s=|S|$.

$$
 C(s,e)=\sum_{v\in R\setminus L}(d_v-4)(d_v-5)
        =2r^2-102r+1120+12(e-1).
 \tag{1}
$$

| $s$ | 15 | 16 | 17 | 18 | 19 | 20 | 21 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $C(s,e)-12e$ | 120 | 72 | 28 | −12 | −48 | −80 | −108 |

At size 21 the expression is negative for $e\le7$. A larger set with an edge would contain such a 21-set. Consequently **every set of size at least 21 independent in $Q-M$ lies in a neighborhood of $Q$ and has size at most 22**. At size 20 with an edge we must have $e=7$. In that case each outside label has at least three neighbors in $S$ in the original graph, and at most three outside labels have just three. Indeed any label with degree at most three misses both ends of at least four of the seven edges. For each missed edge its summand in (1) is at least two, or at least six for degree at most two. Each edge has budget four. The total budget 28 permits at most three labels of degree three.

## Counting an induced tree

Take an induced tree $T$ of order at least two. Write $H$ for the labels supplying at least two vertices, $W$ for those supplying one, $h=|H|$, $w=|W|$. Let $D$ count omitted vertices in the $h$ classes relative to filling them completely. It suffices to prove that either $T$ is a star or

$$
 h\le20,\qquad 3h+w-D\le66.
 \tag{2}
$$

Indeed $|T|=3h+w-D+(m-3)h$. Thus every nonstar has order at most $66+20(m-3)=20m+6$. The use of 3 here is a way of recording the size, without changing the graph or the tree.

Two observations apply throughout.

* Each label in $H$ has at most **one vertex** of $T$ among its solid neighbors, since two would give a square. In particular $H$ is independent in $Q-M$. For $v\in W$ let $t_v$ count its solid neighbors in $H$. Then $\sum_W t_v\le h$.
* The solid graph on the occupied labels is a forest. Choose one representative at each label. Every solid edge is present among these vertices. Therefore any subset of the occupied labels has a subset of at least half its size independent in $Q-M$.

Write $F=\{v\in W:t_v=0\}$. Then $|F|\ge w-h$. Adding to $H$ any subset of $F$ independent in $Q-M$ preserves independence in that graph.

## Many occupied labels in a neighborhood

We first dispose of cases that use no matching moments beyond the large-set bound.

Suppose at least 20 occupied labels are in $P=N(q)$. If their number is $s$, every other occupied label has at least $s-17$ solid neighbors among them. Count edges of the solid forest. With $b$ other occupied labels this gives $(s-17)b\le s+b-1$. Hence $s+b\le29$ for $20\le s\le22$. When $h\le17$ this implies $3h+w\le2h+29\le63$.

Another useful count applies if $a$ labels of $H$ belong to $P$. Let $b$ be the number of occupied blocks on $P$, excluding $q$. For a block containing $z$ of the $22-a$ points outside these $a$, at least $5-z$ solid edges go to these $a$ points. Such incidences across occupied blocks total at most $a$. Each triple is in only one block. From $3z\le8+\binom z3$ and $z\le2+\binom z3$ we obtain

$$
 7b\le3a+\binom{22-a}3,\qquad
 3b\le a+\binom{22-a}3.
 \tag{3}
$$

For $h=16$ and $a\ge15$ this gives $b\le11$. For $h=17$ and $a\ge16$ it gives $b\le9$. Thus $3h+w\le 2h+22+b+1\le66$ in both cases. This settles the case $h=17$ with $H$ independent in $Q$, by the 17-set argument.

### When $H$ is independent in $Q$ and $h\ge18$

Now $H\subseteq P$. Every occupied label outside $P$ is a singleton in the tree. Each label of $H$ must have a solid neighbor in the tree. Indeed its only possible nonsolid neighbor class has at most one selected vertex, serving at most one of the selected vertices in the label. Thus each heavy label has exactly one solid neighbor in the tree.

If $q$ occurs it uses all but at most one of the $h$ solid incidences available at $H$. Every occupied block needs at least $h-17$ of them. For $h\ge19$ there is no block, so the tree is a star. For $h=18$ at most one block can occur and $3h+w\le60$.

Assume henceforth that $q$ is absent. Let $\ell$ count the occupied points of $P\setminus H$. Then $w=b+\ell$.

* For $h=18$ or 19, (3) gives respectively $b\le7$ or $b\le6$. With $\ell\le22-h$ this gives (2).
* For $h=20$ each block needs at least three solid incidences at $H$, so $b\le6$. Only $b+\ell>6$ needs attention. The tree has exactly $20m-D+b+\ell-1$ edges. There are $20m-D$ solid edges from the heavy vertices to the blocks. Of the $6b$ block-to-point incidences in $Q$, at most $b(2-\ell)$ go to unoccupied points, 20 have already been counted, and at most $\ell$ more are lost to a matching at the light points. A missing matched incidence at a heavy label costs an omitted vertex. All these losses together cost at most $D$ there. Hence
  $$
  b+\ell-1\ge 6b-b(2-\ell)-20-\ell-D.
  $$
  For $(b,\ell)=(5,2),(6,1),(6,2)$ this requires respectively $D\ge2,3,7$, which suffices.
* For $h\ge21$, at most five blocks occur, since each needs at least four solid incidences. Four blocks cover at most 20 points. To see this, the intersection graph of four blocks has no independent triple, by triangle-freeness of $Q$. If three meet pairwise, their union has at most 14 points, leaving at most six more. Otherwise no point belongs to three blocks, and at least two intersecting pairs each repeat two points. Thus we would need five blocks. This requires $h=21$, since with 22 each needs at least five solid incidences. At least four of the five must contain the one missing point of $H$. Otherwise the total demand at $H$ is at least $3\cdot4+2\cdot5=22$. Those four blocks meet pairwise in another point in $H$. Such a point cannot be in three of them, since at most one incidence at it is matched. So six distinct pair intersections need six matched incidences, whereas the four blocks supply at most four. This is impossible.


## A matched pair among the heavy labels

Suppose $Q[H]$ has $e>0$ edges, and $h\ge15$. Here $h\le20$ by the size bound. We have the stronger estimate

$$
 \sum_{v\in W}t_v\le h-e+D/2.
 \tag{4}
$$

Indeed, for the two labels of a matched pair, suppose each has a solid neighbor in the tree. These two neighbors are distinct because $Q$ is triangle-free. If the pair retains two matching edges, their ends together with the two solid neighbors give a cycle. Thus at least $m-1\ge2$ vertices have been omitted from the two classes. The pairs are disjoint. This proves (4) and also bounds the number of solid incidences at any fixed such pair by $1+D/2$.

If $h=20$ then $e=7$. The special degree bound following (1) gives $t_v\ge3$ except for at most three labels, with $t_v\ge2$ throughout. Thus $3w-3\le13+D/2$, giving $w-D\le5$.

For $15\le h\le19$ choose one matched pair $xy$ of $H$. Among $W$, the neighbors of either end are solid neighbors, as their matching is already used. Their total contribution to $\sum_W(2-t_v)_+$ is at most $1+D/2$. All other labels of $W$ lie in $R\setminus L$ for this pair and $S=H$ in (1). They satisfy $d_v\le t_v+1$. For $t_v=0,1$ their summands in (1) are at least 12 and 6 respectively. Therefore

$$
 2w\le\sum_W t_v+\sum_W(2-t_v)_+
 \le h-e+1+D+C(h,e)/6 .
 \tag{5}
$$

Use $e\le7$ in (5), after collecting its net coefficient $+1$. The resulting upper bounds are

| $h$ | 15 | 16 | 17 | 18 | 19 |
|---|---:|---:|---:|---:|---:|
| $w-D$ | 21 | 18 | 14 | 12 | 9 |
| $3h+w-D$ | 66 | 66 | 65 | 66 | 66 |

This proves (2) whenever the heavy labels include an edge and $h\ge15$.

## The remaining cases

It remains to exclude $3h+w-D\ge67$ for $h\le14$ and for $h=15,16$ with $H$ independent in $Q$. Assume such a violation. Then

$$
 w\ge67-3h,\qquad |F|\ge67-4h.
$$

The solid forest on $F$ supplies a subset $I$ of size $34-2h$ independent in $Q-M$. Put $S=H\cup I$, of size $34-h$. For any such choice,

$$
 \sum_{v\in W\setminus I}|N_{Q-M}(v)\cap S|\le h+w-1 .
 \tag{6}
$$

The contribution from $H$ is at most $h$. The edges into $I$ from $W\setminus I$ lie in a forest on $w$ vertices.

**At most 14 heavy labels.** Now $|S|\ge20$. If independent in $Q$ it is contained in a neighborhood, a case already excluded by the solid forest count. Otherwise necessarily $h=14$, $|S|=20$, $|I|=6$ and $e=7$ in (1). Every outside label sees at least three solid neighbors in $S$ except for at most three that see at least two. By (6),

$$
 3(w-6)-3\le14+w-1,
$$

contrary to $w\ge25$.

**Fifteen heavy labels.** We have $|S|=19$ and $|I|=4$. If independent in $Q$, the set $S$ is contained in a neighborhood, so $a=15$ in (3) gives $b\le11$. Then $3h+w\le 2h+22+11+1=64$. Otherwise every edge of $Q[S]$ uses a member of $I$. Hence $e\le4$, and (1) forces $e=4$ and $C=0$. Every outside vertex has at least four neighbors in $S$. A vertex with fewer misses both endpoints of one matched edge and contributes positively for that edge. Now (6) gives $3(w-4)\le15+w-1$, contrary to $w\ge22$.

**Sixteen heavy labels.** If some outside label misses $H$ entirely in $Q$, adjoining it gives an independent 17-set. Thus at least 15 heavy labels are in a neighborhood, already settled by (3). Every member of $F$ therefore has exactly one neighbor in $H$, its mate.

There are at least three members of $F$. Three pairwise nonadjacent ones in $Q$ would give, together with $H$, a 19-set with just three matched edges, contradicting (1). Choose two adjacent members $y_1,y_2$ of $F$ with mates $x_1,x_2\in H$. Apply (1) separately to $H\cup\{y_i\}$ and edge $x_i y_i$. Each budget is $C(17,1)=40$.

In $\sum_W(2-t_v)_+$ the two $y_i$ contribute four. Other neighbors of $x_1,x_2$ in $W$ are solid neighbors and contribute at most two in total. Each remaining $v$ misses at least one $y_i$ by triangle-freeness, so is counted in at least one of the two budgets. There $d_v\le t_v+1$. As in (5),

$$
 2w\le16+4+2+80/6<38,
$$

contrary to $w\ge19$. This exhausts the cases and proves (2).

## Consequences

The two trees at the beginning attain the two quantities in the formula. For $m\ge5$ the larger quantity is strictly $21m+2$, so every maximum tree is a star. Each vertex is the center of a unique such tree and the center determines the vertex set. Thus there are exactly $100m$ largest induced trees for $m\ge5$.

The proof uses just the finite base data, including the seven matching groups. It does not require a classification of trees by exhaustive search. The [base verifier](check.py) includes a direct check of all 1,100 graphs used in (1), independently of the local derivation.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. See the [statement and credits](README.md). Apache-2.0.
