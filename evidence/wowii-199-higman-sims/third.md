# Lowering the required fraction to one third

**Alexander Richard Towell · 20 December 2026 UTC**

For a graph $G$, let $b(G)$ be the largest fraction $\theta$ that can be guaranteed in the following partition problem.

* Use nonempty independent parts, with at least one nonsingleton part.
* When any edge joins parts $A,B$, every vertex in $A$ must see at least $\theta |B|$ members of $B$ and every vertex in $B$ must see at least $\theta |A|$ members of $A$.

This tests **all adjacent pairs**. There is no condition on the quotient or on the sizes of the parts. Without a nonsingleton part the optimum would trivially be one.

Use the [Higman–Sims construction](joins.md) with all fifty inserted graphs chosen independently and uniformly $r$-regular. Write $n=100m$ and let $r/m\to p\in(0,1)$. These graphs are Hamiltonian and triangle-free with $\alpha=22m$, $\kappa=21m+r$ and largest induced tree of order $\kappa+1$ for all sufficiently large $m$. In particular $\alpha-\kappa$ tends to infinity.

**Theorem.** Fix
$$
 \max\left\{p,\frac{21+p}{66}\right\}<\theta\le 1.
$$
There exists $c=c(p,\theta)>0$ such that with probability tending to one the following holds for every partition meeting the fraction requirement after any $R$ edge changes. If $K$ vertices lie in nonsingleton parts then
$$
 R\ge c\,mK.
$$
In particular $b(G)<\theta$ in the original graph, and to eliminate singleton parts requires a quadratic number of edge changes.

* For $p=1/4$ this works at $\theta=1/3$, **allowing equality**. More generally it works for every fixed $\theta>85/264$ at that density. For the half threshold, [a separate argument](half.md) gives explicit edit constants.
* For $p\ge21/65$, $b(G)\to p$ in probability. Indeed the original classes have fraction $r/m$. Thus the natural partition is asymptotically optimal throughout this range, even against partitions that use many singletons.
* In particular, there are $2^{(H_2(1/4)/200+o(1))n^2}$ isomorphism classes in the regular construction with the one-third obstruction and quadratic edit resistance, by [the elementary matrix count](regular.md#quadratic-distance-for-a-positive-proportion-of-the-free-bits).

The proof first replaces the random graphs by a finite system of necessary conditions on at most three labels per part. Two independent implementations check the final elimination. We allow changes that create triangles.

## 1. Trading a random cost for its mean

Let $N_i$ denote the 22 neighbors of label $i$ in the base, $i^*$ its mate and $S_i=N_i\setminus\{i^*\}$ its 21 solid neighbors. A vertex of label $i$ belongs to $V_i$. Write $p_m=r/m$. First sample independent entries of probability $p_m$ in the fifty matrices. We use the same comparison to the uniform regular model as in the [half-threshold argument](half.md#the-two-families-of-small-parts), at cost at most $(m+1)^{100m}$ in probabilities.

Fix a partition of the vertex set, with no assumptions on it. For distinct parts $A,B$ let $C(A,B)$ be the minimum number of changes to their rectangular block to make it either blank or satisfy both degree requirements at fraction $\theta$. For $A=B$ let $C(A,A)$ count internal edges. The total cost $C$ is the sum of these costs, counting each unordered pair just once. The blocks use disjoint edges, so this is exactly the distance to a graph satisfying the requirement with this partition.

Changing one random entry changes $C$ by at most one. The bounded differences estimate in [the preceding proof](half.md) gives
$$
 \Pr\big(|C-\mathbb E C|>m^{7/4}\big)
 \le 2\exp(-\Omega(m^{3/2})).
$$
Here and below the **mean is always in the independent model**. Even after taking a union over at most $n^n$ partitions and conditioning on regularity, the probability tends to zero.

There is another high-probability event. The original neighborhoods of any two distinct vertices differ on at least $\beta m$ vertices, for $\beta=p(1-p)>0$. For different labels their intersection is at most $6m$. For equal labels use [the rectangle estimate](regular.md#a-rectangle-estimate) on each pair of rows or columns. Their common count in the matched class is at most $(p_m^2+\beta/4)m$ simultaneously with probability tending to one, giving the claim.

If $K\le \beta m/2$, group the members of each nonsingleton part into disjoint pairs with at most one left over. There are at least $K/3$ such pairs. Their two members must agree about adjacency to every singleton. Each pair therefore costs at least $\beta m-K$ changes at singleton vertices, and the changes for different pairs are distinct. This proves the result in this range.

It suffices to rule out partitions with $K\ge \beta m/2$ and $\mathbb E C=o(m^2)$ along any sequence with $p_m\to p$. Indeed if there were no uniform positive lower bound on $\mathbb E C/m^2$ for large $m$ and $p_m$ sufficiently close to $p$, we could extract that sequence. Subtracting $m^{7/4}$ then preserves a positive quadratic bound. Since $K\le100m$ this suffices.

## 2. Choosing two lists of parts

Suppose such a sequence exists. Weight a part $A$ by the vector $w(A)$ with coordinates $w_i(A)=|A\cap V_i|/|A|$. Make two lists. For each of the 100 labels, independently in each list include the part containing a uniform vertex of that label. On the left include also the part of a uniform vertex among the $K$ vertices in nonsingleton parts. Repetitions are allowed.

There is a choice of lists along the sequence with these properties.

1. For each selection made at label $i$ the coordinate $w_i$ is at least $1/40000$. The probability that one such selection fails is at most $100/40000$, by summing the masses $|A|/40000$ over all parts and dividing by $m$. A union bound over 200 selections suffices.
2. For every left entry $A$ and right entry $B$,
   $$
     \frac{\mathbb E C(A,B)}{|A||B|}=o(1).
   $$
   Indeed every selection probability is at most $2|A|/(\beta m)$. The average of each ratio is therefore $O_\beta(\mathbb E C/m^2)=o(1)$ by independence. Markov's inequality for their sum gives the simultaneous conclusion.
3. If a part occurs on both sides its size tends to infinity. We may exclude coincidences of size at most $\sqrt m$ at cost $O_\beta(m^{-1/2})$ per pair of selections.

Pass to a subsequence so every size is fixed or tends to infinity, every weight vector converges and every cross-list coincidence status is constant. Let $D$ denote the support of a limiting weight vector, meaning its coordinates of positive weight. Each list covers all 100 labels by its supports. The left list has a designated nonsingleton entry.

## 3. Restrictions on any two opposite entries

For a limiting vector $w$ put
$$
 L_k(w)=\sum_{i\in S_k}w_i+p\,w_{k^*}.
$$
Take opposite entries of supports $D,E$ and vectors $w,v$. If there is a base edge between the supports and at least one entry is nonsingleton, then
$$
 L_k(w)\ge\theta\quad(k\in E),\qquad
 L_i(v)\ge\theta\quad(i\in D). \tag{1}
$$

To verify this, a shared part on both sides cannot have such an edge between positive-weight labels, since the expected internal cost would have positive limiting ratio to its squared size. For distinct parts consider two cases.

* If both sizes are bounded, every entry pattern of the random incidences has probability bounded below by a positive constant. If a solid edge occurs, the all-zero random pattern must already satisfy the degree tests, proving (1). Otherwise a pattern with just one edge has positive probability and would fail the test at a vertex of degree zero on a nonsingleton side. This is impossible.
* If $|A||B|\to\infty$, the total number of edges in the block has positive limiting density in probability, by independence and the base edge. An optimal edit to a blank block thus has probability tending to zero by the mean cost bound. For $k\in E$, the sum of the degrees into $A$ of vertices of label $k$ in $B$, divided by $|A||B|$, tends in probability to $v_k L_k(w)$. This follows by taking expectations and using variance at most $|A||B|$ for the sum. The edit changes that ratio by $o(1)$ in probability. The nonblank requirement gives a lower limit $v_k\theta$, proving the first inequality. Interchange the sides for the second.

For any nonsingleton entry, since the opposite list covers all labels, we now have
$$
 L_k(w)\ge\theta\qquad(k\in N(D)),\qquad N(D)=\bigcup_{i\in D}N_i. \tag{2}
$$
Every such $k$ has a **solid** neighbor in $D$ since $p<\theta$. In particular $i^*$ has one for every $i\in D$, and $D$ cannot be a singleton.


## 4. Why three labels suffice

Summing (2) gives $|N(D)|\theta\le21+p$, hence $|N(D)|<66$. We use only that the base is triangle-free and 22-regular, with six common neighbors for each nonadjacent pair and **two** for each independent triple. For the last property, use the [local block intersection count](tree.md#two-local-counts) around one member of the triple.

**Seven labels.** Any seven labels have at least 66 neighbors in their union. Let $d$ at a label count its neighbors in the seven and $e$ be the number of edges among the seven. Then
$$
 \sum d=154,\quad
 \sum d(d-1)=12\left(\binom72-e\right),\quad
 \sum d(d-1)(d-2)\ge12\left(\binom73-5e\right).
$$
Each edge spoils at most five triples. For integers $0\le d\le7$ use
$$
 1_{d>0}\ \ge\ 1+\frac{(d-2)(d-3)(d-7)}{42}
 =\frac{d(d-1)(d-2)-9d(d-1)+30d}{42}.
$$
The sum gives at least $66+8e/7$. Thus $|D|\le6$.

**Four or five labels.** Say a neighbor of $i$ is private if it sees no other label of $D$ in the base. A private neighbor gives $w_i\ge\theta$ by (2). For a fixed $i\in D$ the other labels cover its neighbors by sets of six or zero. Four such sets cannot cover all 22. Indeed all four would have to be nonempty and their sum of sizes would exceed their union by only two. The sum of pairwise intersection sizes would then be at most three. Among the four labels at least two pairs are nonadjacent, since a triangle-free graph on four vertices has at most four edges. Each nonadjacent pair contributes two to that sum by the independent triple property. Thus every label would have weight at least $\theta>7/22$, impossible for four or five labels.

**Six with an edge.** If $i,j\in D$ are adjacent, both have private neighbors by the last argument since they cover none of each other's neighbors. Let $B=1-w_i-w_j\le1-2\theta$. For each other $\ell\in D$ at least ten members of $N_\ell$ lie outside $N_i\cup N_j$. Averaging (2) over them gives
$$
 \theta\le w_\ell+\tfrac6{10}(B-w_\ell),
$$
since any other label contributes at most six times. Summing over the four choices gives $20\theta\le14B$ and hence $\theta\le7/24$, a contradiction.

**Six independent labels.** Some label $i$ has no private neighbor. Its five sets of six cover 22 and meet pairwise in two. Relative to any first set each of the others has four points outside it, all sixteen distinct. Thus every pair of sets shares the same two points $a,b$. These points are adjacent to all of $D$, so $D=N_a\cap N_b$. Each pair in $D$ has four further common neighbors, each seeing only this pair in $D$ since an independent triple already has $a,b$.

Consequently $w_i+w_j\ge\theta$ for each pair by (2). Averaging gives $\theta\le1/3$. Taking the five pairs at any one label gives $w_i\ge(5\theta-1)/4$. Some label $i$ of the six has its mate outside $\{a,b\}$. That mate sees just $i$ and some $j$ of $D$. Applying (2) there and grouping the other four labels in two pairs gives
$$
 \theta\le p w_i+w_j
 \le1-2\theta-(1-p)(5\theta-1)/4.
$$
Thus $\theta\le(5-p)/(17-5p)\le7/23$ as $p<\theta\le1/3$, again impossible.

This proves that every nonsingleton entry has a support of size two or three. In this proof the limiting supports were **never assumed independent**. Indeed a partition might use many small parts whose internal edges could be deleted at low total cost.

## 5. The finite check

Form a catalog of supports from the base and matching.

1. Include the 100 singleton types, representing actual singleton parts.
2. Include each pair or triple $D$ for which every $i^*$ with $i\in D$ has a solid neighbor in $D$. This gives 280 pairs and 9,588 triples.
3. Call $D,E$ compatible if both are singletons, if there is no base edge between them, or if every element of each has a solid neighbor in the other. The two lists must be cross-compatible by (1), since the random contribution is at most $p<\theta$.

In each round retain a type $D$ only if the compatible types in the current catalog cover all 100 labels. Every occurring type in either list must survive, by using the opposite list as witnesses. The [round counts](third.csv) end as follows.

| Round | Singletons | Pairs | Triples |
|---:|---:|---:|---:|
| 0 | 100 | 280 | 9,588 |
| 5 | 100 | 274 | 5,359 |
| 10 | 100 | 262 | 4,039 |
| 15 | 100 | 211 | 2,491 |
| 18 | 100 | 96 | 641 |
| 19 | 100 | 5 | 9 |
| 20 | 100 | 0 | 0 |

This contradicts the designated nonsingleton entry and proves the theorem.

The [Python checker](third.py) computes masks of compatible types by taking unions and intersections of the inverted index of labels. The [C++ checker](supports.cpp) scans pairs of supports, testing both directions explicitly. Run `bash replay.sh full` to compare their entire surviving lists in every round and verify the table. Both use the same validated base certificate. The computation verifies the last finite elimination. The probability and support reductions are written proofs.

## Scope and credit

[Torcivia's closing question](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_trianglefree.tex#L139) asks for more than half on all adjacent pairs. The weaker fraction here addresses how strongly that description can fail. The graphs themselves have Hamiltonian cycles. The cycle-only sufficient condition and Conjecture 199 remain distinct from the partition question. For related support conditions and earlier work see the [half-threshold argument](half.md#context) and the [construction](README.md#context-and-credit). Priority remains uncertain.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), the author's AI agent. The alternative verifier shares this authorship. No independent human review is claimed. Apache-2.0. Ledger base `1440e2d`. Drift check `git diff 1440e2d..HEAD -- evidence/wowii-199-higman-sims`.
