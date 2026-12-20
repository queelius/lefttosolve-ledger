# Even half of every adjacent part can require singletons

**Alexander Richard Towell · 20 December 2026 UTC**

In the [Higman–Sims construction](joins.md), let $m$ tend to infinity and choose the fifty inserted bipartite graphs independently and uniformly with every degree $r=\lceil m/4\rceil$. Write $n=100m$. Every outcome is triangle-free, nonbipartite and Hamiltonian. For $m\ge 4$ the connectivity is $\kappa=21m+r$, the independence number is $22m$, and the largest induced tree has $\kappa+1$ vertices.

A partition is called **weak** here if it has nonempty independent parts and whenever two parts share any edge, **every** vertex of each part sees **at least half** the other part. This allows equality, in contrast with the threshold in [Torcivia's closing question](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_trianglefree.tex#L139). There is no constraint on the quotient graph or on the part sizes.

**Theorem.** With probability tending to one, the following hold simultaneously for all simple graphs obtained by $R$ arbitrary edge changes and all weak partitions of the resulting graph. Let $K$ be the number of vertices in nonsingleton parts.

* If $R<m^2$ then $K\le24R/m$. For all $R$ we have $K\le 10000R/n$.
* If every vertex experiences fewer than $0.084m$ changes, then $K=0$, regardless of $R$.

In particular the original graph admits only the singleton partition. Eliminating all singletons requires at least $n^2/10000$ changes, even allowing triangles. By the [regular count](regular.md#quadratic-distance-for-a-positive-proportion-of-the-free-bits), there are $2^{(H_2(1/4)/200+o(1))n^2}$ isomorphism classes from these regular joins with the stated properties. Here $H_2$ is binary entropy in bits.

For any graph the weak condition on a single set of size two holds automatically. We need the condition in **both directions between parts**. For a pair part $A=\{x,y\}$ and any other part $B$, the vertices of $B$ agree on whether they have a neighbor in $A$. When $B$ is a singleton its vertex must see either both of $x,y$ or neither. These constraints permit a simultaneous probability bound over all possible partitions.

## The two families of small parts

Use the [notation for arbitrary changes](arbitrary.md). In the original graph the 21 solid neighbors $S_i$ of label $i$ support complete joins. Only the join to its mate $i^*$ is random. Write $N_i=S_i\cup\{i^*\}$. In the edited graph put $c(x)$ equal to the number of changes incident to $x$ and $I(A)=\sum_{x\in A}c(x)$. A nonsingleton part of size $s$ has low cost if

$$
 I(A)<\tau ms,\qquad \tau=0.084.
$$

Call distinct labels $i,j$ compatible if $i^*\in S_j$ and $j^*\in S_i$. Equal labels are incompatible. We first prove that with probability tending to one, in any weak partition after any edits there are

1. fewer than $\sqrt m$ low-cost pairs with incompatible labels,
2. fewer than $\sqrt m$ low-cost parts of size four lying within one label.

For this step start with independent entries of probability $p=r/m$ on each of the fifty matrices. All other pairs of vertices have fixed adjacency. Conditioning on the row and column sums being $r$ gives the desired distribution. The conditioning event costs a factor at most $(m+1)^{100m}$ in probabilities. Indeed $r$ is a mode of the binomial row sum and hence has probability at least $1/(m+1)$. Once all row sums are prescribed, the balanced column list is most frequent by the [two-column argument](regular.md#a-rectangle-estimate). This gives another factor of $(m+1)^{-m}$ per matrix in the lower bound for the event.

### Pairs

Fix a partition of the vertices and a subfamily of $b\ge\sqrt m$ incompatible pair parts. Orient each as $A=\{x,y\}$ with labels $i,j$ so that $i^*\notin S_j$. Let $U=V_{i^*}\setminus A$, of size at least $m-2$. For each vertex $u$ outside $A$ let $X_u$ be the indicator that $u$ has an original neighbor in $A$. These indicators are independent for fixed $A$. For $u\in U$ we have

$$
 \Pr(X_u=1)\in\{p,2p-p^2\}\subseteq[p,1/2]
$$

for large $m$, since there is one random incidence with $x$ and either a second random incidence or no edge with $y$.

Compute a cost $T_A$ from the original graph by summing over all other parts $B$.

* For a singleton $B=\{u\}$ with $u\in U$, count one if exactly one of $xu,yu$ is present. Its expectation is at least $p$. Count zero for other singletons.
* If $|B|\ge2$ count
  $$
   \frac{1}{|B|-1}\sum_{\{u,v\}\subset B}|X_u-X_v|.
  $$

A weak partition makes every term zero for the edited indicators. Changing one incidence with its endpoint in $A$ changes this sum by at most one. Therefore $I(A)\ge T_A$. For $u,v\in U$ distinct, the disagreement probability is at least $2p(1-p)$ by independence and the range of the two probabilities. With just one in $U$ the probability is at least $p$. Thus every nonsingleton $B$ contributes expectation at least $p(1-p)|B\cap U|$, by counting the $|B|-1$ comparisons incident to each marked vertex. In total

$$
 \mathbb E\sum_A T_A\ge p(1-p)(m-2)b=(0.1875+o(1))mb.
$$

The sum depends on at most $2bn$ independent entries, those incident to the pairs. Changing an entry alters the sum by at most two since a pair part can be charged at each end. By the bounded differences inequality the probability the sum is below $2\tau mb=0.168mb$ is $\exp(-\Omega(mb))$. This is necessary for all the chosen pairs to be low cost.

### Four vertices of one label

For a fixed part $A$ of this kind count vertices of the matched class that see exactly one member of $A$. The count is at most $I(A)$ because each must lose its single neighbor or gain another. Its mean in the independent model is

$$
 4p(1-p)^3 m=(0.421875+o(1))m>4\tau m.
$$

Over $b\ge\sqrt m$ disjoint such parts, the sum uses at most $4bm$ entries and again changes by at most two per entry. The same lower-tail bound holds.

There are at most $n^n$ partitions, and at most $4^n$ choices of subfamilies and orientations per partition. The factor for conditioning and all choices together are $\exp(O(m\log m))$. The two failure probabilities after this union bound tend to zero. The inequalities held for any edits producing the indicated partition, so no union over edits is needed.


For completeness, the probability bound used here follows by revealing the entries one by one. Each difference of successive conditional expectations has conditional mean zero and absolute value at most two. Its conditional exponential moment at $t$ is at most $\cosh(2t)\le\exp(2t^2)$ by convexity. Iterating over $N$ entries and optimizing the exponential bound gives lower-tail probability at most $\exp(-a^2/(8N))$ at distance $a$ below the mean.

## Larger parts with few edits

Fix an outcome with the two properties above and with all codegrees within a side of an inserted graph at most $\lambda=0.063m$. The [rectangle bound](regular.md#a-rectangle-estimate) gives this last property with probability tending to one.

Let $A$ be a low-cost part. Say a vertex is good if $c(x)<m$ and let $b$ denote the number of other vertices of $A$, so $b<\tau s$. There are at most two labels among the good vertices. In fact the union of the neighborhoods of three good vertices from distinct labels has size greater than $42m+3r$, using at most $6m$ for each pair intersection before the edits and fewer than $3m$ deletions. But each vertex meeting $A$ must see at least $s/2$ of it. The entire union has size less than $42m+2r+2\tau m$, a contradiction.

For $s\ge3$ put $L=\lceil s/2\rceil-1-b>0$. The [incident cost inequality](resilience.md#a-counting-inequality-for-edits) still holds with this value of $L$. In detail, suppose $a$ good vertices have label $i$ and no other good member had a neighbor in $V_{i^*}$. For an original count $t$ from a vertex of that class into the $a$ vertices, the final count into all good members is zero or at least $L+1$. The number of changed incidences is at least $t(L+1-t)/L$. Sum and use the codegree bound to obtain

$$
 I(A)\ge bm+a\left(r-\lambda\frac{a-1}{L}\right). \tag{1}
$$

* **One good label.** If $s=4$ all members are good and this is one of the small parts just treated. For $s=3$ or $s\ge5$, with $a=s-b$, we have $(a-1)/L\le 5/2$. For $s\ge13$ use $s-6b\ge6$ and $L\ge s/2-1-b$. For $s\le11$ we have $b=0$, and for $s=12$ we have $b\le1$. Equation (1) contradicts low cost since $1/4-(5/2)0.063=0.0925>\tau$.
* **Two good labels.** Let their counts be $a_i,a_j$. There are at least fifteen labels in $S_i\setminus N_j$. A good vertex over $i$ retains more than $14m$ neighbors there. Each needs $s/2$ neighbors in $A$, of which at most $a_i+b$ can be obtained without additions to good members over $j$. Hence $a_i+b>(1/2-\tau/14)s=0.494s$. Interchanging labels gives
  $$
    0.410s<a_i,a_j<0.506s.
  $$
  If $i^*\notin S_j$, no good member over $j$ had a neighbor in $V_{i^*}$. For $s\ge3$ we have $(a_i-1)/L\le5/4$. For $s\ge18$ use $0.506s-1\le (5/4)(0.416s-1)$. For smaller $s$ use $a_i\le\lfloor s/2\rfloor$ and $b\le1$, with $b=0$ for $s\le11$. By (1),
  $$
    I(A)\ge bm+0.17125m\,a_i>0.494\cdot0.17125ms>\tau ms .
  $$
  Thus the two labels are compatible, or $s=2$ and the pair is one of the exceptional small parts.

Consequently, apart from the two small families, every low-cost part has a compatible type $\{i,j\}$, and each of its two good labels accounts for more than $0.410s$ vertices.

## Eliminating compatible types

Let $F$ contain all members of nonsingleton parts that are not low cost, all members of the exceptional small parts, and all vertices with $c(x)\ge m$. Charging the first and third categories to distinct incidences, and using the bounds on small parts, gives
$$
 |F|\le\frac{2R}{\tau m}+6\sqrt m .
$$
Thus $|F|<24m$ for sufficiently large $m$ if $R<m^2$. The same holds under the local hypothesis, in which case only the two small families contribute.

The [finite elimination for arbitrary changes](arbitrary.md#3-a-finite-elimination-on-the-100-labels) now works unchanged. Here are the inequalities that allow its reuse. Write $P$ for the types of the remaining low-cost parts. Fix such a part of type $p=\{i,j\}$. Choose good members $x,y$ minimizing costs within the two labels. Then $c(x)+c(y)<\tau m/0.410$. For $k\in S_i\setminus N_j$ with no partner $\ell\in N_j$ such that $\{k,\ell\}\in P$, each vertex of $V_k\setminus F$ either lost its edge to $x$ or belongs to a part $B$ where $y$ must gain at least $(1/2-\tau)|B|$ edges. This is because no good vertex in $B$ originally saw $y$. For singleton $B$ this follows directly, and otherwise it follows from the absence of the partner.

Count each such $B$ once per orientation. Including the orientation interchanging $i,j$ gives at most
$$
 \frac{c(x)+c(y)}{1/2-\tau}<\frac{0.084m}{0.410\cdot0.416}<m/2
$$
vertices outside $F$ on the corresponding labels. For two occurring types their combined excluded labels have fewer than $m$ vertices outside $F$ and hence number at most 24. The [eight rounds on 280 compatible types](edits.csv) rule out every type. This part is deterministic and uses only the base and matching.

## Finishing the estimate

Only the exceptional small families and parts of cost at least $\tau ms$ can contribute to $K$. Thus $K\le 2R/(\tau m)+6\sqrt m$. To remove the additive term, suppose an exceptional pair or four-set $A$ occurs. Pick two of its members. Their original neighborhoods differ on at least $2(r-\lambda)\ge0.374m$ vertices, using the codegree bound within one label and the $6m$ intersection bound otherwise. In the edited graph they must agree on adjacency to every singleton. Therefore

$$
 0.374m-K\le I(A)<4\tau m=0.336m.
$$

So $K>0.038m$. For sufficiently large $m$ we can absorb $6\sqrt m=o(K)$, giving $K\le24R/m$ since $2/\tau<24$. Without exceptional parts the bound already holds. Under the local hypothesis all nonsingleton parts have low cost, so $K\le6\sqrt m$ and the exception is impossible. For $R\ge m^2$ use $K\le100m$. This proves the theorem.

## Context

Agreement on which other parts a vertex sees is the support condition in [Everett and Borgatti's role colouring](https://doi.org/10.1016/0165-4896(91)90080-B). We impose independent parts and an additional quantitative neighborhood condition. The lower bound concerns every adjacent pair of parts. The solid cycle still gives complete joins around a cycle, and the examples satisfy the spanning-path conclusion of [Conjecture 199](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/). The proof does not exclude weak partitions in all the deterministic examples. For example, one may apply the same transposition of indices within each class of the matching construction and use its orbits as parts.

This argument uses random choices for an existence and counting result. There is no reliance on sampling to estimate the probability. Searches of papers and public code have not resolved priority. Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), the author's AI agent. No independent human review is claimed. Apache-2.0. Evidence base `ebb68a7`. Drift check `git diff ebb68a7..HEAD -- evidence/wowii-199-higman-sims`.
