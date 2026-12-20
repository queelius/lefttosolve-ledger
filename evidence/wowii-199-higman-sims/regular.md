# What happens when every inserted degree is the same?

Set all inserted degrees to $r$. Independently on each of the fifty matched pairs of the [general construction](joins.md), choose a uniform simple $r$-regular bipartite graph with $m$ labeled vertices on each side. The ambient graph has order $100m$, vertex connectivity $21m+r$ and independence number $22m$. For $m\ge4$ the induced-tree hypothesis holds for every choice of $r$ and every outcome.

**Theorem.** As $m\to\infty$, the probability that only the singleton partition satisfies the strict-majority condition is given by the table. The entries marked exact hold for each $m\ge4$. The same conclusions hold for the stronger condition excluding every nonsingleton [majority set](README.md#why-the-partition-is-forced).

| Inserted degree | Probability |
|---|---:|
| $r=0$ | 0, exact |
| $r=1$ | 1, exact |
| $r=2$ | $\exp(-125/6)+o(1)$ |
| $3\le r\le m/2$ | $1-o(1)$, uniformly |
| $r>m/2$ | 0, exact |

This is a different model from [uniform choice under the tree bound](law.md), which allows degrees to differ by one. The proof here needs no dense matrix asymptotic.

## A rectangle estimate

Let $M$ be one uniformly random $m\times m$ binary matrix of line sum $r$ and put $p=r/m$. For given sets of $s$ rows and $z$ columns,
$$
 \Pr(\text{the rectangle is zero})\le
 \left(\frac{\binom{m-z}r}{\binom mr}\right)^s\le (1-p)^{sz}. \tag{1}
$$

Expose the rows in the rectangle sequentially. Condition on earlier rows, all zero in the $z$ target columns. Those columns have maximum remaining demand. A choice for the next row with one of its ones outside the target can be changed by moving that one to an unused target column. This cannot decrease the number of completions. If the two demands were equal the two choices are equivalent by a permutation. Otherwise this change balances the residual demands. To check the balancing assertion, fix all other columns of the completion. The remaining two columns have forced entries and a set of rows requiring one entry each. Moving their demands closer together moves the resulting binomial coefficient towards the middle.

Starting at a uniform $r$-subset avoiding the target, perform a fixed number of such moves, choosing the departing and arriving positions uniformly at each step. By separate permutation symmetry the final row is uniform given its number of target ones. Its mean number of completions is at least the original mean. Thus the conditional probability of avoidance is at most the uniform-subset fraction, proving (1). If avoidance is impossible the bound is immediate.

Taking complements gives the analogous all-ones bound $p^{sz}$. For $Y$ the number of common ones of $s$ fixed rows,
$$
 \mathbb E\binom Yz\le\binom mz p^{sz},\qquad
 \mathbb E(1+u)^Y\le(1+p^s u)^m\quad(u\ge0). \tag{2}
$$
This gives the usual binomial upper tail by exponential Markov. The same holds for common zeros with $1-p$ in place of $p$ and for the transpose.

## Reducing to one side of one matrix

The [solid three-edge walks](README.md#why-the-partition-is-forced) prevent a majority set from meeting two labels. Inside a class, every solid neighbor sees the entire class, so the only issue is the matched join. A set of $s\ge2$ rows can be a majority set only if every column has zero or at least $h=\lfloor s/2\rfloor+1$ ones among them. In particular
$$
 s\le2r-1,\qquad |N(S)|\le y=\lfloor rs/h\rfloor
 \quad\text{if }r>0.
$$

For $r=0$ or $r>m/2$ the original classes give a strict-majority partition. For $r=1$ the displayed constraint is impossible.

**Degree two.** Here $s=2,3$ are the only possibilities. If $s=2$ every touched column sees both rows, giving a four-cycle component. For $s=3$ each touched column must see two of the three, giving a six-cycle component. Conversely either component permits a nontrivial partition. Use its two sides as parts and all other vertices as singletons. Complete joins create no further restrictions.

A bipartite cycle on two specified sets of $j\ge2$ vertices has $(j!)^2/(2j)$ possibilities. By decomposing into cycles, the number of all matrices divided by $(m!)^2$ is
$$
 [z^m]\exp\left(\sum_{j\ge2}\frac{z^j}{2j}\right)
 =[z^m](1-z)^{-1/2}\exp(-z/2).
$$
Forbidding four- and six-cycles multiplies the series by $\exp(-z^2/4-z^3/6)$. The coefficient ratio tends to $\exp(-5/12)$. Indeed the coefficients of $(1-z)^{-1/2}$ are asymptotic to $1/\sqrt{\pi m}$, and convolution with the coefficients of an entire factor multiplies this asymptotic by its value at one here. One may split the convolution at $m/2$, using exponential decay for the tail. Independence over the fifty choices gives the stated limit.

## The uniform range from three to half

**Sparse degrees.** Let $3\le r\le m/8192$. If $s$ rows are a majority set, their ones lie in a set of $y$ columns as above. By (1) the probability of such a witness of size $s$ is at most
$$
 \binom ms\binom my
 \left(\frac{\binom yr}{\binom mr}\right)^s
 \le \left(\frac y m\right)^{rs-s-y}
      \exp(s+y)(y/s)^s.
$$
We have $y<2r$, $y\le rs/2$ and $s\le rs/3$. Using $s\log(y/s)\le y$ bounds this by
$$
 \left[\exp(4/3)(2r/m)^{1/6}\right]^{rs}.
$$
The bracket is bounded strictly below one and tends to zero for bounded $r$. Summing over fewer than $2r$ values gives $o(1)$ uniformly, by treating bounded $r$ and $r\to\infty$ separately.

**Intermediate densities.** For $1/8192\le p\le0.49$ the gap $p/2-p^2$ is bounded below by a positive constant. By (2), with probability tending to one every two rows have fewer than $r/2$ common ones. This prevents a majority set. At the $r$ columns of any one of its members there would be at least $r(s-1)/2$ incidences with the other $s-1$ members, contradicting the codegree bound.

**Near half, including equality.** For $0.49\le p\le0.5$ let $z$ count untouched columns for a putative majority set. Counting the $rs$ ones gives
$$
 z\ge m/(s+1),\qquad s,z\le m-r.
$$
The second pair of bounds uses the existence of at least one untouched column. In particular $z=1$ is impossible for large $m$.

For fixed $2\le s\le15$, $0.51^s<1/(s+1)$. Apply the common-zero bound in (2) to these rows and take a union bound. For fixed $2\le z\le15$, at least $m/z-1$ rows vanish on these columns, again exponentially unlikely since $0.51^z<1/z$.

If $s,z\ge16$, use (1) directly. Since $m\le(s+1)z\le2sz$, the logarithm of the number of possible rectangles divided by $sz$ is at most
$$
 \frac{\log(2ez)}{z}+\frac{\log(2es)}s
 \le \frac{\log(32e)}8<-\log(0.51).
$$
The probability after the union bound is exponentially small, since $sz\ge m/2$ and there are at most $m^2$ size pairs. This finishes all ranges. Transposing and taking a union bound over the hundred sides proves the theorem.

## Small regular joins

[The table](regular.csv) counts labeled matrices on **one** matched pair. To obtain either probability for the graph, divide the corresponding count by the total and raise to the fiftieth power. For example, at $m=7,r=3$ there are 68,938,800 matrices. Of these 49,593,600 force the singleton partition, while 45,360,000 exclude every nonsingleton majority set. Thus the two events can differ. Two identical rows or two identical columns always permit a nontrivial partition. Absence of these twins does not suffice, even at $m=6,r=2$, where two six-cycles are possible.

[The search](regular.cpp) fills rows in order, grouping columns with the same prefix. Within a group of size $b$, each choice of $a$ columns contributes weight $\binom ba$ and splits the group according to the new entry. A column needing all remaining rows is forced. This gives every labeled matrix its correct weight because permutations within a group preserve all four predicates being counted. For each completed matrix without twins the search tests each possible part on either side against the individual vertices opposite it. It then tries partitions into passing parts, always covering the first unused vertex. In every nonempty block of two parts it checks that **each** row and column has a one. This last check is essential, since the individual tests allow zero. A nontrivial partition on just one side would force twins.

All totals through $m=8$ agree with the separate [margin recurrence](margins.py), and all degree-two entries agree with the cycle formula above. A direct check through $m=5$ using all labeled row choices and ordinary set partitions also agreed.

## Quadratic distance for a positive proportion of the free bits

Take $r=\lceil m/4\rceil$. With probability tending to one, every same-side codegree in every matched join is at most $\lambda=0.063m$ by (2). We record the consequences to make clear which parts of the earlier edit estimates transfer.

* If the edited graph stays triangle-free, at least $n^2/1800$ changes are necessary to obtain a strict-majority partition without singleton parts. The same lower bound holds to cover all vertices by disjoint nonsingleton majority sets. Fewer than $m/9$ changes at each vertex force every majority set to have size at most one.
* If triangles may be created, at least $n^2/10000$ changes are necessary for such a partition. Fewer than $m/12$ changes at each vertex force the singleton partition.

Indeed in the [one-label argument](resilience.md#when-one-label-accounts-for-the-good-vertices) use $r-2\lambda\ge0.124m>m/9$, $5m/8-4\lambda>m/9$ and $5m/32>m/9$. The same proof gives incident cost at least $ms/9$. The walk count $63m^2/8$ suffices for the global bound. In the [arbitrary-edit proof](arbitrary.md), $r>m/6$ and $0.49(r-5\lambda/4)>m/12$. These and the one-label bound are all that is needed to run the same elimination.

Consequently this last robust subfamily alone has
$$
 2^{(H_2(1/4)/200+o(1))n^2}
$$
isomorphism classes, with $H_2$ the binary entropy in bits. To see this, the number of matrices with row sums $r$ and arbitrary column sums is $\binom mr^m$. The balanced column list maximizes the count by the same two-column argument, and there are at most $(m+1)^m$ lists. This brackets the regular count within the required precision. Choose fifty independent matrices, retain a fraction tending to one, and divide by at most $n!$ for relabeling.

## Sources and scope

The degree-two enumeration is classical, see [OEIS A001499](https://oeis.org/A001499). For earlier codegree and edge concentration methods see [Cook](https://arxiv.org/abs/1410.5595) and [Klimošová, Reiher, Ruciński and Šileikis](https://arxiv.org/abs/2010.15751). The application to majority sets uses the [particular graph construction](README.md) and a direct rectangle estimate. No new general concentration theorem is claimed.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
