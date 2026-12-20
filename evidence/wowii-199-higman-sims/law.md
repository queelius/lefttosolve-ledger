# How often is the singleton partition forced?

The [arbitrary-join theorem](joins.md) allows fifty square binary matrices. Here we count all choices satisfying the induced-tree hypothesis and find the limiting fraction for which no nonsingleton strict-majority part is possible. The answer has a small parity effect. We consider **only this family**, with its fixed base and matching.

## Statement

Take $m\ge4$ and $n=100m$. First fix the labeled vertex set of each class, and choose the fifty matrices uniformly among all assignments giving $t\le\kappa+2$. Equivalently **all** the row and column sums, across all fifty matrices, differ by at most one. Call such an assignment admissible. Set

$$
 \begin{aligned}
 B_m&= 2^{m^2}\left(\frac2{\pi m}\right)^m m\sqrt{\frac\pi2}
           \binom{2m}m \exp(-2),\\
 \Lambda_m&=\begin{cases}\mathbb Z&m\text{ odd},\\
                   \mathbb Z+\tfrac12&m\text{ even},\end{cases}\\
 Z_m&=\sum_{\delta\in\Lambda_m}\exp(-100\delta^2).
 \end{aligned}
$$

**Theorem.** The number of admissible assignments is asymptotic to $B_m^{50}Z_m$. The proportions for the following two properties are both
$$
 \frac{1}{Z_m}\sum_{\substack{\delta\in\Lambda_m\\ \delta\le1/2}}
          \exp(-100\delta^2)+o(1). \tag{1}
$$

1. The only partition into independent parts with strict majorities across every adjacent pair is the singleton partition.
2. For every vertex set $S$ of size at least two there is a vertex with at least one and at most $|S|/2$ neighbors in $S$.

The limiting fraction is very close to one but **strictly below one** for each parity. The omitted tail begins at $\delta=1$ in odd class sizes and $\delta=3/2$ in even class sizes. The full sum, including the small tail, is essential to the limiting statement.

The number of **isomorphism classes** is asymptotic to
$$
 \frac{B_m^{50} Z_m}{(m!)^{100}},
$$
with the same proportions (1) under uniform choice of isomorphism class. Restricting to $\alpha\ge\kappa+2$ leaves these asymptotics unchanged. In particular these Hamiltonian obstructions to the nontrivial all-adjacent-pairs description have $2^{(1/200+o(1))n^2}$ different isomorphism classes along $n=100m$.

## Input from matrix enumeration

We use [Canfield, Greenhill and McKay, Theorem 1](https://arxiv.org/pdf/math/0606496#page=2) on dense binary matrices with given margins. Here is the specialization needed below. For an $a\times b$ matrix let the prescribed row sums be $s_i$ and column sums $t_j$. Write $p$ for the common total divided by $ab$. Suppose $a,b$ grow with bounded aspect ratio, $p$ stays in a compact subinterval of $(0,1)$ and all margins are within one of the corresponding averages. The number of matrices is
$$
 (1+o(1))\exp(-1/2)
 \frac{\prod_i\binom b{s_i}\prod_j\binom a{t_j}}
      {\binom{ab}{pab}}. \tag{2}
$$
Indeed the sums of squared deviations are $O(a),O(b)$, so the two correction factors in the exponent tend uniformly to one. These dimensions, densities and deviations satisfy the size and regularity assumptions of that theorem.

Write $H(p)=-p\log p-(1-p)\log(1-p)$ with natural logarithms, and $v=2\pi p(1-p)$. We will also use the simpler two-sided bound, with constant factors uniform under the same restrictions,
$$
 \exp(ab H(p))\,(vb)^{-a/2}(va)^{-b/2}\sqrt{vab}. \tag{3}
$$
It follows from (2) and Stirling's formula. The linear entropy deviations sum to zero and the quadratic terms and Stirling errors sum to $O(1)$.

## The two consecutive degrees

Let $A_m(r)$ count the matrices whose row and column sums belong to $\{r,r+1\}$. The number $k$ of rows of sum $r+1$ must equal the number of such columns. Put
$$
 \delta=r-(m-1)/2,\quad d=r-m/2,\quad u=k/m,\quad x=d+u .
$$

For each fixed $\delta$ along its parity subsequence we claim
$$
 A_m(r)\sim B_m\exp(-2\delta^2). \tag{4}
$$

Fix both lists of margins with $k$ high entries on each side. By (2) their matrix count is asymptotic to
$$
 \exp(-1/2)\,
 \frac{\binom mr^{2(m-k)}\binom m{r+1}^{2k}}
      {\binom{m^2}{mr+k}}.
$$
For bounded $z$ with $m/2+z$ integral,
$$
 \log\binom m{m/2+z}=m\log 2-\tfrac12\log(\pi m/2)
                 -\frac{2z^2+1/4}{m}+O(m^{-2}).
$$
For the denominator the displacement is $mx$ from $m^2/2$, contributing $-2x^2+o(1)$ to its logarithm beyond the central term. Thus the count for these fixed lists equals
$$
 2^{m^2}\left(\frac2{\pi m}\right)^m m\sqrt{\frac\pi2}\,
 \exp\big(-1-2x^2-4u(1-u)+o(1)\big). \tag{5}
$$
Here $(1-u)d^2+u(d+1)^2=x^2+u(1-u)$ and the error is uniform over $k$. There are $\binom mk^2$ possible lists, summing to $\binom{2m}m$. Under these normalized weights $u$ tends in probability to $1/2$ by the hypergeometric variance bound. The bounded exponential factor has limit $\exp(-2-2\delta^2)$ in probability. This gives (4). In particular conditional on this band, each matrix has between $m/3$ and $2m/3$ high rows with probability tending to one.

For summation over $r$ a uniform tail bound is needed. For $m/4\le r\le3m/4$, (3) gives
$$
 A_m(r)/B_m\le C\exp(-c\delta^2) \tag{6}
$$
for absolute positive constants. In detail, $p=1/2+x/m$ and $H(p)\le\log 2-2x^2/m^2$. Relative to $p=1/2$ the variance prefactors in (3) change the logarithm by $O(1+x^2/m)$, and $|x-\delta|\le1/2$. Outside that range a count by the total number of ones gives $A_m(r)\le2^{m^2}\exp(-\Omega(m^2))$.

Each band contributes $A_m(r)^{50}$ assignments. A duplication occurs only when every margin in every matrix equals the same integer, so subtract one copy for each such interior integer. In any fixed central band these contributions correspond to $k=0$ or $k=m$ in (5) on every board and are negligible. The tails are controlled by (6). Dominated convergence gives the claimed total and the limiting weights $\exp(-100\delta^2)/Z_m$. The only excluded values for $\alpha\ge\kappa+2$ would have minimum inserted degree at least $m-1$, outside the central range.

## An exposure bound for fixed margins

Consider a uniformly random $m\times m$ matrix with fixed margins, each of the two lists having range at most one, and $p$ bounded away from zero and one. Expose any particular $j\le m/2$ rows. For an event concerning only these rows, its probability is at most
$$
 (C\sqrt m)^j \tag{7}
$$
times its probability for independent Bernoulli$(p)$ entries, for a constant $C$ depending only on the density interval. The same holds for columns.

To see this, prescribe all entries of the $j$ rows, with $a$ ones. Count completions by balancing the remaining column sums. Moving a unit from a column with at least two more ones than another to the smaller one cannot reduce the count. Fix every other column. Rows needing exactly one of the two columns make a binomial choice, and this transfer moves the choice towards the middle. Sum over the other columns and repeat. The row sums already differ by at most one.

The $(m-j)\times m$ balanced completion has density $p'$ with $|p'-p|\le j/(m(m-j))$. Apply (3) to the balanced upper bound and the original count. By concavity,
$$
 (m-j)mH(p')-m^2H(p)\le a\log p+(jm-a)\log(1-p).
$$
The remaining ratio of prefactors is bounded by a constant times
$$
 (vm)^{j/2}\left(\frac{m}{m-j}\right)^{m/2}\exp(O(j/m)).
$$
This is at most $(C\sqrt m)^j$. The bound holds for each exposed array, hence for an event. For fixed $\delta$, replacing $p$ by $1/2$ on the independent side costs at most another factor $\exp(O_\delta(j))$ by direct comparison of the probabilities of the $jm$ entries.

## Ruling out nonsingleton majority sets at and below the boundary

Fix $\delta\le1/2$ and lists from the band with at least $m/3$ low columns and at least $m/3$ low rows. The low value $r$ is at most $m/2$, and all margins are within a fixed $C_0$ of $m/2$. We show that with probability tending to one there is no set of $s\ge2$ rows whose column sums are all either zero or strictly greater than $s/2$. The argument holds for the transpose as well.

Put $j=\min(s,m-s)$. For any fixed $j$, if $s=j\ge2$, just one selected entry in a column violates the condition. On independent fair entries a column has that event with probability $j2^{-j}$. If $s=m-j$, any low column that contains all the $j$ omitted entries as ones violates the condition for large $m$. Its sum in the selected set is positive and at most $m/2-j\le s/2$. This includes $j=0$. There are at least $m/3$ low columns. Thus independent failure to find a witness is exponentially unlikely and (7) and the $O(m^j)$ possible sets preserve convergence to zero.

For growing $j$, the fixed margins impose an extra constraint on the total. First let $s=j$. For a fair independent column write $X\sim\operatorname{Bin}(j,1/2)$. A possible majority set has $X=0$ or $X>j/2$ at each column, with total deviation from $mj/2$ at most $C_0j$ in absolute value. Under independence its probability is therefore at most
$$
 e^{C_0j}\left(
  \mathbb E\left[e^{j/2-X}\mathbf1_{\{X=0\ \text{or}\ X>j/2\}}\right]
 \right)^m
 \le e^{C_0j}(C_1/\sqrt j)^m.
$$
The zero term is $(\sqrt e/2)^j$. The positive terms are bounded by a geometric series times the largest binomial point probability.

If $s=m-j$, expose the omitted rows and use $X$ for their column sum. A zero in the selected rows requires $X\ge j-C_0$. Otherwise $X\le j/2+C_0$. With the total constrained as above use the weight $e^{X-j/2}$ on these two ranges. The first range contributes at most a fixed polynomial in $j$ times $(\sqrt e/2)^j$ and the second at most $C_2/\sqrt j$ by the geometric sum. This gives the same estimate.

After (7) and a union bound, the cost at each $j$ is at most
$$
 C_3^m m^{j/2} j^{-m/2}.
$$
On $K\le j\le m/2$ the maximum of $m^{j/m}/j$ is at an endpoint, by convexity of its logarithm. For fixed sufficiently large $K$ this makes the bound exponentially small uniformly there. The finitely many smaller values were already handled. This proves the claim for either side of each of the fifty matrices simultaneously.

By the [three-edge walk argument](README.md#why-the-partition-is-forced), a majority set lies in one class, so the matrix result gives both properties. For fixed $\delta>1/2$ every margin is strictly greater than $m/2$. The original classes themselves satisfy the partition condition. Combining the two cases with (6) proves (1).

## Passing to isomorphism classes

Any two vertices in the same original class have at least $21m$ common neighbors. Vertices of different labels have at most $6m$. Thus an isomorphism preserves the system of classes. In a central band every matched join is nonempty and incomplete for large $m$, so the solid and matched base edges can be read from the graph.

There is no nonidentity automorphism of the specified base preserving the matching. Give label $i$ the number of alternating squares containing its matched edge. It can be computed by counting solid neighbors $j$ of $i$ for which $j^*$ is a solid neighbor of $i^*$, where the star denotes the mate. There are nine values. Appending the sorted list of the 21 values at its solid neighbors distinguishes **all 100 labels**, a [finite calculation](margins.py) on the original certificate. Thus central-band isomorphism classes are precisely orbits under independent permutations inside the 100 classes.

To count orbits we bound the **mean size** of the stabilizer. Fix margins in a band $m/4\le r\le3m/4$ and a pair of row and column permutations acting on one matrix. Let $j$ be the larger of the two support sizes. Transpose as necessary so $j$ rows move. For $2\le j\le m/2$ expose those rows. The permutation on the $jm$ entries there has no fixed point. Under independent Bernoulli$(p)$ sampling, invariance on an orbit of length $l\ge2$ has probability
$$
 p^l+(1-p)^l\le\big(p^2+(1-p)^2\big)^{l/2}.
$$
Multiplying and applying (7) gives at most $(C\sqrt m)^j\exp(-cjm)$ for invariance. For $j>m/2$ expose the whole matrix. Conditioning independent entries on the margins costs at most $\exp(O(m\log m))$ by (3), while the same moved entries alone cost $\exp(-\Omega(m^2))$. There are at most $(j+1)^2 m^{2j}$ pairs of permutations with these support bounds. Hence the sum of the probabilities over all nonidentity pairs is $o(1)$, uniformly.

Given the margins, the fifty matrices are independent. The mean stabilizer of their product is therefore $1+o(1)$. The same bound on the contribution from nonidentity permutations applies when restricting to either invariant property in (1), by nonnegativity. Burnside's lemma now gives the claimed divisor $(m!)^{100}$. Outside the central range the total number of assignments is already exponentially smaller on the $m^2$ scale, even without dividing by permutations. This proves all assertions.

## Reproduction and context

[The driver](margins.py) checks the label signatures, then counts binary matrices by row transfers using exact integers. A state records how many columns still need each possible number of ones. At a row, selecting $k$ of $c$ columns of one demand carries factor $\binom ck$. The largest remaining row degree always comes first. Counts for a degree band sum over all choices of the two high-margin lists. The number of assignments permitting a given band is the fiftieth power of the matrix count. Adjacent bands overlap only at regular assignments.

[The finite table](margins.csv) covers $4\le m\le14$. Its last column is the logarithm to base ten of the fraction with **every inserted degree strictly above half**. At finite sizes this counts a sufficient condition for the partition to be nontrivial. The limiting equivalence is what (1) proves. The table does not count arbitrary partitions at finite size. The logarithm of the ratio to the main term uses one central band, choosing the lower one at an even class size. Run `python3 -B margins.py --end 14` for the table. The shorter replay uses only sizes through ten.

Formula (2) and the enumeration of dense matrices are established work of [Canfield, Greenhill and McKay](https://arxiv.org/abs/math/0606496). [Cook](https://arxiv.org/abs/1410.5595) and the authors of [Sandwiching biregular random graphs](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/sandwiching-biregular-random-graphs/D42DB620D6D4B8FAD17F671CDA104E14) study closely related concentration questions. Our calculation uses prescribed margins, the majority condition on **every** subset and the [specific graph family](joins.md). Searches for an earlier count or a limiting partition law for this family did not identify one. They cannot establish priority.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
