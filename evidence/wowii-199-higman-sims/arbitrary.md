# Robustness even when triangles may be created

Let $J_d$ be the [projective example](resilience.md) with $d\ge3$, $m=(4^d-1)/3$ and $n=100m$. This argument needs the partition condition in **both directions**. Once triangles are allowed, the walk argument for a single set no longer suffices.

**Theorem.** Make $R$ arbitrary edge changes to $J_d$, counted by the symmetric difference. Partition the resulting simple graph $G$ into nonempty independent sets so that whenever two parts share an edge, every member of each part sees more than half the other part. If $K$ vertices lie in parts of size at least two, then

$$
 K\le\frac{10000R}{n}.
$$

In particular, eliminating all singletons takes at least $m^2=n^2/10000$ changes. In fact $K\le 24R/m$ when $R<m^2$. If each vertex has fewer than $m/12$ incident changes, the only possibility is the singleton partition regardless of $R$.

Write $N_i$ for the original neighbors of label $i$ in the 100-vertex graph $Q$, $i^*$ for its mate, and $S_i=N_i\setminus\{i^*\}$ for its solid neighbors. Recall that each label has 21 solid neighbors, distinct labels have at most six common neighbors, and the matched joins have degree $r=(m-1)/4$ and codegree $\lambda=(m-5)/16$.

## 1. The possible labels of a part with few changes

Write $c(x)$ for the number of changes incident to $x$ and $I(A)=\sum_{x\in A}c(x)$. For this proof call a vertex good if $c(x)<m$. Consider a part $A$ with

$$
 s=|A|\ge2,\qquad I(A)<ms/12. \tag{1}
$$

It contains $b<s/12$ vertices that are not good. Its good vertices represent at most two labels. Indeed, the union of the neighborhoods of three good vertices with distinct labels has size greater than

$$
 3(21m+r)-18m-3m=42m+3r.
$$

We used the original neighborhoods, subtracted all three pairwise intersections and allowed for incident deletions. But every vertex meeting $A$ sees more than half of it. Thus the union of **all** neighborhoods of vertices of $A$ has size at most

$$
 \frac{2}{s}\sum_{x\in A}\deg_G(x)<42m+2r+m/6,
$$

which is smaller because $r>m/6$. If only one label occurs among the good vertices, [the one-label inequality](resilience.md#when-one-label-accounts-for-the-good-vertices) contradicts (1). Thus exactly two labels occur. Denote them by $i,j$ and their good vertex counts by $a_i,a_j$.

There are at least 15 labels in $S_i\setminus N_j$. A single good vertex of label $i$ has retained over $14m$ neighbors there. Every such neighbor needs a strict majority in $A$. At most $a_i+b$ of its neighbors there can be obtained without adding edges to the good vertices of label $j$. Thus $a_i+b>s/2-s/168$, since otherwise at least $14m(s/168)=ms/12$ additions are needed. Interchanging the two labels yields

$$
 0.49s-b<a_i,a_j<0.51s,\qquad a_i,a_j>0.4s. \tag{2}
$$

We claim that $i^*\in N_j$. If this fails, no vertex of label $j$ had an edge into $V_{i^*}$. Apply the [counting inequality](resilience.md#a-counting-inequality-for-edits) to the nonexceptional (good) vertices with $a=a_i$ and $L=\lfloor s/2\rfloor-b>0$. We have $(a_i-1)/L\le5/4$, since $a_i-1<0.51s-1$ and $L\ge 5s/12-1/2$. Therefore

$$
 I(A)\ \ge\ bm+a_i(r-5\lambda/4)
       \ \ge\ bm+a_i\,\frac{11m+9}{64}
       \ >\ \frac{ms}{12},
$$

where $0.49\cdot11/64>1/12$. This contradicts (1). Because $i\ne j$, the edge from $j$ to $i^*$ is solid. By symmetry,

$$
 \boxed{\,i^*\in S_j,\qquad j^*\in S_i.\,} \tag{3}
$$

Call the unordered pair $p=\{i,j\}$ the type of $A$. It is one of 280 pairs satisfying (3), each arising from an alternating four-cycle with two matched edges.

## 2. Which labels require changes elsewhere?

Put in $F$ every vertex of every nonsingleton part failing (1), and also every vertex elsewhere with $c(x)\ge m$. From the definition,

$$
 |F|\le 24R/m,
$$

since $\sum_x c(x)=2R$. We will prove there is no part satisfying (1) if $|F|<24m$.

Let $P$ be the unknown family of types that actually occur in parts satisfying (1). For $p=\{i,j\}\in P$ consider the following labels $k$ in either orientation of $i,j$.

* $k\in S_i\setminus N_j$.
* No type $\{k,\ell\}\in P$ has $\ell\in N_j$.

Call this set of labels $E(p,P)$. Enlarging the second argument can only shrink the set. The two orientations give disjoint sets of labels.

Fix one part $A$ of this type and good vertices $x,y\in A$ of labels $i,j$, respectively, each minimizing its incident cost among good vertices of its label in $A$. By (1) and (2),

$$
 c(x)+c(y)\le I(A)/\min(a_i,a_j)<5m/24.
$$

For $k$ as above, take $z\in V_k\setminus F$. Originally $xz$ was an edge. If it has been deleted, charge the deletion to $x$. Otherwise the part $C$ containing $z$ is distinct from $A$ and adjacent to it. **The vertex $y$ must see more than half of $C$.** No good vertex of $C$ originally had an edge to $y$. This is immediate for a singleton. Otherwise $C$ satisfies (1) and the second condition on $k$ excludes any good label in $N_j$. At most $|C|/12$ of its vertices are not good. Thus more than $5|C|/12$ edges from $y$ to $C$ must be additions.

Count a part $C$ just once for all the labels $k$ in this orientation, so that its added edges account for at most $|C|$ vertices $z$. Do the same with $x,y$ interchanged. A deletion at $x$ and an addition at $x$ are different changes, and likewise at $y$. It follows that

$$
 \sum_{k\in E(p,P)} |V_k\setminus F|
 \le \frac{12}{5}\big(c(x)+c(y)\big)<m/2. \tag{4}
$$

For two occurring types $p,q$, possibly equal, the vertices outside $F$ above the union $E(p,P)\cup E(q,P)$ therefore number fewer than $m$. Since $|F|<24m$ and each class has size $m$, we get

$$
 |E(p,P)\cup E(q,P)|\le24. \tag{5}
$$

## 3. A finite elimination on the 100 labels

Start with the 280 candidates from (3). Attach an empty set $B_p$ to each. The invariants are that all occurring types remain and $B_p\subseteq E(p,P)$ for each occurring type. For each remaining candidate $p$, form

$$
 U_p=\{q\text{ remaining}: |B_p\cup B_q|\le24\}.
$$

Simultaneously replace $B_p$ by $B_p\cup E(p,U_p)$, then remove all candidates with $|B_p|>24$. If $p$ occurs, (5) ensures $P\subseteq U_p$, so $E(p,U_p)\subseteq E(p,P)$. Hence both invariants hold at every step.

The [replay](edits.py) computes (3) and the updates directly from [the certificate](certificate.json). The successive numbers remaining are

$$
 280,\ 280,\ 265,\ 225,\ 183,\ 142,\ 92,\ 26,\ 0.
$$

See the [round counts](edits.csv). Run `python3 -B edits.py`. This proves $P=\varnothing$ when $|F|<24m$.

If $R<m^2$, this condition holds and all vertices in nonsingleton parts lie in $F$. Thus $K\le24R/m$. Otherwise $10000R/n\ge n$. Under the local hypothesis $c(x)<m/12$ every nonsingleton part satisfies (1) and $F$ is empty, so there is no such part. This completes the proof.

This is a lower bound on the edit distance to the all-adjacent-pairs condition in [Torcivia's closing question](https://github.com/davidtorcivia/conjecture-199/blob/2f9153b34af4b06eaef4bc30156bd727307fbdb2/paper/sec_trianglefree.tex#L139). The theorem imposes no Hamiltonian requirement on the edited graph or its quotient. No optimality of the constants is asserted.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
