# From prime-square residues to ordinary inputs

Continue with the [notation and finite bounds](README.md). For $n>2$ odd let $r=\lfloor\log_2 n\rfloor$. Let $R(n)$ count the $k$ in $[1,r]$ for which $n-2^k$ is squarefree. Every such remainder is positive. Set $R(1)=0$. Over the whole of this dyadic interval there are $r$ opportunities and as many as $\asymp 2^r$ inputs. The length of the list grows with the sample.

## A comparison for logarithmically many shifts

Here is the version of the sieve comparison we need. It adapts the stopped expansion in [Brice Pouly, Lemma 10.2](https://hexagonmath.org/pdf/2612.02476v1#page=17). That argument treats consecutive sites for power-free numbers. We keep the identity of the hitting primes, use nonconsecutive shifts and choose the truncation for a power saving.

Let $I$ be any interval of odd integers in $[1,X]$. Fix $r\le C\log X$ even shifts $h_j$ such that $1\le n-h_j\le X$ for every $n\in I$ and every $j$. At each odd prime $p$ record which of the $r$ differences are divisible by $p^2$. An empty set is a blank. For any function $F$ of the full list of records with $|F|\le1$,

$$
\sum_{n\in I}F(n)=|I|\,\mathbb E F+O_{C,\epsilon}(X^{2/3+\epsilon}).
$$

The expectation uses independent uniform residues at the odd prime squares. Only finitely many records are nonblank almost surely by summability. There is no regularity assumption on the function on these finite configurations. The error is absolute even on a short interval.

**Proof.** Replace the records for $p>Y=X^{1/3}$ by blanks. Under the model the cost in the formula is $O(Xr/Y)$. On the integer side no $p>\sqrt X$ can occur. For each shift and each remaining prime the count is at most $|I|/p^2+1$. The total cost is $O(Xr/Y+r\sqrt X)$. Here and below each residue modulo an odd integer occurs in $I$ with discrepancy at most one.

Process primes up to $Y$ in order. Expand a function in a coordinate into its value with that coordinate blank, plus the difference from that value. Stop a branch as soon as the product $d$ of the primes at which a difference was taken exceeds $Y$. A branch has at most one description for each squarefree $d\le Y^2$, since the order is fixed. Its absolute value is at most $2^{\omega(d)}$, and it vanishes unless every selected prime hits. At most $r^{\omega(d)}$ tuples of selected residues can contribute. Each is a single class modulo $d^2$.

If $d\le Y$, the branch depends just on those residues. Its discrepancy is at most $(2r)^{\omega(d)}$ by counting each class. In a stopped branch the unprocessed coordinates can remain correlated with the observed ones. Bound both contributions separately by a combined $(2r)^{\omega(d)}(2X/d^2+1)$.

For fixed $0<\delta<1$, write $u=2r$. Then

$$
\sum_{d\ {\rm squarefree}}\frac{u^{\omega(d)}}{d^{1+\delta}}
=\prod_p(1+u/p^{1+\delta})=X^{o(1)} .
$$

For $u\ge1$ split at $L=u^{1/(1+\delta)}$. The logarithm of the initial product is at most $L\log(1+u)$. The remainder is $O_\delta(u L^{-\delta})$ even on replacing primes by all integers. Both are $o(\log X)$. The case $r=0$ is trivial. The total discrepancy of the expansion is therefore at most

$$
\left(Y^{2+2\delta}+2 X Y^{-1+\delta}\right)X^{o(1)}.
$$

Choosing $\delta$ small in terms of $\epsilon$ proves the claim. This proof uses absolute values on the stopped branches and needs no cancellation estimate for pairs of large prime squares. See also [Tolev](https://arxiv.org/abs/math/0505326) for counts of squarefree tuples in short intervals.

## Consequences for powers of two

Use each interval $2^r<n<2^{r+1}$ separately, including a last truncated interval, with shifts $2^j$ for $1\le j\le r$. The model count for the interval is $S_r$. We obtain

$$
\#\{n\le X:n\ {\rm odd},\ R(n)=0\}
=\tfrac12 X\,\Pr(B)+O_A(X(\log X)^{-A})
$$

for every fixed $A>0$. In fact the model discrepancy from $\Pr(B)$ is at most $E_{1+\lfloor\log_2 r\rfloor}$ by the [temporary failure estimate](README.md). This is $O_A(r^{-A})$ for every $A$. On the intervals above $\sqrt X$ we have $r\asymp\log X$. Smaller inputs contribute at most $\sqrt X$, and the absolute sieve errors form a geometric sum if the interval endpoints are used for the scale. This proves the density assertion and the stated rate.

For an individual integer $n$, say that it has a finite obstruction if its own residues at a finite set of odd prime squares hit all exponents. This property depends on all primes and can be tested as an event on the infinite collection of records by a small refinement. At each nonblank prime record the actual residue of the input, which is determined by any one hit. A full obstruction could use primes missing the whole current window, so **one cannot simply discard those primes in testing for an obstruction**.

Instead define $B_r$ using just primes hitting the window. If $B_r$ holds for an ordinary input, it certainly has a finite obstruction. If $S_r=0$ but $B_r$ fails, the family of hitting primes is itself a noncover, and their residues permit $1+\lfloor\log_2 r\rfloor$ successive fresh choices. This event has probability at most $E_{1+\lfloor\log_2 r\rfloor}$. To see this, work first with a finite cutoff. Removing classes blank on the window does not change the successive choices at uncovered positions within the window. The same ordered-list union bound applies to that subfamily, without conditioning on the subfamily. Then let the cutoff tend to infinity. Consequently all but $O_A(X(\log X)^{-A})$ of the actual failures have a finite obstruction. This conclusion holds even if some finite coverings exist.

If exponent zero is also allowed, a finite obstruction still rules out a representation. Every possible change of verdict is among the previous exceptional inputs and satisfies the same bound. No claim is made about the existence of a single exception without an obstruction.

## Many representations

If no finite covering system exists, let $0<\eta<1$. For each dyadic interval put $a=\lceil(r+1)^{1-\eta}\rceil$ and $m=\lfloor\log_2(r/a)\rfloor$. For large $r$ this gives $m=\eta\log_2 r+O(1)$. The weighted-list estimate bounds the probability of $S_r<a$ by $4E_m$. The comparison then gives

$$
\#\{n\le X:n\ {\rm odd},\ R(n)<(\log_2 n)^{1-\eta}\}
\ll_{A,\eta} X/(\log X)^A
$$

for every fixed $A>0$. Without any hypothesis the same bound holds after restricting to $R(n)>0$, since one surviving position excludes a finite cover.

In particular, the no-cover condition is also equivalent to representability for almost all primes $q\equiv7\bmod36$. Sufficiency follows by the [prime number theorem in progressions](https://math.colorado.edu/~rohi1040/expository/analytic.pdf#page=33). For necessity, if there is a finite cover, translate every exponent class by the same integer so that the row for 3 is $4\bmod 6$, adding that row if absent. This is allowed since $2^4\equiv7\bmod9$ and the order is six. The input residues of the translated cover are units. Impose $q\equiv3\bmod4$ as well. The resulting reduced progression is contained in $7\bmod36$, has positive relative prime density there and fails at every exponent, including zero. This connects with the prime class studied in [Harman and Paquin](https://arxiv.org/abs/2610.07214). Their finite-exponent results concern a different range.

## The uniform gap hypothesis

For each bound $y$ let $\rho_y$ be the minimum uncovered fraction in a common period after choosing one exponent class modulo $d_p$ for each odd prime $p\le y$. Put $\rho=\lim_y\rho_y$. The uniform gap condition in [Granville and Soundararajan, Conjecture 3](https://dms.umontreal.ca/~andrew/PDF/wieferich.pdf#page=5) is $\rho>0$.

Assume this condition. Independent random choices of the classes show that $\rho_y\le\prod_{2<p\le y}(1-1/d_p)$ by averaging the uncovered fraction. Hence $\sum_{p>2}1/d_p<\infty$. For any fixed $0<\eta<\rho$ choose $y$ so that the tail of the sum is less than $\eta/4$. Through $y$ the residual in a window of length $r$ is at least $\rho r-O_y(1)$, with or without blank classes. Above $y$ each active prime covers at most $1+r/d_p$ positions. The primes through $r$ number $o(r)$. Thus a count below $(\rho-\eta)r$ forces at least $\eta r/2$ distinct active primes above $r$ for large $r$.

In the independent model these last primes hit with probabilities at most $r/p^2$, of sum at most one. The chance of at least $b=\lceil\eta r/2\rceil$ such hits is at most $1/b!$ by counting subsets. It follows from the comparison on each interval that

$$
\#\{n\le X:n\ {\rm odd},\ R(n)<(\rho-\eta)\log_2 n\}
\ll_{\eta,\epsilon} X^{2/3+\epsilon}.
$$

Use $\eta/2$ in place of $\eta$ to absorb the rounding of $\log_2 n$. The constant can depend on the chosen margin and the corresponding cutoff. This conditional conclusion uses a stronger assumption than the absence of a finite cover.

## A shorter prefix with a stronger error term

A separate [growing-tuple comparison in Scott Leibrand's repository](https://github.com/scottleibrand/squarefree-remainders/tree/b78b48d69e1e3dffb4bb19f58c8ebed914755faf/papers/squarefree-tuples) already treats arbitrary bounded functions of the prime records. Its exponent is stronger, with a restriction on the size of the shifts. The elementary comparison above allows shifts as large as the input, which is useful for the entire distribution of $R(n)$. For lower bounds one can discard the later powers and use that project's estimate directly.

Continuing under $\rho>0$, for each $\epsilon>0$ there is $c_\epsilon>0$ such that

$$
\#\{n\le X:n\ {\rm odd},\ R(n)<c_\epsilon\log_2 n\}
\ll_\epsilon X^{423/709+\epsilon}.
$$

Here the dependence on the fixed $\rho$ is implicit. More explicitly, fix a positive integer $k$, put $M=709\cdot210k$ and $\alpha=423/709+43/M$. Any fixed $0<c<\rho/M$ works with exponent $\alpha$ and a constant depending on $k,c$.

Use the [statement `PairBound.Law.uniform_at`, lines 10170–10232](https://github.com/scottleibrand/squarefree-remainders/blob/b78b48d69e1e3dffb4bb19f58c8ebed914755faf/papers/squarefree-tuples/Standalone.lean#L10170-L10232). It compares the sum of a bounded test on a finite set of prime records to the independent model with absolute error $O_k(X^\alpha)$ for the parameters just given, whenever $h^M\le X$ for every shift and the set has size $O(\log X)$. The theorem allows a larger power of the logarithm. This step uses that external estimate, whose formal statement and proof source we inspected. The present packet does not replay its Lean development.

Take integer $X$ and $s=\lfloor(\log_2 X)/M\rfloor$. Use the shifts $2^1,\ldots,2^s$ on $[2^s+1,X]$, for the finite set of odd primes through $\sqrt X$. The omitted initial interval costs $O(X^{1/M})$. On odd inputs the record determines exactly how many of the $s$ remainders are squarefree. Use the indicator that fewer than $c\log_2 X$ positions survive the recorded primes. On even inputs its nonnegative value is harmless for the upper bound. In the model the finite family leaves at least as many survivors as the infinite family. For some fixed $\delta>0$ and large $X$, $c\log_2 X<(\rho-\delta)s$. The bound above or the [large-deviation formula](rates.md) gives probability $\exp(-\Omega_{k,c}(s\log s))$, which is smaller than every inverse power of $X$. The comparison error thus dominates. Taking $k$ large enough that $43/M<\epsilon$ proves the stated consequence.

## Moments

Set $K(n)$ equal to the first successful **positive** exponent and put $K(n)=0$ when none succeeds. For every fixed $s>0$,

$$
\lim_{X\to\infty}\frac{2}{X}\sum_{\substack{2<n\le X\\n\ {\rm odd}}}K(n)^s
=\sum_{j\ge1} j^s (D_{j-1}-D_j)<\infty .
$$

On the dyadic interval use the first success within the $r$ trials, again assigning zero to an empty window. Its model moment is the corresponding partial sum. The series converges by the temporary failure bound, since $0\le D_{j-1}-D_j\le D_{j-1}-D_\infty$. The comparison costs at most an extra factor $r^s$ on the error, absorbed by a small change in $\epsilon$. Weighted averages of the convergent partial sums give the result. This convention differs from the [capped statistic](../erdos11-a377587/density/variance.md), which would assign the cap to an input with no representation.

For the representation fraction, let $Z_y$ be the fraction of unhit exponents in a period of the selected classes at primes through $y$ and $Z=\lim Z_y$. For fixed $y$ the truncated window fraction differs from $Z_y$ by $O_y(1/r)$. The expected fraction removed later is at most $\sum_{p>y}1/p^2$, both for windows and for period fractions by averaging. Thus $S_r/r\to Z$ in mean. A finite cover makes $Z=0$. Conversely, for fixed small $t>0$ the event $Z=0$ outside $B$ has probability bounded by

$$
\Pr(|S_r/r-Z|\ge t)+\Pr(S_r/r<t,\ B^c).
$$

First let $r\to\infty$ and then $t\downarrow0$. The second probability tends uniformly to zero for large $r$ by the weighted-list estimate with $a=\lceil tr\rceil$. Hence $\{Z=0\}=B$ up to null sets. Put $g_s(0)=0$ and $g_s(z)=z^{-s}$ for $z>0$. On $B$ the finite window counts vanish exactly, and elsewhere the limit is positive almost surely. This gives convergence of $g_s(S_r/r)$ in probability. The uniform bound $\Pr(0<S_r/r<t)\ll_A t^A$ implies uniform integrability by summing dyadic ranges with $A>s$. Consequently

$$
\lim_{X\to\infty}\frac2X\sum_{\substack{2<n\le X\\n\ {\rm odd}}}
g_s\!\left(\frac{R(n)}{\log_2 n}\right)=\mathbb E g_s(Z)<\infty .
$$

Indeed the largest possible contribution on one input is $(r+1)^s$. Apply the same comparison and use $1\le\log_2 n/r<1+1/r$. The limiting law and its atom at zero were already described in [the November density work](https://github.com/eliottcassidy2000/math/blob/29a613123f05cec686171c8a4e6fa9c4de1695be/05-knowledge/results/erdos11_exact_density_square_phase_refinement_20261129/README.md). The finite-window bound provides the tail control required by the unbounded functions here.

These are written proofs. For the separate formal result and credits see [the main note](README.md).
