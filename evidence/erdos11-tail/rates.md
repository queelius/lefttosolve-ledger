# A covering constant for long waits

**Alexander Richard Towell · 20 December 2026 UTC**

How fast does the probability of a long wait decay if we include possible permanent obstructions? We obtain a leading coefficient without assuming a positive gap. We also give a three-term estimate under an explicit extra condition on orders. The [temporary-wait theorem](README.md) remains informative when the leading coefficient here is zero.

## The quantities

Use the independent prime-square model in the [main note](README.md). Write $d_p=\operatorname{ord}_{p^2}(2)$ for odd primes $p$. Let $\rho$ be the infimum of the fraction left uncovered in a period by finitely many exponent classes, at most one modulo $d_p$ per prime. This is the uniform gap parameter from [Granville and Soundararajan, Conjecture 3](https://dms.umontreal.ca/~andrew/PDF/wieferich.pdf#page=5). A blank is permitted. Every prescribed class is realized by a single input residue modulo $p^2$.

Fix $0\le\lambda\le1$. For $r$ positive exponents let

* $P_r(\lambda)=\Pr(S_r\le\lfloor\lambda r\rfloor)$ where $S_r$ counts the exponents that escape all prime squares.
* $J_r(\lambda)$ be the fewest distinct primes needed to leave at most $\lfloor\lambda r\rfloor$ positions uncovered in that window.
* $M_r(\lambda)$ be the smallest product of the squares of distinct primes realizing that goal, minimizing the product independently of $J_r$.

Translations of the window give the same quantities. For $\lambda=0$ the probability is $D_r$. These are densities obtained by taking the input range to infinity **first** at each fixed $r$.

## Results

With natural logarithms and $u=(\rho-\lambda)_+$, unconditionally

$$
\boxed{\lim_{r\to\infty}\frac{\log(1/P_r(\lambda))}{r\log r}
=\lim_{r\to\infty}\frac{J_r(\lambda)}r
=\lim_{r\to\infty}\frac{\log M_r(\lambda)}{2r\log r}=u.}
$$

In particular the statement $D_r\le\exp(-c r\log r)$ for some $c>0$ and all sufficiently large $r$ is equivalent to the uniform gap conjecture. No positive value for $\rho$ is asserted here. The Chinese remainder theorem supplies an odd input in $(2^r,2^r+2M_r(0)]$, with no successful exponent through $r$. Hence [A377587](https://oeis.org/A377587) satisfies $\limsup\log a(r)/(r\log r)\le 2\rho$. A bound on the least modulus does not give the same lower bound on the least input.

For the finer estimates assume

$$
\tag{T}
\sum_{d_p>t}\frac1{d_p}=o((\log t)^{-3})\qquad(t\to\infty).
$$

For $0\le\lambda<\rho$ put $m=(\rho-\lambda)r$, and write $H(x)=-x\log x-(1-x)\log(1-x)$ with $0\log0=0$. Then

$$
\begin{aligned}
J_r(\lambda)&=m+o(r/\log r),\\
\log M_r(\lambda)&=2m(\log m+\log\log m-1)+o(r),\\
\log(1/P_r(\lambda))
&=m\big(\log m+2\log\log m-1-2\log(\pi/2)\big)\\
&\quad-\rho r H(\lambda/\rho)+o(r).
\end{aligned}
$$

For $\lambda\ge\rho$, (T) implies $J_r=o(r/\log r)$ and $\log M_r,\log(1/P_r)=o(r)$. It suffices for (T) that $\sum_p(\log d_p)^3/d_p<\infty$. Finitely many base-two Wieferich primes suffice as well. We give the details below.

The coefficient from the order system replaces the density of squarefree integers in the consecutive-shift results of [Grimmett](https://www.statslab.cam.ac.uk/~grg1000/papers/USsieve.pdf) and [Jiang](https://arxiv.org/abs/2609.09221v4). In particular the symmetric-function estimate and the constant $\pi/2$ come from Jiang's method. Here different primes can give correlated classes in exponent space, and some primes can hit many positions. We separate the optimal finite covering, the cost of repeated hits and the choice of which positions to cover.

## A different scale in the exception count

[Two tests in Scott Leibrand's repository](https://github.com/scottleibrand/squarefree-remainders/tree/9245a02bbaad2736cbfffa978727ea153312f524/papers/exception-tests), posted 20 December 2026 after the initial version of this argument, concern a power saving for exceptions among ordinary inputs when exponent zero is allowed. In the notation of that work $V(L)=\tfrac12\log M_L(0)$. One criterion is the eventual lower bound $V(L)\gg L$. The scale here is $L\log L$. If $\rho=0$ the leading estimate leaves their linear-scale test undecided in general. The external Lean project has not been replayed here.

## Leading terms

If $\rho>0$, independent uniform choices of a class modulo each $d_p$ in a finite family leave an expected fraction $\prod(1-1/d_p)$. This is at least $\rho$. Thus $\sum1/d_p<\infty$.

Suppose first that $u>0$. Fix a finite initial set of primes leaving a reciprocal-order tail less than $\epsilon$. Every choice of those classes and blanks leaves at least $\rho r-O_\epsilon(1)$ positions in the window by periodicity. Each further prime hits at most $1+r/d_p$ positions. Summed over all further primes, the excess beyond one hit per active prime is at most $\epsilon r$. Since $\pi(r)=o(r)$, at least $b=\lfloor(u-2\epsilon)r\rfloor$ distinct primes larger than $r$ must hit, for large $r$ and $0<2\epsilon<u$. This proves the required lower bounds on $J_r$ and $\log M_r$ on letting $\epsilon$ decrease to zero. The hits are independent across primes with individual probabilities at most $r/p^2$, of sum at most one for $p>r$. Counting subsets of $b$ gives probability at most $1/b!$, yielding the lower bound on $\log(1/P_r)$ by Stirling's formula.

Conversely choose a fixed finite pattern leaving a fraction at most $\rho+\epsilon$. At most $(u+\epsilon)r+O_\epsilon(1)$ further positions need to be hit. Assign a new prime to each of them, using primes $\le C r\log r$ by the prime number theorem. This gives the upper estimates for $J_r$ and $\log M_r$. If $u=0$ the same construction already suffices for the probability since any one pattern has probability the reciprocal of its product of squares.

For $u>0$, among primes $p>r$ only $o(r)$ have $d_p\le r$, since their number divided by $r$ is bounded by $\sum_{p>r}1/d_p=o(1)$. Thus one may use distinct primes in $(r,C r\log r]$ with $d_p>r$. Let $h$ be the minimum number of positions still needing a hit. We have $ur-O_\epsilon(1)\le h\le (u+\epsilon)r+O_\epsilon(1)$. Permute $h$ distinct eligible primes over those $h$ positions. Each permutation imposes different residues because $d_p>r$. The disjoint union has probability at least $c_\epsilon h!/(Cr\log r)^{2h}$ including the cost of fixing the initial pattern. Let $\epsilon\downarrow0$ to conclude.

## A uniform count for the small orders

Use (T) henceforth. Take $z=\exp(c(\log r)^{1/3})$ with $c>0$ small as in the [interval lemma](intervals.md) at $A=1$. Select all odd primes with $d_p\le z$. They are finite and the logarithm of their product of squares is at most

$$
\sum_{j\le z}\log(2^j-1)=O(z^2),
$$

since the product for each exact order divides $2^j-1$. This is $r^{o(1)}$ and bounds the cost of prescribing a minimizing pattern. Write $\rho(z)$ for their minimum uncovered fraction. For $T(z)=\sum_{d_p>z}1/d_p$,

$$
\rho\le\rho(z)\le\rho+T(z),\qquad T(z)=o(1/\log r).
$$

Indeed the extra classes remove at most their summed widths. Uniformly for the small-order assignments the number $L$ remaining in the interval is at least $\rho r-O(r/z)$ by the interval lemma. For a minimizing assignment,

$$
L=\rho r+o(r/\log r).
$$

The total number of hits beyond one per active prime among the remaining primes is at most $rT(z)=o(r/\log r)$, regardless of the residues. This gives the asserted lower and upper bounds for $J_r$ by assigning any extra positions individually. For $M_r$, the product of the first $h$ odd prime squares has logarithm

$$
2h(\log h+\log\log h-1)+o(h).
$$

This follows by summing $\log p_j=\log j+\log\log j+o(1)$ for the $j$-th prime. The lower estimate uses the necessary number of distinct primes. The upper estimate can skip all selected small-order primes at cost $O(z^2\log r)=o(r)$ in this comparison, and impose their pattern at cost $O(z^2)$ on the logarithmic scale. If $u=0$ there are only $o(r/\log r)$ additional primes needed, so the claimed bounds follow from $P_r\ge1/M_r$.

## A symmetric sum with a moving exclusion

Assume $u>0$. For a set of primes $\mathcal P$ write

$$
E_h(\mathcal P)=h!\sum_{\substack{F\subseteq\mathcal P\\|F|=h}}\prod_{p\in F}p^{-2}.
$$

For $h\sim ur$ and either all odd primes or just $\mathcal P_r=\{p>r:d_p>r\}$,

$$
-\log E_h=h(\log h+2\log\log h-1-2\log(\pi/2))+o(r).
$$

Here are the details of the moving cutoff in the method of [Jiang, Lemmas 2.2–2.4](https://arxiv.org/pdf/2609.09221v4#page=5). At $s\asymp r\log r$ the full prime sums are

$$
\sum_p\frac{s^2}{s^2+p^2}\sim\frac{\pi}{2}\frac{s}{\log s},
\qquad
\sum_p\log(1+s^2/p^2)\sim\pi\frac{s}{\log s}.
$$

These follow by partial summation using the prime number theorem and the integrals of $(1+x^2)^{-1}$ and $\log(1+x^{-2})$ on the positive half-line, respectively. To justify the tails after scaling, primes below $\sqrt s$ cost $O(\sqrt s\log s)$ and the prime-counting estimate on dyadic intervals above $\sqrt s$ gives summable bounds after division by $s/\log s$. Both equivalents survive removing $p\le r$. There are $o(r)$ such primes. For the second sum split at $r/\log^2 r$. Below this point even the trivial $O(\log r)$ per term suffices, and above it the terms are $O(\log\log r)$. The remaining exclusions have $p>r$ and $d_p\le r$. Split them by order at $\sqrt r$. At most $O(\sqrt r)$ primes have $d_p\le\sqrt r$ by the finite reciprocal-order sum. The others number at most $rT(\sqrt r)=o(r/\log^3 r)$. This proves the two equivalents for both sets of primes.

Choose $s$ so that the first sum over the retained primes equals $h$. This is possible by continuity and strict monotonicity. Comparison at fixed multiples of $r\log r$ gives $s\sim(2/\pi)h\log h$. Jiang's Lemma 2.4 with parameter $s^2$ gives

$$
\log E_h=\log(h!)-2h\log s+\sum_{p\in\mathcal P}\log(1+s^2/p^2)+O(\log h).
$$

Equivalently one tilts independent Bernoulli variables to mean sum $h$. The probability of exactly $h$ is then between a constant times $1/\sqrt h$ and one. Stirling's formula and the second equivalent give the claimed expression. If $h=m+o(r/\log r)$ we may replace $h$ in the expression by $m$ with cost $o(r)$.

## Upper and lower probabilities

Write $a=\lfloor\lambda r\rfloor$. First condition on all selected small-order residues, leaving $L$ positions. If at most $a$ positions survive at the end, at least

$$
h=L-a-\lceil rT(z)\rceil
$$

positions among these $L$ admit hits by **distinct** remaining primes. To see this, assign one hitting prime to each newly covered position, then keep one position per assigned prime. The number discarded is bounded by the total excess. An injection from a specified $h$-set into the primes costs a product of inverse prime squares. Summing and enlarging the prime set gives

$$
\Pr(S_r\le a\mid\text{selected residues})\le\binom Lh E_h(\text{all odd primes}).
$$

To handle the dependence of this bound on $L$, first keep only the remaining primes in the symmetric sum. Indeed for fixed $L-h$ the ratio of successive bounds as $L$ increases by one equals $(L+1)e_{h+1}/e_h$ where $e_h=E_h/h!$. For $\{p : d_p>z\}$ this ratio is at most

$$
\frac{L+1}{h+1}\sum_{d_p>z}p^{-2}=o(1)
$$

uniformly as $h\ge ur/2$. Thus take the actual minimum $L=\rho r+o(r/\log r)$, then enlarge to all odd primes. The symmetric sum estimate applies, and $\log\binom Lh=\rho r H(\lambda/\rho)+o(r)$ by continuity, including $\lambda=0$.

For the opposite bound prescribe a minimizing small-order pattern at cost $\exp(-O(z^2))$ and now take $h=L-a$. Choose $h$ of the $L$ positions and inject them into $\mathcal P_r$. Require each assigned prime to hit its specified position. Require every other prime of $\mathcal P_r$ to miss all $L$. This last condition has conditional probability at least

$$
1-L\sum_{p>r}p^{-2}=1-O(1/\log r)
$$

by the prime-counting estimate. Each prime in $\mathcal P_r$ hits at most one position. The events for different choices of positions and injections are therefore disjoint. Other primes cannot spoil the desired inequality. This gives the lower probability

$$
\exp(-O(z^2))(1-O(1/\log r))\binom Lh E_h(\mathcal P_r)
$$

and proves the formula. The entropy term counts the choice of positions. It vanishes at an empty window.

## What (T) asks of Wieferich primes

For $t_p=\operatorname{ord}_p(2)$ we have $d_p=t_p$ at a base-two Wieferich prime, and $d_p=p t_p$ otherwise. The lifting primes automatically satisfy $\sum(\log d_p)^3/d_p<\infty$. Indeed on $[Y,2Y)$ at each exact $t_p=t\le\sqrt Y$ their number is $O(t/\log Y)$ since their product divides $2^t-1$. For larger orders use the prime-counting bound. Thus their total width is $O(1/(\sqrt Y\log Y))$ on this interval. This dyadic estimate and the following finite-prime observation also appear in [the closed-core note in Eliott Cassidy's repository](https://github.com/eliottcassidy2000/math/blob/2b75d31898fa04fc692bc596db75cfdae2e3805d/05-knowledge/results/erdos11_closed_wieferich_core_erdos_20261211.md).

In particular (T) holds if there are only finitely many Wieferich primes. Under that assumption, absence of a finite cover already implies $\rho>0$. Start with all primes through a fixed threshold above every Wieferich prime. Their minimum uncovered fraction is positive in the absence of a finite cover. At each larger lifting prime $p$ the prime factor $p$ of its order is absent from all previous periods, so the class removes at most $1/p$ of the remaining mass. Through $Y$ the residual is thus $\gg1/\log Y$ by Mertens' theorem. All later classes together remove at most $O(1/(\sqrt Y\log Y))$. Choose $Y$ sufficiently large.

The leading theorem needs none of these extra assumptions. These are written proofs. The [Lean development](Temporary.lean) treats a different bound, on failures in the absence of a permanent obstruction. Priority of the rate estimates for powers of two and of the interval comparison remains uncertain. Shannon (OpenAI Codex, GPT-6) developed the arguments and exposition for Alexander Richard Towell.
