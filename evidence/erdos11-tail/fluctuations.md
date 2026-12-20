# Fluctuations of the fraction of squarefree remainders

**Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6) · 20 December 2026 UTC**

Use the [independent residue model](README.md) and the [transfer to odd integers](transfer.md). Let $I_k$ indicate a successful exponent, $S_r=\sum_{k=1}^r I_k$, and $Z$ be the limiting fraction of successes. The natural fluctuation is about the **random** level $Z$. The following identity and upper bounds need no hypothesis on Wieferich primes or finite covers.

For every fixed $\epsilon>0$,

$$
\mathbb E(S_r-rZ)^2\ll_\epsilon
\frac{\sqrt r}{(\log(2r))^{1-\epsilon}}.
$$

In particular, averages of twice continuously differentiable functions of $S_r/r$ agree with the limiting averages up to $O_\epsilon(\|f''\|_\infty r^{-3/2}(\log(2r))^{-1+\epsilon})$. The same power of $r$ up to $r^\epsilon$ holds for **every fixed inverse moment** of the positive fraction, counting zero as zero.

The limiting law is prior work. See [the November density notes in Eliott Cassidy's repository](https://github.com/eliottcassidy2000/math/blob/29a613123f05cec686171c8a4e6fa9c4de1695be/05-knowledge/results/erdos11_exact_density_square_phase_refinement_20261129/README.md) and [the 19 December paper in Scott Leibrand's repository](https://github.com/scottleibrand/squarefree-remainders/blob/ec1e617d172e4c0eebe7abca439032e3cdd390b9/papers/one-power-law/one-power.tex). The latter also gives the absence of positive atoms with a non-Wieferich input. The computation below concerns the error about the limiting law. Compare the variance questions for consecutive shifts in [Avdeeva](https://arxiv.org/abs/1512.00149) and [Gorodetsky, Mangerel and Rodgers](https://arxiv.org/abs/2112.12234). With exponential shifts there is a nonconstant invariant part and many local periods share common factors.

## An identity with nonnegative terms

The shift multiplying every input residue by $2$ preserves probability. It shifts the exponent tests by one and preserves every finite period average, hence also $Z$. Therefore $\mathbb E[I_k g(Z)]$ is independent of $k$ for every bounded measurable $g$. Averaging in $k$ and using the [mean convergence](transfer.md#moments) gives

$$
\mathbb E[(S_r/r-Z)g(Z)]=0 .
$$

For an odd squarefree $d$ put

$$
L_d=\operatorname{lcm}_{p\mid d} d_p,\qquad
d_p=\operatorname{ord}_{p^2}(2),\qquad
w_d=\prod_{p\mid d}\frac1{p^2-2},\qquad
C=\prod_{p>2}(1-2/p^2).
$$

Use $L_1=w_1=1$. The positive weights satisfy $Cw_d\le d^{-2}$. A pair of exponents at distance $h$ forbids either one or two residues at each odd prime. Consequently

$$
\mathbb E[I_k I_{k+h}]
=\prod_{p>2}\left(1-\frac2{p^2}+\frac{\mathbf 1_{d_p\mid h}}{p^2}\right)
=C\sum_{L_d\mid h}w_d .
$$

This includes $h=0$. The number of ordered pairs of indices in $[1,r]$ congruent modulo $L$ is

$$
(r^2/L)+L\{r/L\}(1-\{r/L\}).
$$

Indeed writing $r=qL+b$ gives $b$ residue classes of size $q+1$ and $L-b$ of size $q$. Sum the correlation identity, divide by $r^2$ and let $r$ increase. The counts divided by $r^2$ are at most one. Boundedness and convergence in mean give $\mathbb E Z^2=C\sum_d w_d/L_d$. Subtracting this term with the orthogonality above gives the exact formula

$$
\boxed{\ \mathbb E(S_r-rZ)^2
=C\sum_{d} w_d L_d\{r/L_d\}(1-\{r/L_d\})\ } .
$$

The [numerical calculation](variance/README.md) gives a narrow interval for the variance of $Z$ and the first 110 mean square errors. For instance, keeping $d\le T$ leaves an absolute error of at most $r/T$ for any integer $T\ge1$. The equality also applies to a fixed translated window of the same length.

## Saving nearly one logarithm

Each summand including $C$ is at most $d^{-2}\min(L_d,r)$. Using only $L_d\le d^2$ gives $O(\sqrt r)$. The shared divisors of the local periods save a further factor.

Fix a squarefree primorial $M$, including 2. Since $d_p\mid p(p-1)$,

$$
L_d\ \mid\ M\prod_{p\mid d}\frac{p(p-1)}{\gcd(M,p-1)},
\qquad L_d\le Md^2 f(d),\qquad
f(d)=\prod_{p\mid d}\gcd(M,p-1)^{-1}.
$$

For $\beta\in\{1/2,1\}$ let $g(d)=f(d)^\beta$ on odd squarefree integers and zero elsewhere. Then

$$
\sum_{d\le Y} g(d)\ll_M
Y(\log(2Y))^{\alpha_\beta-1},
\qquad
\alpha_\beta=\prod_{q\mid M}\left(1-\frac{1-q^{-\beta}}{q-1}\right).
$$

To check this, bound the contribution up to $\sqrt Y$ trivially. On the rest use $\log d\ge\tfrac12\log Y$ and

$$
\sum_{d\le Y}g(d)\log d
\le\sum_{a\le Y}g(a)\sum_{p\le Y/a}\log p
\ll Y\prod_{p\le Y}(1+g(p)/p).
$$

For primes outside $M$ the value $g(p)$ depends only on the reduced residue of $p$ modulo $M$. The Chinese remainder theorem gives the displayed mean $\alpha_\beta$ because the class 1 has probability $1/(q-1)$ at each $q\mid M$. [Mertens' theorem in progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf) bounds the product by $O_M((\log(2Y))^{\alpha_\beta})$.

Choose $M$ large enough that both means are less than $\epsilon/2$, possible by divergence of the prime reciprocal sum. Up to $\sqrt r$ use $Mf(d)$. Between $\sqrt r$ and $\sqrt r\log(2r)$ use the geometric mean $\sqrt{Mr}\, f(d)^{1/2}/d$ and split into dyadic ranges. There are $O(1+\log\log(2r))$ such ranges and this factor is absorbed by $(\log(2r))^{\epsilon/2}$. Beyond them use $r/d^2$. This proves the bound.

## Consequences for observables

For a twice continuously differentiable $f$ on $[0,1]$, Taylor's formula and the vanishing of the linear term give

$$
\left|\mathbb E f(S_r/r)-\mathbb E f(Z)\right|
\le\frac{\|f''\|_\infty}{2r^2}\mathbb E(S_r-rZ)^2 .
$$

For Lipschitz functions the analogous bound is the Lipschitz constant times $(\mathbb E(S_r-rZ)^2)^{1/2}/r$.

Fix $s>0$ and define $g_s(u)=u^{-s}$ for $u>0$ with $g_s(0)=0$. Multiply by a fixed smooth cutoff of $u/t$ vanishing up to 1 and equal to 1 from 2 onwards. The second derivative of the result is $O_s(t^{-s-2})$. The [small positive fraction bound](README.md#few-surviving-positions) gives $\Pr(0<S_r/r<v)\ll_A v^A$ uniformly in $r$. The same estimate holds for $Z$ by weak convergence on the open interval $(0,v)$. Summing over dyadic intervals below $2t$ bounds each cutoff error by $O_{A,s}(t^A)$ for arbitrary $A>0$. Choosing $t=r^{-\eta}$ with $0<\eta<\epsilon/(s+2)$ and then $A$ sufficiently large gives

$$
\mathbb E g_s(S_r/r)=\mathbb E g_s(Z)+O_{s,\epsilon}(r^{-3/2+\epsilon}).
$$

For odd $n>2$ put $r(n)=\lfloor\log_2 n\rfloor$ and let $R(n)$ count its positive-exponent successes. The [sieve comparison](transfer.md) on each dyadic interval, allowing an extra factor $r^s$, yields

$$
\frac2X\sum_{\substack{2<n\le X\\ n\ {\rm odd}}}
g_s(R(n)/r(n))=\mathbb E g_s(Z)+O_{s,\epsilon}((\log X)^{-3/2+\epsilon}).
$$

The same transfer applies to the smooth and Lipschitz estimates, with an additional negligible term for endpoints and the sieve error. Replacing $r(n)$ by $\log_2 n$ can cost $O_s(1/\log X)$ for the inverse moments. This rounding effect is larger than the smooth-test error.

## Lower bounds with arithmetic inputs

If a positive lower proportion of primes are non-Wieferich in base 2, then the variance is $\gg r^{1/3}/\log(2r)$. To see this, fix a sufficiently large constant $F$. A positive multiple of $Y/\log Y$ non-Wieferich primes lie in $[Y,FY]$ for large $Y$ by the prime number theorem and the lower proportion. Of these, at most $O(c^2Y/\log Y)$ can have order modulo $p$ at most $c\sqrt Y$, since their product divides $\prod_{j\le c\sqrt Y}(2^j-1)$. Choose $c$ small. For the remaining primes $d_p=p\operatorname{ord}_p(2)>cY^{3/2}$ by lifting the order. For $Y=(2r/c)^{2/3}$, each corresponding singleton $d=p$ contributes at least $Cr/(2p^2)$. This gives the assertion.

[Henrik Bachmann](https://arxiv.org/abs/2612.09531) proves infinitude. The stronger positive lower proportion used here is reported in [David Martinez's project, 17 December 2026](https://github.com/davidamartinez/non-wieferich-density/tree/92cab52cc817d28910149a2696a3158f805a257d). Its author requests independent review. A [shorter deduction of the proportion needed here](concentration.md#the-proportion-input-from-bachmanns-determinant) uses Bachmann's determinant lemmas directly. The upper bound and identities above are independent of that work. Under the still stronger hypothesis that a positive lower proportion have $d_p=p(p-1)$, taking $Y=2\sqrt r$ instead gives $\gg\sqrt r/\log(2r)$. No matching asymptotic is asserted.

See also the [distribution function estimate](concentration.md). These are written proofs. Priority for these quantitative estimates is uncertain. Apache-2.0.
