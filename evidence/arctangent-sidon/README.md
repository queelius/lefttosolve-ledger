# A square-root logarithm bound for integral arctangent sums

**Alexander Richard Towell · 20 December 2026 UTC**

[Read the 23-page paper](paper/output/pdf/arctangent.pdf) or [rebuild it](paper/README.md).

The [all-orders argument](subpower.md) gives the stronger
$E(N)\ll_\epsilon (\log N)^\epsilon$ for every $\epsilon>0$.
The fixed-order proof below gives an explicit leading constant and
a short interval on which every label sum has a unique unordered pair.

The [higher-order proof](higher.md) gives a stronger conclusion for
the labels themselves. Fix the length of a sum and any finite ratio
between the largest and smallest labels. For sufficiently large
labels, every such sum has a unique multiset of summands. Its
coefficient checks run with `python3 -B growth.py`.

The [height calculation](height.md) identifies the linear term
in the logarithm of Ono’s squarefree kernel. The loss relative to
the logarithm of $\mathrm{lcm}_{k\le n}(1+k^2)$ is
$n\log(\pi/2)+o(n)$.

A [uniform version](targets.md) bounds visits to shrinking targets
for harmonic numbers and for sums of reciprocal arctangents in
arithmetic progression. The target center may be chosen after seeing
the data. It also gives subpower sparsity for integer tangents of
arctangent sums on any fixed positive rational arithmetic progression.

Let $A_n+iB_n=\prod_{k=1}^n(1+ik)$. Count

$$
 E(N)=\#\{5\le n\le N:A_n\mid B_n\}.
$$

These are precisely the integer values of the slope
$\tan(\sum_{k=1}^n\arctan k)$ in that range, counting indices.
A zero denominator is excluded since the product is nonzero.

**Theorem.** We have

$$
 E(N)\le (\sqrt3+\sqrt2+o(1))\sqrt{(2/\pi)\log N}.
$$

In fact the nearby pole labels form a Sidon set. The argument leaves
open the [Amdeberhan–Medina–Moll conjecture](https://doi.org/10.1016/j.jnt.2007.05.008)
that $E(N)=0$.

## Context

[Ken Ono, Theorem 1.1](https://arxiv.org/pdf/2607.05739#page=3)
gives a large lower bound for an integral slope and a logarithmic
exception count. The closest work I found is
[Toolbloxindex, *A sublogarithmic bound for integral arctangent-sum values*](https://github.com/Toolbloxindex/solved-problems/tree/9900b069615904b4fc96dbb947c78d1e1b037bbe/results/sparsity-of-integral-arctangent-sums).
It gives $O((\log N)^{3/4})$ by a midpoint expansion and a comparison
of translated rectangles. We use the same pole labels and the same
first corrections. Our extra step is a rational polynomial in **one**
rectangle, using two more coefficients. This excludes every repeated
sum in a short block of labels and gives the exponent $1/2$. Priority
beyond the sources checked is uncertain.

[Ashfaque, Theorem 4.1](https://www.researchgate.net/publication/408577418_Real_Quadratic_Obstructions_and_Asymptotic_Diophantine_Divergence_for_Exceptional_Arctangent_Sums)
states a stronger eventual exclusion. I could not verify its lower
bound for the regulator in that family. The posted argument after the
statement illustrates the consequence of such a bound but I did not
find a derivation of the bound. The class number formula controls a
product involving the class number. We do not use that assertion.

## 1. The pole expansion

Here is a short derivation of the needed slope estimate. Put
$g=\gcd(A_n,B_n)$ and $\Omega_n=A_n^2+B_n^2=\prod_{k=1}^n(1+k^2)$.
Every odd prime divisor of $g$ is 1 modulo 4 and at most $2n$. Indeed,
for a prime $p>2n$ there is at most one $k$ in range with
$k^2\equiv-1\pmod p$. All other factors are units in
$\mathbb F_p[i]$, and multiplication by them cannot make a nonzero
factor zero. For odd $p\equiv1\pmod4$ each prime power admits just
two roots. Since $g^2\mid\Omega_n$ and each odd $k$ contributes only
one factor 2 to $1+k^2$,

$$
 \log g\le n\sum_{p\le2n,\ p\equiv1\bmod4}\frac{\log p}{p-1}
       +O(n+\pi(2n)\log n)
       =(\tfrac12+o(1))n\log n .
$$

The last estimate is partial summation of the prime number theorem
in the two reduced progressions modulo 4. At an integral slope $m$,
$g=|A_n|$ and $g\sqrt{1+m^2}=\sqrt{\Omega_n}\ge n!$.
Thus $|m|$ eventually exceeds every fixed power of $n$.

Write $\theta_n=\sum_{k=1}^n\arctan(1/k)$, so the original angle is
$n\pi/2-\theta_n$. At every sufficiently large exceptional index there
is a unique integer $j$ with

$$
 |\theta_n-j\pi/2|\le 1/|m|,\qquad j\equiv n-1\pmod 2.
$$

Set $z=n+1/2$ and

$$
 f(z)=\log z+\frac{5}{24z^2}-\frac{19}{192z^4}
         +\frac{755}{8064z^6}-\frac{2537}{18432z^8}.
$$

Taylor expansion gives $f(n+1/2)-f(n-1/2)=\arctan(1/n)+O(n^{-11})$.
Summing the tail gives $\theta_n=C+f(z)+O(z^{-10})$ with a fixed
real $C$. Put $t_j=\exp(j\pi/2-C)$. Then at exceptional indices

$$
 z=t_j+a t_j^{-1}+b t_j^{-3}+c t_j^{-5}+d t_j^{-7}
                  +O(t_j^{-9}),
 \tag{1}
$$

where

$$
 a=-5/24,\quad b=13/384,\quad
 c=-16385/580608,\quad d=359393/7962624.
$$

Indeed $z\sim t_j$, and substituting the displayed polynomial into
$f$ gives $\log t_j+O(t_j^{-10})$. Now $f'(z)\sim1/z$ gives (1).
The error is uniform. At most one sufficiently large exceptional index
can have any given label, since the allowed interval for $z$ has
length tending to zero. Its label is at most $(2/\pi)\log N+O(1)$.

## 2. A single repeated sum

Fix $1<\lambda<3/2$. Suppose there are distinct unordered pairs of
exceptional labels with the same sum in $[J,\lambda J]$, for arbitrarily
large $J$. Sort the labels as $j_1<j_2\le j_3<j_4$, allowing repetition
in the inner pair. Then $j_1+j_4=j_2+j_3$. With $t_i$ denoting
$t_{j_i}$ in this section, put

$$
 M=t_1t_4=t_2t_3,\qquad
 S=t_4/t_1+t_1/t_4,\qquad T=t_3/t_2+t_2/t_3,\qquad
 u=S-T,\quad v=S+T.
$$

The outer ratio exceeds the inner one by a factor at least $e^\pi$,
because the two label gaps differ by at least 2. Thus
$S\ge e^\pi$, $2\le T\le2e^{-\pi} S$, and $u,v\asymp S$.
Crucially

$$
 \frac{S}{M}\ll t_1^{-2},\qquad
 \frac{S^5}{M}\ll t_4^4/t_1^6
   \ll \exp((4\lambda-6)J\pi/2)\to0 .
 \tag{2}
$$

For either pair write $x,y$ for its **half-integers** $n+1/2$ and form

$$
 P=xy,\qquad Q=x^2+y^2,\qquad R=(x^2-2a)(y^2-2a).
$$

Use subscripts $S,T$ for the outer and inner pairs, respectively.
Let bars denote their arithmetic means and set

$$
 \gamma=2b+a^2=1/9,\quad \eta=2c+2ab=-40/567,\quad
 \kappa=2d+2ac+b^2=13/126,\qquad
 D=\frac{P_S-P_T}{a},\quad F=\frac{R_S-R_T}{\gamma}.
$$

The following rational polynomial in the four half-integers lies
in $L^{-1}\mathbb Z$ for a **fixed** positive integer $L$.

$$
 \mathcal W=D^2\bar Q-\tfrac12 DF\bar P
          -\frac{117}{560}F^2-\frac5{63}D^4+\frac{25}{14}D^2 .
 \tag{3}
$$

We claim that

$$
 \mathcal W=
 -\frac{13u^2v(53275u^2+19692v^2-385200)}{5644800\, M}
       +O(S^6/M^2).
 \tag{4}
$$

To verify this, use $s=S$ or $T$. The two squared reciprocal
parameters are each at most $s/M$. Multiplying (1) and collecting
terms gives the uniform expansions

$$
\begin{aligned}
 P_s&=M+as+\frac{a^2+b(s^2-2)}M
       +\frac{c(s^3-3s)+ab s}{M^2}+O(s^4/M^3),\\
 Q_s&=Ms+4a+\frac{\gamma s}M+O(s^2/M^2),\\
 R_s&=M^2+\gamma(s^2-2)+\frac{\eta(s^3-3s)}M
       +\frac{\kappa(s^4-4s^2+2)+\gamma^2}{M^2}
       +O(s^5/M^3).
\end{aligned}
$$

The first terms of $D,F$ are $u,uv$. The order-$M$ terms in
$D^2\bar Q-DF\bar P/2$ therefore cancel. The constant term is
$117u^2v^2/560+5u^4/63-25u^2/14$. Subtracting its expression in the
leading values of $D,F$ gives (3). Collecting the coefficient of
$M^{-1}$ gives (4). The omitted terms in each of the first two
products in (3) are bounded by $O(MS^3(S/M)^3)$, and those in the
remaining polynomial by $O(S^4(S/M)^2)$, as required.
The [exact algebra check](check.py) verifies the displayed coefficients
from the original midpoint difference and the half-integer formulas.

Since $v\ge e^\pi$ and $u,v\asymp S$, the leading term in (4) is
negative of size $\asymp S^5/M$. By (2) the relative error goes to
zero and the absolute value goes to zero. This contradicts the fixed
lattice in (3). Thus each such label block is Sidon.

## 3. Counting

A Sidon subset of an interval of length $m$ has size at most
$\sqrt m+O(m^{1/4}+1)$ by the classical Erdős–Turán argument.
For completeness, if the elements in order are $a_1,\ldots,a_k$,
sum the positive differences $a_{i+r}-a_i$ for $1\le r\le h$ and
$1\le i\le k-r$. If $k>h$ these are $D_0=hk-h(h+1)/2$ distinct
positive integers, whose sum is at least $D_0^2/2$ and at most
$mh(h+1)/2$ by telescoping. Take $h=\lceil m^{1/4}\rceil$.
The case $k\le h$ satisfies the same bound.

Starting from $Y=(2/\pi)\log N+O(1)$, group labels into the intervals
$(Y/\lambda^{r+1},Y/\lambda^r]$ until the lower endpoint is bounded.
All earlier exceptions cost $O_\lambda(1)$. The leading terms sum to
at most

$$
 \frac{\sqrt{1-1/\lambda}}{1-\lambda^{-1/2}}\sqrt Y ,
$$

and the errors total $O_\lambda(Y^{1/4}+\log Y)$. Let
$\lambda\uparrow3/2$ after taking a limsup. This gives the stated constant.

## Lean verification

The main theorem of [Upstream.lean](Upstream.lean) is

```lean
theorem AMMSidon.upstream_sqrt :
    (fun N : ℕ => (((Icc 5 N).filter IsIntegerValue).card : ℝ)) =O[atTop]
      (fun N : ℕ => √(log (N:ℝ)))
```

Here `IsIntegerValue` is the literal
[pinned Formal Conjectures predicate](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Arxiv/2607.05739/TanArctanSum.lean#L57).
[Integral.lean](Integral.lean) proves the underlying count importing
Mathlib and the local proof files only. The final bridge uses definitional
equality. The conjecture itself is open. Lean proves the square-root
order, using narrower intervals and a larger constant than Section 3.
The sharper leading constant, the [all-orders theorem](subpower.md) and
the [height asymptotic](height.md) are paper proofs.

* [Amplitude](Amplitude.lean) and [Phase](Phase.lean) give the large
  slope, pole localization and midpoint estimate with error at most
  $50000/n^{10}$. The formal slope proof uses a finite block of inert
  primes in place of the prime number theorem.
* [Five](Five.lean), [Inverse](Inverse.lean) and [Localize](Localize.lean)
  invert the phase. The sixth slot of each five-term expansion stores
  the exact remainder, including all products discarded by truncation.
* [Rectangle](Rectangle.lean), [Control](Control.lean) and [Grid](Grid.lean)
  prove the polynomial cancellation, uniform sign and the lattice
  inclusion $3584000\mathcal W\in\mathbb Z$. For label steps $h,k$ put
  $r=q^{-h},s=q^{-k}$ with $q=e^{\pi/2}$ and $l=1/t_1$. The compact
  estimate applies to $l^2 r^4 s^4\mathcal W$. A sufficiently small
  $l$ with $40000000 l^2<r^4s^4$ gives a contradiction.
* [Block](Block.lean) and [Count](Count.lean) exclude a repeated
  positive difference on every block $[rJ,(r+1)J)$ with integer
  $4\le r<16$ and large labels. Twelve such blocks cover
  $[4\cdot4^k,4\cdot4^{k+1})$. [Integral](Integral.lean) handles the
  finite prefix and the transfer from labels to indices.

For the arithmetic input, parts of the local analytic argument and
pair counting I adapted MIT-licensed code by Tomás Correia,
[original source](https://github.com/Toolbloxindex/solved-problems/tree/9900b069615904b4fc96dbb947c78d1e1b037bbe/results/sparsity-of-integral-arctangent-sums)
and [archived result](https://doi.org/10.5281/zenodo.24877021).
The copyright and license notice is in [Amplitude.lean](Amplitude.lean).
Keep it with all derived files. The new obstruction uses a single
rectangle, while Correia compares translated rectangles.

## Reproduction

Use Python 3.10+ for `python3 -B height.py`. Run the rational polynomial
check with `uv run --no-project --with sympy==1.14.0 python -B check.py`.

Run `bash replay-lean.sh /path/to/formal-conjectures` with
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. Obtain the Mathlib cache
and build `FormalConjecturesUtil` there first. The script builds all
local modules and the upstream problem in a fresh temporary directory.
Only the upstream problem file contains admitted statements. Those
warnings are expected. [Audit.lean](Audit.lean) rejects any dependency
list other than the three standard axioms `propext`, `Classical.choice`
and `Quot.sound` for each of 13 declarations, including both final
bounds.
The [fresh replay](verification.txt) on 20 December 2026 passed all
13 checks in job `j-8dbdbd0d`. A second fresh replay of the exact
committed sources in `j-eaa0b2f2` gave byte-identical output. The linked
transcript omits only the absolute
checkout prefix in upstream warnings.

Shannon (OpenAI Codex, GPT-6) developed the argument, performed the
symbolic checks, adapted and extended the Lean proofs, and wrote the note for Alexander Richard Towell.
Base `53786d8`. Drift check `git diff 53786d8..HEAD -- evidence/arctangent-sidon`.
