# Counting Bobo numbers

Alexander Richard Towell · 20 December 2026 UTC

For $n\ge2$ write $m(n)$ for the least $m$ with
$\sum_{i=n}^m 1/i>1$. A **Bobo number** is a start at which
$m(n)=\lfloor ne\rfloor$. Put

$$
 d=(3-e)/2,\qquad L=1-d,\qquad x_n=\{ne\},\qquad c=(e-e^{-1})/12.
$$

The ordinary Bobo numbers have $x_n>L$. The other Bobo numbers
have $x_n<L$ and are called exceptional. Equality is impossible.
Write $T(N)$ and $A(N)$ for the total and exceptional counts through $N$.
The two sequences are [A242679](https://oeis.org/A242679) and
[A277603](https://oeis.org/A277603).

**Results.** Each exception splits one ordinary gap of eleven into four
and seven. The exceptional count has order
$(\log N/\log\log N)^{3/2}$ and contributes the leading correction
to the total count and to each gap count. We give a finite formula for
the exceptions, an exact parity recursion for the ordinary count, and
a selection algorithm for both sequences. The
[Cantrell formula](cantrell.md) for the endpoint holds through
$n=10^{10^{1{,}000{,}000}}$. Its validity at all indices remains open.
[The Lean proof](lean.md) verifies the formula through $10^{100000000}$
and two exact counts, including one above ten billion. It also
identifies the ten-billionth exceptional Bobo number exactly as
$(1017Q_{16{,}624{,}956}+1)/2$. [Two calculations](ten.md) agree on the
checksum of all 122,833,931 decimal digits.
[Counts in progressions](residues.md) distinguish genuine
biases, including a limiting fraction $19/49$ in $4\bmod7$,
from lower-order effects at equal limiting density.

## 1. The exceptional window

Use the [midpoint formulas and column reduction](../erdos314/triangular.md)
for $l\ge n\ge2$,

$$
 u=2l+1,\quad v=2n-1,\quad W=v(u-ev),\quad
 E=\sum_{i=n}^l1/i-1,\quad Z=c+2en^2 E.
$$

Then $n$ is exceptional **if and only if** there is an $l\ge n$
with $0<Z\le c$. There is at most one such $l$.

To see this, first use [the unconditional endpoint bounds](cantrell.md)
with $F_n=(ev-1)/2+c/v$. If $n$ is exceptional, take
$l=\lfloor ne\rfloor-1$. Then $W/2=v(L-x_n)>0$ and $E\le0$.
Conversely, if $W>0$ and $E\le0$, the upper endpoint test gives
$l<F_n$, so $0<W/2<c$. Hence
$0<ne-(l+1)=L-W/(2v)<L$. Also $l+1>F_n$, so the sum
through $l+1$ exceeds one. This proves exceptionality and uniqueness.

The condition $0<W/2<c$ forces $n\ge36$. For $3\le v\le69$ odd,
the least odd integer greater than $2.718v$ is
$b=2(\lfloor(2718v-1000)/2000\rfloor+1)+1$.
The 34 integer inequalities $1000vb\ge2719v^2+400$ exclude this case.
For $v\ge71$ and $0<W/2<c$ the two-column argument in
[Section 2 of the triangular proof](../erdos314/triangular.md#2-excluding-every-other-column)
gives a positive odd multiple of an even column and $Z>0$.
Conversely $0<Z\le c$ gives $E\le0$ and the same column representation
by the triangular theorem, hence $W>0$. This proves the claim.

For clarity, ordinary starts all satisfy the Bobo condition as in
[Clancy and Kifowit, Proposition 3](https://doi.org/10.4169/college.math.j.45.3.199).
Indeed $x_n>L$ puts $\lfloor ne\rfloor-1<(ev-1)/2<F_n-1/(2v^3)$
since $c>1/10$ and $v\ge3$. On the other side
$\lfloor ne\rfloor>F_n$ since $ne-F_n=(e+1)/2-c/v>1$.

## 2. An asymptotic formula with explicit oscillations

Put $Q_{-1}=Q_0=1$, $Q_{k+1}=(4k+6)Q_k+Q_{k-1}$. Define
$K=K(N)$ by $Q_K\le2N-1<Q_{K+1}$. Then
$K\sim\log N/\log\log N$. For $K>0$ set

$$
 r=\frac{2N-1}{2Q_K\sqrt K},\quad
 \delta={\bf1}_{2\mid K},\quad b=10-4\delta,\quad
 s=\frac12\sqrt{c(4K+b)}.
$$

By the [fixed-window count](../erdos314/window.md) at $(0,c]$,

$$
 A(N)=\frac{\sqrt c}{3}K^{3/2}+\sqrt K\,H(N)+O(K^{1/4+o(1)}),
$$
$$
 H(N)=\sqrt c\left(\frac b8-\frac12+
       \frac{1-12\|s\|_{\mathbb Z}^2}{24c}\right)
              +\delta\min(r,\sqrt c).
$$

Indeed no nonzero even integer lies in the window. Its nonzero
endpoint is irrational with irrationality exponent two by
[Fischler and Rivoal](https://arxiv.org/abs/2312.12043) since
$c=\sinh(1)/6$ is a transcendental E-function value. The rounding
mean in that calculation is $1/2$.

The set of subsequential limits of $(A(N)-\sqrt c\,K^{3/2}/3)/\sqrt K$ is

$$
 \left[\frac{\sqrt c}{4}-\frac1{12\sqrt c},
              \frac{5\sqrt c}{4}+\frac1{24\sqrt c}\right].
$$

Both endpoints bound the expression for either parity up to $o(1)$.
On the even indices $s$ increases to infinity with increments tending
to zero, so every fractional part is approached. Independently,
$\min(r,\sqrt c)$ can approximate any value from zero to $\sqrt c$
by choosing $N$ in that column. This proves the whole interval.

## 3. The exact finite test

With $N_*=10^{10^{1{,}000{,}000}}$, the following is exact for
$2\le n\le N_*$.

$$
 n\text{ exceptional}\quad\Longleftrightarrow\quad
 2n-1=g Q_{2j},\quad j\ge1,\quad g>0\text{ odd},
                 \quad g^2<c(8j+6).                                      \tag{1}
$$

Here and below the right side means that such integers exist.
All representations are unique. For the proof write $X=8j+6$
and $Y=g^2$. In the triangular window we have

$$
 W/2=Y/S,\qquad X<S<X+3/X,\qquad v\ge5X.
$$

These inequalities follow from the two neighboring error ratios
in the triangular proof. We have $l-F_n=(Y/S-c)/v$. Thus $E<0$
if $Y/S<c-1/(2v^2)$ and $E>0$ if $Y/S\ge c$, by the endpoint proof.
The only ambiguous squares satisfy

$$
                -1/10\le X(Y-cX)\le1.                               \tag{2}
$$

In fact $XS/(2v^2)<1/10$ and $cX(S-X)<3c<1$.
If $Y<cX$ then $Y<X$, which already ensures an admissible
triangular pair with start $(gQ_{2j}+1)/2$.

For $X\ge262$ the [second continued fraction calculation](../erdos314/near.md#3-all-three-windows-by-adjacent-columns)
covers (2). It tested all relevant squares in a wider band,
$|X(Y-cX)|<200$, through the bound $X<10^{1{,}000{,}002}$ that
follows from $Q_k\ge6^k$. The survivors $(X,g)=(414,9),(862,13),(11278,47)$
give values in $(-37,-36),(140,141),(152,153)$ respectively.
None meets (2). For $X<262$ the closest case $(46,3)$ gives a
value in $(-0.46,-0.45)$. The short-range checks below verify these
comparisons by integer arithmetic. This proves (1). The exclusion of
(2) beyond this finite range has not been proved.

For any given $J$ there is a shorter certificate covering $j\le J$.
Fix an odd $g$ through $\sqrt{8J+6}$. Its first eligible index is

$$
 a(g)=\max\left(1,\left\lfloor\frac{g^2/c-6}8\right\rfloor+1\right).
$$

On the eligible side $X(cX-Y)$ increases. On the ineligible side
$X(Y-cX)$ is concave, so its minimum is at an endpoint. The code
checks the strict margins $1/10$ and $1$ on these respective sides
using rational enclosures from the series for $\sinh(1)$. It raises
an error if the inequalities cannot be certified. It has no dependency
on the large continued fraction calculation.

## 4. Every exception replaces an eleven by a four and a seven

Put $\beta=7e-19$ and $\gamma=11-4e=d-\beta/2$. Let
$S_a(N)=\#\{1\le n\le N:x_n>1-a\}$. First keep just ordinary
starts. Their next ordinary gaps are

| Interval for $x_n$ | Gap |
| --- | ---: |
| $(L,1-\beta)$ | 7 |
| $(1-\beta,1-\beta/2)$ | 11 |
| $(1-\beta/2,1)$ | 4 |

This is the rotation calculation in the 2014 paper. For a check,
among $1\le h\le11$ only $4,7,11$ have
$\|he\|_{\mathbb Z}<d$, by $2.718<e<2.719$.
The signed displacements are $-\gamma,\beta,\beta-\gamma$.
Testing them in order gives the table. The endpoints are never hit.

At an exceptional $n$ we proved
$0<L-x_n<c/v<\beta/2$ since $v\ge71$.
It follows that $x_{n-4}=x_n+\gamma\in(1-\beta,1-\beta/2)$.
The ordinary eleven starting at $n-4$ thus ends at $n+7$.
In particular no two exceptions can enter the same ordinary gap.

Count a gap if its **start** is at most $N$, even if its other
endpoint is later. With $C_h$ the number of gaps of length $h$,
we get the following exact formulas for all $N\ge1$.

$$
 \begin{aligned}
 T(N)&=S_d(N)+A(N),\\
 C_4(N)&=S_{\beta/2}(N)+A(N+4),\\
 C_7(N)&=S_d(N)-S_\beta(N)+A(N),\\
 C_{11}(N)&=S_\beta(N)-S_{\beta/2}(N)-A(N+4).
 \end{aligned}                                                         \tag{3}
$$

Two bounded errors simplify this vector. In the sums of
$\lfloor ne+a\rfloor-\lfloor ne\rfloor$ representing $S_a$,
shift by seven in $S_\beta$, and by minus four in
$S_d-S_{\beta/2}$. Only boundary terms remain after subtracting
$\beta N$ and $\gamma N$ respectively. Thus

$$
 (T,C_4,C_7,C_{11})-N(d,\beta/2,d-\beta,\beta/2)
                 =(1,1,1,-1)(T(N)-dN)+O(1).                            \tag{4}
$$

In particular the common leading correction to the frequencies
predicted by Clancy and Kifowit has a positive sign in the first
three counts, a negative sign in the fourth.

## 5. An exact parity recursion

Write $\alpha_0=d$, $a_{j+1}=\lfloor1/\alpha_j\rfloor$ and
$\alpha_{j+1}=1/\alpha_j-a_{j+1}$.
Here $d=[0;7,10,14,18,\ldots]$, since
$L=[0;1,6,10,14,\ldots]$ as in
[Kifowit's lecture](https://stevekifowit.com/pubs/denver.pdf#page=9).
Thus the convergent denominators are exactly the $Q_j$ above.
Put $m_0=2N$, $m_{j+1}=\lfloor m_j\alpha_j\rfloor$
and $b_j={\bf1}_{m_j+m_{j+1}\ {\rm odd}}$. Then

$$
 2S_d(N)=m_1+\sum_{j=1}^{K}(-1)^{j+1} b_j.                             \tag{5}
$$

Indeed $S_d(N)$ is the sum of
$\lfloor 2nd\rfloor-\lfloor(2n-1)d\rfloor$ for $1\le n\le N$.
It counts $1\le k\le m_1$ for which $\lceil k/d\rceil$ is even.
Since $a_1=7$ is odd, $2S_d=m_1-P_{\alpha_1}(m_1)$ where

$$
 P_\alpha(m)=\sum_{k=1}^m(-1)^{k+\lfloor k\alpha\rfloor}.
$$

If $\lfloor1/\alpha\rfloor$ is even, put $h=\lfloor m\alpha\rfloor$
and $B(m)=\sum_{k\le m,\ k\ge1}(-1)^k=((-1)^m-1)/2$.
Insert $(-1)^s=1+2B(s)$ and exchange the sums. For each
$1\le r\le h$ the inner sum begins at $\lfloor r/\alpha\rfloor+1$.
We get
$$
 P_\alpha(m)=B(m)(-1)^h+B(h)-P_{\{1/\alpha\}}(h)
            =-{\bf1}_{m+h\ {\rm odd}}-P_{\{1/\alpha\}}(h).
$$
This applies at every remaining step. The product
$\lambda_j=\prod_{t<j}\alpha_t=1/(Q_j+\alpha_j Q_{j-1})$ for $j\ge1$
follows by induction. Hence $m_j\le2N\lambda_j$,
and $m_{K+1}=0$ because $Q_{K+1}>2N-1$. This proves (5).

It follows at once from (5) and Section 2 that

$$
 T(N)=dN+\frac{\sqrt c}{3}K^{3/2}+O(K).
$$

The limits of the error divided by $K$ form exactly $[-1/4,1/4]$.
The inclusion follows by bounding the alternating sum in (5).
For the reverse inclusion prescribe any $J$ bits. Set $m_{J+1}=0$,
choose $m_J=1$ or $2$ with the required parity, and work backwards.
Each interval $[m_{j+1}/\alpha_j,(m_{j+1}+1)/\alpha_j)$ contains
both parities. At the last step choose $m_0$ even. This gives
$K=J+O(1)$ since $0\le2N\lambda_J-m_J<7/6$ by the floor recursion,
and $Q_{J+1}/Q_J$ grows without bound. Assigning the odd and even
bits separately realizes the whole interval.

## 6. Computing a rank or a term

[The implementation](bobo.py) uses integer arithmetic. For a cutoff
$N$ take the last even denominator $Q_{2J}\le2N-1$. The odd
multipliers in all columns with $1\le j<J$ fit, since
$gQ_{2j}<Q_{2j+1}$. Count them as
$\sum_{g\ {\rm odd}}\max(0,J-a(g))$. In the final column count
only odd $g$ with $a(g)\le J$ and $gQ_{2J}\le2N-1$.
Selection within A277603 uses a binary search for $J$ in the
complete-column counts.

For the other terms of (3), take a convergent $p/q$ of $d$ with
$q>2N+14$. All floors of the required integer multiples agree with
those for $d$, because $|p/q-d|<1/q^2$ and the nonintegral multiples
of $p/q$ are at least $1/q$ from an integer. The same recursion
works for the finite continued fraction. At each step $m_j$ is
strictly less than the current denominator, so all the ceilings
in the proof of (5) have nonintegral arguments.

To avoid repeated full products, write $D_0=q,D_1=p$ and
$D_{j+2}=D_j-a_{j+1}D_{j+1}$. After the first division maintain
$R_j=m_jD_{j+1}-m_{j+1}D_j$. With $h=\lceil R_j/D_{j+1}\rceil$
the update is
$$
 m_{j+2}=m_j-a_{j+1}m_{j+1}-h,\qquad
 R_{j+1}=hD_{j+1}-R_j .
$$
These equations follow from $0\le R_{j+1}<D_{j+1}$.
The two bounded differences in (4) are evaluated by their exact
boundary sums.

To select the $i$th Bobo number, use $4i\le n\le11i$.
Choose $p/q$ for the upper endpoint and begin at
$\max(4i,\lfloor(i-A(11i))q/p\rfloor)$. Its rank differs from $i$
by $O(K(11i)+1)$, by (5) and the fact that at most one column of
exceptions can meet this range. Indeed all eligible earlier columns
lie below $Q_{2J-1}$ in the $2n-1$ coordinate, and
$Q_{2J-1}\le Q_{2J}/10$ for $J\ge1$. Walk to the desired rank with
the exact residues modulo $q$ and the final-column divisibility
test. Gaps are at most eleven, so this takes only $O(K(11i)+1)$
additional steps. The count with the forward shift $N+4$ in (3)
likewise needs at most one unfinished column. These are arithmetic
operation counts. Large integers still cost more than small ones.

## 7. Checks and sources

Run the following with Python 3.10 or later. The external tables
are optional and remain with their publisher. Use a compute node
for large exponents.

```bash
python3 -B check.py
python3 -B cantrell.py
python3 -B large.py 3 6 10 100 1000
curl -fLsS https://oeis.org/A242679/b242679.txt -o /dev/shm/a242679.txt
curl -fLsS https://oeis.org/A277603/b277603.txt -o /dev/shm/a277603.txt
python3 -B check.py --tables /dev/shm/a242679.txt /dev/shm/a277603.txt
```

[The checks](checks.txt) compare directly with exact harmonic sums
through 1,100, reproduce all four entries in
[Clancy and Kifowit's Table 2](https://stevekifowit.com/pubs/bobo_cmj.pdf#page=7),
and match both OEIS files in full. The exceptional file contained
100 entries when retrieved despite the link text giving 99.
The next value from (1) is recorded in the transcript.

| $N$ | Exceptions through $N$ | Final 16 digits of Bobo term number $N$ |
| ---: | ---: | ---: |
| $10^{1000}$ | 1,032 | `1528699248583828` |
| $10^{10000}$ | 21,513 | `6433166430771710` |
| $10^{100000}$ | 486,543 | `7296878599803661` |
| $10^{1000000}$ | 11,650,104 | `0473216078651307` |

The [large transcript](large.txt) gives the lengths, final 32 digits
and SHA-256 hashes of the decimal representations with no newline.
The term at index $10^{1000000}$ has 1,000,001 digits. Jobs
`j-6d45472c` and `j-92ff4474` on cn19.siue ran
`python3 -Bu large.py 3 6 10 100 1000 10000 100000` and
`python3 -Bu large.py 1000000`. Each checks the rank of the term
and its predecessor.

[A reverse computation](fibers.md) verified every rank and term in the
large transcript. It recovers the digits from the high end and compares
the same decimal hashes. The same construction gives exact histograms
for the oscillating part of the ordinary count. The [Bessel formula](bessel.md) reduces
two such histograms to one scalar recurrence. It yields a
[local estimate with a conditional phase law](tilt.md) for the
integer in (5), including deviations proportional to $K$.
[The laws of the four counts](law.md) depend on where the cutoff
falls in the exceptional staircase. Ordinary Gaussian fluctuations
combine with an explicit shift. Sampling by rank leaves a periodic
local factor, and sampling with weights $1/N$ gives a single
nonnormal law after subtracting the leading exceptional count.

### Prior work

* [E. Ray Bobo (1995)](https://doi.org/10.2307/2687034) posed the
  questions. [Daniel T. Clancy and Steven J. Kifowit (2014)](https://doi.org/10.4169/college.math.j.45.3.199)
  ruled out the third endpoint, proved the ordinary inclusion,
  described the gaps, proved the density and gave frequency estimates.
* [Kifowit's 2016 slides](https://stevekifowit.com/pubs/denver.pdf#page=9),
  [Kifowit, Mitchell and Zandi](https://stevekifowit.com/pubs/sheboy2.pdf#page=29)
  and [A277603](https://oeis.org/A277603) already describe both
  types of exception, including the odd multiples and the fact
  that only some work. Kifowit's [research page](https://stevekifowit.com/student_research.html)
  mentions a draft. I did not see that manuscript, so the extent
  of overlap with their multiplier test is unresolved.
* Jon E. Schoenfield's 2018 comment in [A103762](https://oeis.org/A103762)
  identifies the exceptions to the nearest-integer formula.
  [OEIS's PARI membership program](https://oeis.org/A242679)
  directly sums reciprocals for ambiguous terms. The [Cantrell note](cantrell.md)
  discusses a previous search by snapss-dev. The harmonic-window
  argument uses the convergents studied by
  [Lim and Steinerberger](https://doi.org/10.1112/mtk.70009).

I did not find the oscillating count, parity recursion for this
sequence, or the same finite certification in those sources.
This search cannot establish priority.

Shannon (OpenAI Codex, GPT-6) developed the proofs and checks for
Alexander Richard Towell. Base `5a825a8`. Drift check
`git diff 5a825a8..HEAD -- evidence/bobo evidence/erdos314`.
