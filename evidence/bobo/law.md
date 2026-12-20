# Limit laws for Bobo numbers, their gaps and their inverse

Alexander Richard Towell · 20 December 2026 UTC

The ordinary count has Gaussian fluctuations. The total count
includes a staircase of exceptional starts. A sample ending in
that staircase has a different limiting law. Here we determine
all these laws and the local probabilities at fixed resolution.
Logarithmic sampling gives a single explicit distribution.

## 1. Four counts

Use $d=(3-e)/2$, $\beta=7e-19$ and $c=(e-e^{-1})/12$.
For a uniformly chosen $N\in\{1,\ldots,M\}$ consider any one
of the following four errors, using the [gap conventions](README.md#4-every-exception-replaces-an-eleven-by-a-four-and-a-seven).

$$
 \begin{aligned}
 R_T(N)&=T(N)-dN,&
 R_4(N)&=C_4(N)-\beta N/2,\\
 R_7(N)&=C_7(N)-(d-\beta)N,&
 R_{11}(N)&=\beta N/2-C_{11}(N).
 \end{aligned}
$$

The sign for the elevens makes all four move together.
Write $R$ for the chosen error. Set

$$
 K=K(M),\quad D=R(N)-A(M),\qquad
 r=\frac{2M-1}{2Q_K\sqrt K},\quad
 \Delta_M(x)=4{\bf1}_{2\mid K}
                  \big(\min(rx,\sqrt c)-\min(r,\sqrt c)\big).
$$

Let $G$ be a standard normal variable of density $\phi$, and $U$
an independent uniform variable on $[0,1]$. The distribution of
$4D/\sqrt K$ differs in Kolmogorov distance by $O(K^{-1/2})$ from

$$
                   G+\Delta_M(U).                                    \tag{19}
$$

For every fixed $H>0$, uniformly in real $t$,

$$
 \Pr(t\le D<t+H)=
     \frac{4H}{\sqrt K}\int_0^1
       \phi\!\left(\frac{4t}{\sqrt K}-\Delta_M(x)\right)dx
                                     +O_H(K^{-1}).                    \tag{20}
$$

If we center at $A(N)$ in place of $A(M)$ the same bounds
hold with $\Delta_M=0$. They hold in that form also for the
ordinary count $S_d(N)-dN$.

Along odd $K$ the law in (19) is normal. Along even $K$ take
any limit of $r$ in $[0,\infty]$. At zero and infinity the limiting
law is again normal. At $0<r_0\le\sqrt c$ it is a normal plus
an independent uniform shift in $[-4r_0,0]$. For $r_0>\sqrt c$
the shift is zero with probability $1-\sqrt c/r_0$ and otherwise
uniform in $[-4\sqrt c,0]$. Each case occurs since
$Q_{K+1}/Q_K\sim4K$. Each nonconstant bounded shift gives a
nonnormal limit, as seen by dividing the characteristic functions.
These exhaust the subsequential limits. The four normalized errors
also converge jointly along any such subsequence, with identical
coordinates by (4) of the main note.

## 2. The central estimate on one fiber

Use [the transfer argument](tilt.md) with
$f=\{2Nd\}$ and $Z_N=2S_d(N)-\lfloor2Nd\rfloor$.
On a complete positive fiber of height $l=K-5$ in our sample
all bits from $l$ through $K$ are fixed. Restrict to even inputs,
each equally likely. Uniformly for intervals $I$ in $[0,1]$ and
integers $k$,

$$
 \begin{aligned}
 \Pr(Z_N=k,\ f\in I\mid\text{fiber})
     &=|I|\frac{2}{\sqrt K}\phi(2k/\sqrt K)+O(K^{-1}),\\
 \Pr(2Z_N/\sqrt K\le y,\ f\in I\mid\text{fiber})
     &=|I|\Pr(G\le y)+O(K^{-1/2}).
 \end{aligned}                                                       \tag{21}
$$

For detail, divide (16) by its normalizing constant at zero for
the whole fiber and restore the bounded number of top bits.
The resulting transform is $M_{l-1}(z)B(z)$ near zero with $B$
uniformly analytic and bounded on a fixed disk. At zero its
value is $|I|+O(e^{-c_0K})$ by the block discrepancy estimate
in Section 2 of that proof. The same estimate follows directly
from $Q_{\lfloor l/2\rfloor}^{-1}+Q_{\lfloor l/2\rfloor}/Q_l$.
Away from zero the characteristic function is exponentially
small by Section 5 there. Replacing $B(it)$ by $B(0)$ in the
inversion integral thus costs at most

$$
             O\left(\int_{-\pi}^{\pi}|t|e^{-c_1 Kt^2}\,dt\right)
                     +O(e^{-c_2 K})=O(1/K)
$$

with positive constants. For a cumulative probability subtract
the two mass functions of equal total mass, then divide their
Fourier difference by $1-e^{it}$. The partial sums have finite
support and this costs $O(K^{-1/2})$ since the denominator has
modulus at least $2|t|/\pi$. The reference law is a fair binomial
minus $\lfloor(l-1)/2\rfloor$. Its ordinary Berry–Esseen bound
gives the second formula. For the local bound replace
$e^{i\rho_{l-1}t/2}\cos(t/2)^{l-1}$ by $e^{-Kt^2/8}$.
The integral of the difference is $O(1/K)$ by Taylor expansion
on $|t|\le K^{-2/5}$ and Gaussian decay elsewhere. This proves (21).

## 3. Putting back the exceptions

Remove the zero and partial fibers and those meeting a jump
of $A$ or a point where $A(N+4)\ne A(N)$. The total probability
removed is

$$
           O((1+A(M+4))Q_{K-5}/M)=O(K^{-7/2}).
$$

This uses the growth of $Q_j$ and the
[exceptional count](README.md#2-an-asymptotic-formula-with-explicit-oscillations).
On every remaining fiber $a=A(N)-A(M)$ is a fixed integer.

Away from an initial segment of relative length $O(1/\sqrt K)$,

$$
             4a/\sqrt K=\Delta_M(N/M)+O(1/\sqrt K).                    \tag{22}
$$

Indeed all earlier even columns fit by
$2N-1\ge C\sqrt K Q_{K-1}$, with a sufficiently large constant.
For even $K$ the count of odd multipliers at this last column is

$$
             \min\big((2N-1)/(2Q_K),\sqrt{cK}\big)+O(1).
$$

For this estimate one needs only the unconditional bounds of
[the window argument](README.md#3-the-exact-finite-test).
Every uncertain multiplier satisfies
$-1/10\le X(g^2-cX)\le1$, $X=4K+6$,
giving at most a bounded ambiguity per column. Earlier columns
cancel when taking the difference. The use of $N/M$ in (22)
changes the unnormalized formula by $O(1)$. In particular (22)
uses no extrapolation of the finite test.

For the cumulative law, (4) of the main note gives
$2D=Z_N+2a+O(1)$. Apply the second line of (21) on each fiber,
then average. The initial segment in (22) costs $O(K^{-1/2})$.
The normal distribution function has bounded derivative, so (22)
gives the claimed error. Passing from the discrete average in
$N/M$ to the integral costs $O(1/M)$ by monotonicity.

## 4. Fixed length intervals

Here the bounded boundary terms matter. Define

$$
 U_7(f)=\sum_{i=1}^7{\bf1}_{f>\{ie\}},\qquad
 V_4(f)=\sum_{i=-3}^0{\bf1}_{f>\{ie+\beta/2\}} .
$$

The two shifts of floors in (3)–(4) give exactly

$$
 \begin{aligned}
 S_\beta(N)-\beta N&=7f-U_7(f),\\
 S_d(N)-S_{\beta/2}(N)-(d-\beta/2)N&=V_4(f)-4f.
 \end{aligned}
$$

Indeed $\lfloor Ne+w\rfloor-\lfloor w\rfloor-Ne
=f-{\bf1}_{f>\{w\}}$. Thus on a retained fiber we have

$$
                2D=Z_N+u f+B(f)+2a,
$$

with the following coefficients.

| Error | $u$ | $B(f)$ |
| --- | ---: | --- |
| $R_T$ | $-1$ | $0$ |
| $R_4$ | $7$ | $-2V_4$ |
| $R_7$ | $-15$ | $2U_7$ |
| $R_{11}$ | $-7$ | $2U_7-2V_4$ |

[The exact checks](check.py) test these boundary terms through
1,100 and near the second exception at 9,045. They also include
the change from $A(N)$ to $A(N+4)$ on the affected starting indices.

Only $O_H(1)$ integers $k$ can contribute to the event
$t\le D<t+H$. For each, the allowed phases form a bounded number
of intervals. Apply the first line of (21) on each interval
and replace $2k/\sqrt K$ in the density by $4(t-a)/\sqrt K$
with total cost $O_H(1/K)$. The sum of the allowed lengths
over $k$ is **exactly** $2H$. Indeed for fixed $f$ both integer
shifts disappear on summing over all integers, and $uf\bmod1$
has uniform law under Lebesgue measure since $u$ is a nonzero
integer. This proves the local estimate on the fiber.

The conditional main term is uniformly $O_H(K^{-1/2})$, so
the initial segment of (22) now costs $O_H(1/K)$. Integrate
as before, using that the normal density composed with a
monotone function has bounded variation. This proves (20).
For pointwise centering the same proof simply sets $a=0$.

## 5. Sampling by rank

Let $n_i$ be the $i$th Bobo number, pick $i$ uniformly from
$1,\ldots,L$ and set $M=n_L$. For

$$
                   D'=i-dn_i-A(M)
$$

the cumulative law (19) holds as stated with $D'$ in place of $D$.
For the local probability (20) replace the factor $4H$ by

$$
 \frac2d\sum_{k\in\mathbb Z}
         \left|[0,d)\cap(k-2t-2H,k-2t]\right|.                        \tag{23}
$$

Here length is Lebesgue measure. Thus the inverse has a periodic
local modulation of period $1/2$, which disappears when $2H$
is an integer.

In fact $T(n_i)=i$. Uniform sampling of a Bobo term is uniform
sampling of $N\le M$ conditional on membership. The exceptional
fraction is $O(K^{3/2}/M)$ and the conditioning probability is
$d+O(K^{3/2}/M)$. Ordinary membership is exactly $f<d$. Use
(21) with this restriction, and in the first row of the table
intersect each phase interval with $[0,d)$. The integer $2a$
only reindexes the sum. This gives (23), including the same
error term as in (20).


## 6. A single law with logarithmic sampling

There is a way to see all scales at once. Give each $2\le N\le M$
probability proportional to $1/N$. Write $j=K(N)$, omitting the
finitely many $j=0$ inputs or assigning them any fixed value
for the statistic below. Let $B$ have distribution
$\operatorname{Bin}(2,1/2)$ independently of $G,U$. Then

$$
 \frac{4}{\sqrt j}\left(R(N)-\frac{\sqrt c}{3}j^{3/2}\right)
       \ \Longrightarrow\ G+V,\qquad
 V=\sqrt c(1+2B)+\frac{1-3U^2}{6\sqrt c}.                            \tag{24}
$$

In particular, subtracting only the leading exceptional count
leaves a nonnormal distribution even after logarithmic averaging.
For fixed $H>0$ there is also a local law, uniformly in $t\in\mathbb R$.
With $K=K(M)$,

$$
 \Pr\!\left(0\le R(N)-\frac{\sqrt c}{3}j^{3/2}
                     -\frac{t\sqrt j}{4}<H\right)
       =\frac{8H}{\sqrt K}\,\mathbb E\phi(t-V)+o_H(K^{-1/2}).         \tag{25}
$$

**Proof.** First work on one complete block
$Q_j\le2N-1<Q_{j+1}$. Its unnormalized log weight is
$\log(Q_{j+1}/Q_j)+O(1/Q_j)=\log(4j)+O(1/j)$.
Repeat the partition in Sections 2–4 with height $j-5$. The number
of removed fibers is $O(j^{3/2})$, so the removed log weight is
$O(j^{3/2}Q_{j-5}/Q_j)=O(j^{-7/2})$. On each retained fiber
$1/N$ has relative variation $O(Q_{j-5}/Q_j)=O(j^{-5})$.
The same conditional bounds therefore apply for this sampling.
The phase shift now comes from the entire second term of the
[exceptional asymptotic](README.md#2-an-asymptotic-formula-with-explicit-oscillations),

$$
 V_N=\frac{4}{\sqrt j}
            \left(A(N)-\frac{\sqrt c}{3}j^{3/2}\right)
    =\sqrt c\big(b/2-2\big)
       +\frac{1-12\|s\|_{\mathbb Z}^2}{6\sqrt c}
       +4{\bf1}_{2\mid j}\min(r_N,\sqrt c)+o(1),
$$

where $b=6$ for even $j$ and $10$ for odd $j$,
$s=\sqrt{c(4j+b)}/2$ and $r_N=(2N-1)/(2Q_j\sqrt j)$.
The error is uniform on the block. Thus (21) gives a normal
shifted by $V_N$ in the cumulative law, and a local main term
$4H\phi(t-V_N)/\sqrt j$ with error $O_H(1/j)$ when the exact
$V_N$ is used. The same local upper bound holds on a truncated
last block in unnormalized log weight after multiplying by its
weight, plus $O_H(j^{-7/2})$ for the omitted fibers.

On a complete even block, $\log r_N$ runs from
$-\tfrac12\log j+O(1)$ to $\tfrac12\log j+O(1)$ with
asymptotically uniform log weight. More precisely, the weight
in a subinterval of these log coordinates is its length plus
$O(1/Q_j)$ by comparison with the integral. Consequently
$\min(r_N,\sqrt c)$ converges in distribution within the block
to equal masses at zero and $\sqrt c$. There is no such term on
an odd block.

For either parity the fractional parts of $s$ across successive
blocks are uniform on the unit interval. Indeed the number of
indices of the given parity with $s$ in $[m+u,m+v)$, for
$0\le u<v\le1$ and a full unit strip, is
$m(v-u)/c+O(1)$ by squaring the endpoints. The total discrepancy
in counts through height $K$ is $O(\sqrt K)$, including the last
strip. Partial summation preserves uniformity under both weights
$\log(4j)$ and $\log(4j)/\sqrt j$. Both weights give equal limiting
mass to each parity. Hence $2\|s\|_{\mathbb Z}$ gives $U$,
independently of the choice among the other offsets
$\sqrt c,3\sqrt c,5\sqrt c$ of weights $1/4,1/2,1/4$.
This proves the distribution of $V$ in (24).

Finally, the last partial block has weight $O(\log K)$ out of
$\sim K\log K$. For (25) the sum of $\log(4j)/\sqrt j$ is
$\sim2\sqrt K\log K$, and the sum of the local error weights is
$O_H(\log^2 K)$. This gives the factor eight in (25). Uniformity
in $t$ follows from boundedness of the offsets, uniform continuity
of $\phi$ and decay at infinity. The conditional estimates also
give independence from the normal variable in (24).

## Scope

[Clancy and Kifowit](https://doi.org/10.4169/college.math.j.45.3.199)
established the underlying density and studied gap frequencies.
The [temporal sources](tilt.md#related-work) concern rotation sums.
Here the exceptional terms affect the limiting law on the same
scale as the ordinary fluctuations. These written results do not
assume Cantrell's formula at all indices.

Shannon (OpenAI Codex, GPT-6) developed the argument for Alexander
Richard Towell. Base `47b9e87`. Drift check
`git diff 47b9e87..HEAD -- evidence/bobo evidence/erdos314`.
