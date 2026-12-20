# The distribution of the ordinary count at large deviations

Alexander Richard Towell · 20 December 2026 UTC

Choose $N$ uniformly in $\{1,\ldots,M\}$. Use the
[parity recursion](README.md#5-an-exact-parity-recursion) with
$d=(3-e)/2$, $m_0=2N$ and $K=K(M)$. Write

$$
 f=\{2Nd\},\qquad Z_N=2S_d(N)-\lfloor2Nd\rfloor=X_K,
 \qquad 2(S_d(N)-Nd)=Z_N-f .
$$

Here $X_j=\sum_{i=1}^j s_i b_i$, $s_i=(-1)^{i+1}$,
$b_i=(m_i+m_{i+1})\bmod2$. The letter $Z_N$ here is an integer,
distinct from the scaled harmonic error of the main note.
The limit below describes the count at a prescribed integer value,
together with the final phase $f$ and the relative position $N/M$.

## 1. Statement

Put $\rho_j=j\bmod2$ and $M_j(z)=e^{\rho_j z/2}\cosh(z/2)^j$.
Let $I,J$ be intervals in $[0,1]$, with either convention at their
endpoints. Define

$$
 W_M(z,J)=\frac1M\sum_{1\le n\le M,\ n/M\in J}
                          e^{z s_K b_K(n)} .
$$

There is a function $\Psi(z,I)$, analytic for $|\Im z|<\pi$, such that

$$
 \mathbb E[e^{z Z_N}{\bf1}_{f\in I,\ N/M\in J}]
   = M_{K-1}(z)\left(W_M(z,J)\Psi(z,I)+O(1/K)\right).                \tag{12}
$$

This holds uniformly in both intervals and on each compact subset
of the strip. In particular

$$
 \Psi(0,I)=|I|,\qquad
 \Psi(z,[0,1])=\Psi(z)
   =\sqrt e\, y\left[e^{z/2}\cosh(1/(2y))-e^z\sinh(1/(2y))\right],
 \quad y=\cosh(z/2).
$$

The last factor comes from [the scalar formula](bessel.md).
For real $\theta$, $\nu_\theta(I)=\Psi(\theta,I)/\Psi(\theta)$
is a probability measure. Every such measure has full support,
no atoms and Hausdorff dimension one. Distinct parameters give
mutually singular measures, including Lebesgue measure at zero.

For an integer $k$ set

$$
 h=K-1,\qquad p=\frac{k+\lfloor h/2\rfloor}{h},\qquad
 \theta=\log\frac{p}{1-p},\qquad
 D(p)=p\log(2p)+(1-p)\log(2(1-p)).
$$

Uniformly on compact subintervals of $0<p<1$,

$$
 \Pr(Z_N=k,\ f\in I,\ N/M\in J)=
 \frac{e^{-hD(p)}}{\sqrt{2\pi h p(1-p)}}\left[
            W_M(\theta,J)\Psi(\theta,I)+O(1/h)\right].              \tag{13}
$$

Thus, conditioning on the integer $k$ forces a limiting law on
the rotation phase even for deviations proportional to $K$.
If $p\to p_0\in(0,1)$ that conditional law tends to
$\nu_{\log(p_0/(1-p_0))}$. The error in (13) is additive inside
the bracket, so it also applies to intervals of small mass.

For the final-bit adjustment one can replace $W_M(z,J)$ in (12)
and (13) by

$$
             \int_J \exp\!\left(zs_K
                  \big(\lfloor 2Mx/Q_K\rfloor\bmod2\big)\right)dx.  \tag{14}
$$

For example this weight need not average the two values equally
when $M$ is comparable with $Q_K$. In particular the mean is

$$
 \mathbb E Z_N=\frac{\rho_{K-1}}2+\frac{3-e}4
                         +s_K\Pr(b_K=1)+O(1/K).
$$

## 2. Phase control inside a fiber

Use the [fiber endpoints, weights and children](fibers.md).
A complete positive fiber at height $j$ fixes $m_j=r>0$.
Inputs in this proof always have $m_0$ even. The four states are
$(b,\eta)$, with $b=b_j$ and $\eta=1$ for a long fiber.
For each $j$ every state occurs. For example restrict to positive
even $r$ and use density of $r\alpha_j$ modulo two. Taking even
$r$ fixes its parity, and in each half of this circle the final
subinterval of length $\alpha_j$ gives a long fiber.

Two fibers of the same state have the same ordered list of lower
bits at corresponding inputs. This follows by induction from the
ordered children in (8) and the starting parity in (7).
At their left ends the phases differ modulo one by at most

$$
               \lambda_j=\alpha_0\cdots\alpha_{j-1}<1/Q_j .
$$

Indeed begin at $m_j=r$ and take successively the least predecessors.
For $i\ge1$ put
$\epsilon_i=\lceil m_i\alpha_i\rceil-m_i\alpha_i$.
We have $\epsilon_{i-1}=1-\alpha_{i-1}\epsilon_i$ for $i>1$,
and the fractional part of the initial coordinate times $d$ is
$d\epsilon_1$. This also handles an odd left end, since both
fibers then skip the first coordinate. All subsequent matching
phases have the same displacement.

Only $O(1)$ inputs can change membership of $I$ under this displacement.
There are at most $Q_j$ even inputs. Replace the step $2d$ by
$2p_j/Q_j$ for the $j$th convergent of $d$ and keep the initial
phase fixed. Each point moves by at most $2/Q_j$, and the rational
orbit is a subset of a translated grid because $Q_j$ is odd.
In particular the number falling in any interval $I$ is
$O(Q_j|I|+1)$. We also have uniform convergence to Lebesgue
measure on these fibers. Split the even inputs into blocks of
$Q_{\lfloor j/2\rfloor}$ points and one remainder. By the same
argument each block has absolute counting error $O(1)$, so the
error in relative frequency tends to zero.

## 3. Normalized transfer

For a positive fiber at height $j$ use the function

$$
 F_j(z,I)=\frac2{Q_j M_{j-1}(z)}
            \sum_{\text{even inputs}}e^{zX_{j-1}}{\bf1}_{f\in I}.
$$

It excludes the fixed bit at the top. Take one representative
per state, writing $F_j(b,\eta)$ and suppressing $z,I$.
On a fixed compact subset of the strip, replacing a representative
by any other fiber of that state costs $O(C^j/Q_j)$ by Section 2.
Here and below $C$ may depend on the compact set.
These errors decay faster than exponentially, since $Q_j\ge j!$.

Let

$$
 w_b=\frac{e^{z s_j b}}{1+e^{z s_j}},\quad a=4j+6,\quad
 t_j=\frac{aQ_j}{Q_{j+1}},\quad
 L_j=w_0F_j(0,0)+w_1F_j(1,0).
$$

Then $w_0+w_1=1$, the weights are bounded and
$1-t_j=O(j^{-2})$. The child formula gives

$$
 \begin{aligned}
 F_{j+1}(B,0)&=t_j L_j+
       \frac{2t_j}a w_B\big(F_j(B,1)-F_j(B,0)\big)+e_{j,B,0},\\
 F_{j+1}(B,1)&=t_j L_j+
       \frac{2t_j}a w_{1-B}F_j(1-B,1)+e_{j,B,1},
 \end{aligned}                                                       \tag{15}
$$

where $|e_{j,B,E}|\le C^j/Q_j$ after enlarging $C$.

Here are details of the convergence in (15). Write
$H_j=1+\max_{i\le j}\|F_i\|_\infty$, the maximum taken over the
four states and earlier levels. Comparing any long and short value
at the same height gives a difference $O(H_j/j)$. Thus the extra
term on a short row of (15) is $O(H_j/j^2)$. In particular the
two short entries at height $j$ differ by $O(H_j/j^2)$, and

$$
 |F_{j+1}(0,0)-F_j(0,0)|\ll H_j/j^2 .
$$

At height $j$ every entry is within $O(H_j/j)$ of $F_j(0,0)$.
For all large $j$ this absorbs a factor below $1/2$ on taking a
running maximum. It gives
$H_j\le C_1+C_2\sum_{i<j}H_i/i^2$.
Iteration bounds $H_j$ by a constant times
$\prod_i(1+C_2/i^2)<\infty$. Hence the common limit exists with
error $O(1/j)$ and is analytic by locally uniform convergence.
This proves

$$
                    F_j(z,I)=\Psi(z,I)+O(1/j)                        \tag{16}
$$

uniformly for **every** complete positive fiber. Section 2 gives
$\Psi(0,I)=|I|$, and setting $I=[0,1]$ in the two short states and
restoring their top bits gives (11).

For real $\theta$ we can use actual children with no representative
replacement. The sum of their positive normalized weights on a
short row is $t_j$, on a long row at least $t_j$ and at most
$t_j(1+2/a)$. For a fixed interval of positive length every
sufficiently high fiber has positive mass, uniformly at that fixed
height, by the discrepancy bound. Propagating the minimum using
$\prod t_j>0$ proves $\Psi(\theta,I)>0$.

To bound interval mass from above one need not lose a product
of $1+2/a$. At height $j$ compare restricted and unrestricted
positive sums on each fiber. The full normalized sums have a
positive uniform lower bound by the same minimum argument.
The maximum of the ratios cannot increase on passing to a parent.
Section 2 now gives

$$
                 \nu_\theta(I)\ll C^j(|I|+1/Q_j)                       \tag{17}
$$

for every $j$. Taking the first $j$ with $Q_j\ge1/|I|$ gives a
bound $O_{\theta,\varepsilon}(|I|^{1-\varepsilon})$ for every
$\varepsilon>0$, since $\log Q_{j-1}\gg j\log j$ at large heights.
The limit of the interval distribution functions is continuous
and defines a probability measure. The bound proves absence of
atoms and dimension one, by applying it to interval covers of any
set of full measure.


## 4. From fibers to a cutoff

Partition the selected inputs by their height $h=K-1$ fibers.
In a complete positive one, restore the two fixed bits at levels
$h,K$ in (16). Its contribution after division by $M_h(z)$ is

$$
 \frac{Q_h}{2M}\ e^{z s_K b_K}
         \frac{e^{z s_h b_h}}{(1+e^{z s_h})/2}
           \big(\Psi(z,I)+O(1/h)\big).
$$

Inside a single $K$-parent the bits $b_h$ alternate along
consecutive children, including the positive children of a zero
parent. So the normalized factor for $b_h$ can be replaced by
one at a total cost of $O(Q_h/M)$ per parent. There are
$O(1+M/Q_K)$ such parents. Replacing $Q_h/2$ by the actual number
of even inputs in each fiber also costs $O(1/K)$ in total by (7).
This gives the term $W_M(z,J)\Psi(z,I)$ up to the discarded inputs.

There are at most two partial fibers and a possible zero fiber,
of combined width $O(Q_h)$. To control their complex weight,
subdivide them further, taking all available complete positive
fibers at each lower level. At level $j<h$ at most three parents
remain to be divided, since only the two ends and zero can be
incomplete or excluded. So the complete pieces taken at that
step have total width $O(Q_{j+1})$. The bits above each piece
are fixed. By boundedness in (16), its total contribution at
that step after normalization, summed over all such pieces, is
$O(C^{K-j} Q_{j+1}/M)$. The last bounded number of inputs costs
$O(C^K/M)$. Altogether this is $O(Q_h/M)=O(1/K)$. Indeed,
$Q_{i+1}/Q_i$ grows at least linearly, so moving down from $h$
the bounds decrease geometrically until a fixed level, and the
remaining finitely many levels contribute a factorially small
amount. This proves (12).

To justify (14), use $m_{K+1}=0$ throughout. For any positive
$r$ reached by $m_K$, and for the first value beyond, the
difference between $G_K(r)$ and $Q_K r$ is $O(Q_{K-1})$.
This follows from (6) since $r\le a_{K+1}+1$. The discrepancies
at the $O(1+M/Q_K)$ boundaries occupy a fraction $O(1/K)$ of
all inputs. The elementary integral comparison for the resulting
step function has smaller error. Differentiation of (12) at zero
now gives the mean in Section 1.

## 5. Coefficients

We detail the bound away from the central Fourier frequency to
rule out any hidden lattice factor. For $|\theta|\le R$ and
$0<\delta\le |t|\le\pi$ use the same fiber sums as in (15),
with exponential argument $\theta+it$ but with the positive
normalization $M_{j-1}(\theta)$. The four by four matrix now has
each row equal up to $O_R(1/j)$ in row sum norm to the same row
supported on the two short children,

$$
         \left(\frac1{1+e^{s_j\theta}},
             \frac{e^{s_j(\theta+it)}}{1+e^{s_j\theta}}\right).
$$

This row has absolute sum one and the modulus of its sum is
at most $1-c(R,\delta)$ with $c(R,\delta)>0$. Multiplying two
successive matrices therefore contracts the supremum norm by a
fixed factor below one after a fixed height. The replacement
errors remain $O(C^j/Q_j)$. Iteration gives a bound
$O(e^{-c'j})$ for the normalized vector at height $j$.
The decomposition of Section 4, with the same estimate on
complete lower pieces, gives

$$
 \frac{|\mathbb E[e^{(\theta+it)Z_N}{\bf1}_{f\in I,\ N/M\in J}]|}
      {M_h(\theta)}\ll e^{-c'' K}.
$$

For instance absorb $e^{c'(K-j)}$ into the constant raised to
$K-j$ in the bounds for the lower pieces.

Use Fourier inversion with exponential weight $\theta$ and
multiply back by $e^{-k\theta}$. The outer factor is
$e^{-k\theta}M_h(\theta)=e^{-hD(p)}$. In a fixed neighborhood of
zero, (12) supplies a bounded analytic factor with uniformly
bounded first two derivatives on a smaller neighborhood. The
remaining integrand, including the frequency $k$, is

$$
                    (e^{-ipt}(1-p+pe^{it}))^h .
$$

Its modulus is at most $e^{-c h t^2}$. With $v=t\sqrt h$ the
logarithm is $-p(1-p)v^2/2+i c_p v^3/\sqrt h+O(v^4/h)$
for some bounded real $c_p$. On $|v|\le h^{1/12}$ the terms of
order $h^{-1/2}$ from this expansion and the analytic factor
are odd and integrate to zero. The remainder is bounded in
absolute value by $O((1+|v|^6)e^{-c v^2}/h)$. Outside that range
the preceding decay bounds apply. Gaussian integration gives
(13) with the stated uniform error.

## 6. Why changing the tilt changes the typical phase

Define bits directly from a phase $x\in(0,1)$. Start with
$x_0=x$ and put

$$
 d_i=\lceil x_i/\alpha_i\rceil,\quad
 x_{i+1}=d_i-x_i/\alpha_i,\quad
 b_1=d_0\bmod2,\quad b_{i+1}=(b_i+d_i)\bmod2\quad(i\ge1).
$$

For an actual input phase $f$ we have $x_i=\{m_i\alpha_i\}$
and $m_{i+2}=m_i-a_{i+1}m_{i+1}-d_i$. This gives the displayed
bits by parity, including the exceptional odd coefficient $a_1=7$.
Each finite word is determined on a finite union of intervals,
up to finitely many endpoints. These have zero limiting mass.

For fixed real $\theta,u$ and $l\ge1$ we have

$$
            \int e^{uX_l(x)}d\nu_\theta(x)
                  \ll_{\theta,u}\frac{M_l(\theta+u)}{M_l(\theta)}.       \tag{18}
$$

Indeed on each complete positive fiber at height $l+1$ this bound
holds for the ratio of the two weighted sums, by (16) at the two
parameters and the uniform lower bound at $\theta$. On larger
complete positive fibers all further weights are constant on each
such child or descendant. Positivity preserves the ratio bound.
Pass to the limit using the finite interval description above.

Since $l^{-1}\log M_l(\theta)\to\log\cosh(\theta/2)$, applying
(18) at small positive and negative $u$ gives exponentially small
upper bounds for each fixed deviation from

$$
               \lim_{l\to\infty} X_l(x)/l
                                  =\tfrac12\tanh(\theta/2).
$$

The limit follows $\nu_\theta$-almost surely by Borel–Cantelli.
Its strict dependence on $\theta$ proves mutual singularity.

## Related work

[Bromberg and Ulcigrai](https://arxiv.org/abs/1705.06484)
prove a temporal central limit theorem for step cocycles under
bad approximation conditions. Here the quotients grow without
bound. [Dolgopyat and Sarig](https://arxiv.org/abs/1803.05157)
show that typical rotations need not have such a law.
[Borda](https://arxiv.org/abs/2104.06716) treats several temporal
laws for rotation sums. [Drmota and Gajdosik](https://www.numdam.org/item/JTNB_1998__10_1_17_0/)
use generating functions for local limits in recurrence numeration.
Our input is the specific parity process (5). The scalar correction,
the moving top bit and the conditional phase measure enter its
local estimate (13). I did not find this combination in the sources
above. This comparison does not establish priority.

[The integer check](law.py) also reconstructs the signed sum from
the phase alone on the directly enumerated inputs. This is a
written proof. Shannon (OpenAI Codex, GPT-6) developed
it for Alexander Richard Towell. Base `71219eb`. Drift check
`git diff 71219eb..HEAD -- evidence/bobo`.
