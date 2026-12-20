# Exceptional starts in arithmetic progressions

Alexander Richard Towell · 20 December 2026 UTC

Let $A_r(N;m)$ count exceptional Bobo starts $n\le N$ with
$n\equiv r\pmod m$, where $m\ge1$. We use $A(N),K=K(N),Q_k$
and $c=(e-e^{-1})/12$ as in the [main note](README.md).
In particular $A(N)\sim\sqrt c\,K^{3/2}/3$.

**Example.** Among exceptional starts the limiting proportion in
$4\bmod7$ is $19/49$. Each other class gets $5/49$. Two calculations
give **3,877,552,980** in the preferred class among the first
ten billion. Modulo three all proportions are $1/3$, but the
difference between the counts of classes zero and one is
$K/9+O(\sqrt K)$. Modulo two the two counts differ by at most
$K^{1/4+o(1)}$ in order of magnitude.

## 1. A fixed table gives the leading two terms

For integer $i\ge0$ and $j\ge1$ set

$$
 R_{ij}={\bf1}_{(2i+1)Q_{2j}\equiv 2r-1\pmod{2m}},\qquad
 w_i=\frac1m\sum_{j=1}^m R_{ij},\qquad
 v_j=\frac1m\sum_{i=0}^{m-1}R_{ij}.
$$

The table is periodic with period $m$ in both indices. Define

$$
 \begin{aligned}
 d_j&=\gcd(Q_{2j},m),&
 v_j&=\frac{d_j}m{\bf1}_{d_j\mid2r-1},\\
 \tau&=\frac1m\sum_{j=1}^m v_j,&
 \mu&=\frac1m\sum_{i=0}^{m-1}
                   \left(\frac{m-1}2-i\right)w_i .
 \end{aligned}
$$

For fixed $m$ we obtain

$$
                  A_r(N;m)=\tau A(N)+\mu K/2+O_m(\sqrt K).           \tag{26}
$$

The formula for $v_j$ follows by solving the linear congruence
in $i$. Every class has positive density since $Q_0=1$. The
law is multiplicative over coprime moduli by the Chinese
remainder theorem applied to the variables $i,j$. For an odd
prime $p$ let $z_p$ be the fraction of $j\bmod p$ for which
$p\mid Q_{2j}$. The class $2r\equiv1\pmod p$ has density
$z_p+(1-z_p)/p$. Each other class has density $(1-z_p)/p$.

**Period.** For the needed periodicity see
[Elsner, Theorem 1.4 and its proof, pp. 142–144](https://matwbn.icm.edu.pl/ksiazki/cm/cm79/cm79111.pdf#page=10).
Here is a short check using [the factorial formula](ten.md).
For each $h$ the coefficient

$$
                 \binom{s}{h}\prod_{j=1}^h(s+j)
$$

in $B_s$ is unchanged modulo $L$ on replacing $s$ by $s+L$.
The product changes by a multiple of $L$. In the difference
of the binomial coefficients Vandermonde's identity gives terms
with factors $\binom Ld$, $1\le d\le h$. The product is divisible
by $h!$, hence by $d$, and $d\binom Ld=L\binom{L-1}{d-1}$.
This also works for $h>s$ with zero binomial coefficient.
Apply the result at $L=2m$ and use
$Q_{2j}=-B_{2j+1}(-1)$. For example the period modulo fourteen
starting at $j=0$ is $1,1,1,13,7,7,13$. Thus $z_7=2/7$.

## 2. Uniform estimates and the exact cutoff effect

Let $J=\lfloor(K-1)/2\rfloor$. The columns with $1\le j\le J$
are complete. When $K$ is even, one additional column at
$j=K/2$ can be partially present. By the
[threshold calculation](README.md#3-the-exact-finite-test) and
[the unrestricted error estimate](../erdos314/window.md#3-the-single-columns),
we may use the ideal test

$$
        n=\frac{(2i+1)Q_{2j}+1}2,\qquad
        (2i+1)^2<c(8j+6),\qquad n\le N ,
$$

with total error $O(K^{1/4+o(1)})$ in the count, even after any
restriction by residue. In fact each change needs
$|(2i+1)^2-c(8j+6)|\ll1/j$. The quadratic discrepancy estimate
bounds the number of such cases. We use this estimate at
infinite height, independently of the verified finite range.

The ideal complete columns have nondecreasing lengths $L_j\ll\sqrt K$
in the $i$ coordinate. Each contains $v_j L_j+O(1)$ successes,
uniformly in $m,r$, because the qualifying indices form at most
one progression. Since the partial sums of $v_j-\tau$ are bounded
by $m$, summation by parts and the bound for the last column give

$$
             A_r(N;m)=\tau A(N)+O(K+m\sqrt K).                        \tag{27}
$$

In the class $r=0$ we have $v_j\le1/m$ and the partial sums
are bounded by one. Then the error is $O(K)$ for **all** moduli.

For fixed $m$ the next terms can be computed explicitly. Put

$$
 \begin{gathered}
 Y=J+3/4,\quad s=\sqrt{2cY},\quad H=\lfloor s+1/2\rfloor,\quad
 \xi=s+1/2-H,\qquad q_N=\frac{2N-1}{2Q_K\sqrt K},\\
 B_h=\sum_{i=0}^{h-1}(w_i-\tau),\qquad
 D_h=\sum_{i=0}^{h-1}(B_i-\mu),\qquad
 U_l=\sum_{j=1}^l(v_j-\tau).
 \end{gathered}
$$

All three sums are periodic in the subscript. In particular $\mu$
is the period mean of $B_h$. Use bars to denote period means.
Then

$$
 \begin{aligned}
 A_r(N;m)-\tau A(N)
   ={}&\mu J
      +H\left(\frac{\xi(B_H-\mu)+D_H-\bar D}{c}
                        +U_J-\bar U\right)\\
     &+{\bf1}_{2\mid K}\sqrt K\min(q_N,\sqrt c)(v_{J+1}-\tau)
          +O_m(K^{1/4+o(1)}).                                      \tag{28}
 \end{aligned}
$$

In particular (26) follows. Here $H$ is the number of odd
multipliers in the **last complete** ideal column. This uses a
different endpoint from the second term in the main note.

**Proof.** For $0\le i<H$ put
$y_i=(i+1/2)^2/(2c)-3/4$. Its allowed complete-column indices
are $\lfloor y_i\rfloor<j\le J$, with an adjustment of at most one
at $i=0$. Define the periodic function
$V_i(l)=\sum_{j=1}^l(R_{ij}-w_i)$, extended periodically over
the integers. The difference from the density term on complete
columns therefore equals, up to $O_m(1)$ and the threshold error,

$$
 \sum_{i<H}\left[(w_i-\tau)(J-y_i)
         +(w_i-\tau)\{y_i\}
         +V_i(J)-V_i(\lfloor y_i\rfloor)\right].                       \tag{29}
$$

On each residue class of $i\bmod m$ the variable $y_i/m$ is a
quadratic polynomial with leading coefficient $m/(2c)$ in the
progression index. This coefficient has irrationality exponent
two by [Fischler and Rivoal](https://arxiv.org/abs/2312.12043).
The [discrepancy proof](../erdos314/counts.md#3-quadratic-discrepancy)
applies verbatim after the progression substitution. The linear
term becomes a constant under differencing, and fixed nonzero
rational factors preserve the irrationality exponent. Thus
$\lfloor y_i\rfloor\bmod m$ is uniform and $\{y_i\}$ has mean
$1/2$, with total errors $O_m(H^{1/2+o(1)})$ for the respective
counts and sums. For fractional parts one can integrate the
interval counts. The last three terms in (29) therefore sum to
$H(U_J-\bar U)+O_m(H^{1/2+o(1)})$.

Sum the first term by parts. The result is

$$
 B_H\left(Y-\frac{(H-1/2)^2}{2c}\right)
                +\frac1c\sum_{h=1}^{H-1}h B_h .
$$

Replacing $B_h$ by $\mu$ throughout gives $\mu(Y-1/(8c))$.
For the centered part use
$\sum_{h=1}^{H-1}h(B_h-\mu)=H(D_H-\bar D)+O_m(1)$ and
$Y-(H-1/2)^2/(2c)=H\xi/c+O(1)$.
The possible last column has length
$\sqrt K\min(q_N,\sqrt c)+O(1)$ and residue fraction
$v_{J+1}$ up to one term of rounding. This proves (28).


## 3. Powers of two

For the parity count, $Q_{2j}$ alternates between $1$ and $3$ when viewed
modulo four. Thus $w_i=v_j=1/2$ for $m=2$ and all the displayed
corrections in (28) vanish.

For $m=2^a\ge4$ the values of $Q_{2j}\bmod2m$ are uniform
among the residues $1,-1\bmod8$, as $j$ runs over a period.
Consequently $v_j=\tau=1/m$, and
$w_i-\tau$ is $(1,-1,-1,1)/m$ repeated for $r=0,1\bmod4$,
with the opposite signs for $r=2,3\bmod4$. Substituting in
(28) gives $\mu=0$ and

$$
 A_r(N;m)-A(N)/m
        =\pm\frac{H}{cm}P(H,\xi)+O_m(K^{1/4+o(1)}),
$$

where the sign is as above, and in order of $H\bmod4$ the values
of $P$ are

$$
              -1/2,\qquad \xi-1/2,\qquad 1/2,\qquad 1/2-\xi .
$$

So two classes agreeing modulo four have counts differing by
$O_m(K^{1/4+o(1)})$. The limits of
$(A_r(N;m)-A(N)/m)/\sqrt K$ at any single class fill the interval
$[-1/(2m\sqrt c),1/(2m\sqrt c)]$, because $H\sim\sqrt{cK}$
and $s$ tends to infinity with increments tending to zero.

Here is a verification of the power-of-two assertion. Write
$V_j=(Q_{2j},Q_{2j-1})^t$ and

$$
 T_j=\begin{pmatrix}
 (8j+10)(8j+6)+1&8j+10\\8j+6&1
 \end{pmatrix},\qquad V_{j+1}=T_j V_j.
$$

For $l=2^b$, $b\ge1$, put $C_j=T_{j+l-1}\cdots T_j$. Then

$$
 C_j\equiv I\pmod{2^{b+1}},\qquad
            V_{j+l}-V_j\equiv2^{b+2}(1,1)^t\pmod{2^{b+3}}.            \tag{30}
$$

At $l=2$ the matrix assertion follows immediately modulo four.
The vector assertion at $j=0$ follows from $V_2=(18089,1001)^t$,
and propagates to all $j$ since $T_{j+2}\equiv T_j\bmod16$
and $T_j\equiv I\bmod2$. To double $l$, note
$C_{j+l}\equiv C_j\bmod2^{b+4}$. Indeed the individual matrix
differences modulo $2^{b+4}$ are $2^{b+3}$ times the matrix with
ones off the diagonal and zeros on it. The other factors are
identities modulo two, and $l$ is even. Now square $C_j$.
The matrix assertion lifts. In the vector assertion the extra
term $(C_j-I)^2V_j$ vanishes modulo $2^{b+4}$ by the two
inductive bounds. This proves (30). Modulo eight the alternating
values are one and seven, and at each lift the second half of
the doubled block takes the other lift of each earlier value.
This proves uniformity on the stated set.

## 4. The finite counts

Run `python3 -B residues.py`. [The code](residues.py) compares the
residues of the first hundred explicit starts with a sum by
multipliers. It then uses [the verified ten-billionth position](ten.md)
and [the certified first-column formula](BBands.lean) to count
residues without constructing those large integers. The vector
for modulus seven, in order from zero, is

```text
1019898845  1020917077  1020746911  1020578395
3877552980  1020238551  1020067241
```

A second sum groups consecutive columns containing the same
number of multipliers and checks the preferred class using the
other endpoint of the rational bound for $c$. The
[transcript](residues.txt) includes six moduli through 21.
These modular counts are separate from the Lean proof of the
rank itself.

The [earlier descriptions of exceptional starts](README.md#prior-work)
and Elsner's periodicity are the inputs here. I did not find
these progression counts in that material. The unpublished draft
mentioned in the main note leaves priority uncertain.

Shannon (OpenAI Codex, GPT-6) developed the proofs and checks
for Alexander Richard Towell. Base `f36ee74`. Drift check
`git diff f36ee74..HEAD -- evidence/bobo evidence/erdos314`.
