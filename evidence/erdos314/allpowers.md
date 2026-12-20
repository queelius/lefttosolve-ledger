# A gap of every prescribed power for harmonic overshoots

Alexander Richard Towell · 20 December 2026 UTC

Write $E(n,l)=\sum_{j=n}^l1/j-1$, with $l\ge n\ge2$.
Fix a positive integer $m$, a constant $M>0$ and a real exponent $A\ge4m+2$.
For any two sufficiently late solutions of
$$
                 |n^2 E(n,l)|\le M (\log n)^{-A}
                 \tag{1}
$$
write $x<y$ for the two convergent parameters $X=4k+6$ of the
[first note](README.md#1-the-relevant-convergents). Then
$$
                         y\gg_{m,M,C} x^{m+1}.                       \tag{2}
$$

In particular the number through $n\le N$ is at most
$$
        \left(\frac{1}{\log(m+1)}+o(1)\right)\log\log\log N .
$$
Indeed $X\ll\log N$ and successive values of $\log X$ grow by a
factor of at least $m+1-o(1)$. The result gives an explicit choice
of logarithmic saving for **every** power. It gives no numerical
threshold for $x$. For some small powers the
[finite systems](pairs.md) need a smaller saving.

The same conclusion holds with $n^2E(n,l)-t$ in place of $n^2 E(n,l)$
if
$$
 C=\left|(e-e^{-1})/12+2et\right|
 \quad\text{is transcendental and}\quad \mu(C^2)=2 .
$$
Here $\mu$ denotes the irrationality exponent. In particular this holds
for every rational $t$ by transcendence of $e$ and
[Fischler–Rivoal](https://arxiv.org/abs/2312.12043).
For arbitrary real centers the [all-orders argument](supergap.md)
works without this hypothesis, with an unspecified saving.

## 1. The input and the obstruction

By [the odd-convergent reduction](supergap.md#1-dividing-out-a-common-factor),
a sufficiently late solution gives a parameter $X\equiv2\pmod4$ and
a positive odd square $Y$, with
$$
       \frac{Y}{CX}=\sum_{j=0}^{2m+1} U_j X^{-2j}
                             +o(X^{-4m-2}).
       \tag{3}
$$
The little-oh at the endpoint follows from
$\log n\sim (X/4)\log X$. The original center gives
$C=(e-e^{-1})/12$. In general $2C$ cannot be a multiple of four,
so the exceptional fixed combinations of two columns are excluded.
The parameters are distinct and ordered with $n$. Put
$$
 U(z)=1+2z+30z^2+\cdots,\quad R=1/U,\quad S=R^2,
 \quad R_j=[z^j]R .
$$
These are rational formal series from the
[continued fractions](supergap.md#2-the-divergent-series).
Each use at a small positive argument means the corresponding
fixed truncation, with the error in (3).

We prove (2) by induction. Suppose there are infinitely many solutions
and a sequence of pairs with $x\to\infty$ and $y=o(x^{m+1})$.
Write $p,q$ for the two odd squares and set
$$
 z=x^{-2},\qquad w=y^{-2},\qquad k=y^2 z^m .
$$
The preceding case gives $k\gg1$. When $m=1$ this follows from $y>x$.
In that case $k$ cannot tend to 1. In fact the rational slopes
$p/x,q/y$ decrease strictly for large distinct integer arguments by
(3), since the main correction $2C/X^2$ changes by at least a
constant times $x^{-3}$. But $py-qx$ would tend to zero if $y/x\to1$.

The proof first traps $k$ at a rational limit. Two integer expressions
then vanish exactly. For even $m$ one equality is incompatible with
parity. For odd $m>1$ we use a family of further equalities to determine
the next coefficient of a rational approximation to $R$. A congruence
modulo 64 contradicts this coefficient.

## 2. Two rational approximants

There are polynomials $a,b\in\mathbb Q[z]$ with
$$
 \deg a<m,\quad \deg b=m,\quad b(0)=1,\quad
 bR-a=L z^{2m}+J z^{2m+1}+O(z^{2m+2}) .
 \tag{4}
$$
We need the following precise facts, proved in Section 5. Write
$b_j=[z^j]b$ and similarly for $a$. All their coefficients have odd
denominator. The polynomials are coprime, and
$$
 v_2(L)=v_2(b_m)=1,\qquad a_{m-1}\equiv m\pmod2,\qquad
       L(b_1+2)+J\equiv 32m\pmod{64}.
 \tag{5}
$$
Here and below congruences with odd denominators are in the
localization of the integers at 2. For $m=1$ we have $b=1+2z$,
$a=1$ and $L=-30$.

We also need invertibility of the rational matrix
$$
                    ([z^{i+j}]S)_{0\le i,j\le m}.
                    \tag{6}
$$
This follows from the existence of infinitely many solutions to (1).
Otherwise there are polynomials $g\ne0,f$ of degrees at most $m,m-1$
such that $gS-f=O(z^{2m+1})$. If $h$ is the order of $g$ at zero,
then $h\le m-1$ and $f$ has the same order. Along the solutions
with $z=X^{-2}$,
$$
 \left|C^2-\frac{Y^2 f(z)}{X^2 g(z)}\right|
                          \ll X^{-4m-2+2h}.
$$
To see the denominator bound, write $f_0=f/z^h,g_0=g/z^h$.
Then the quotient on the right is
$Y^2 X^{2m-2h-2} f_0(z)/(X^{2m-2h}g_0(z))$. Both numerator and
denominator are integral after a fixed common multiplier.
Thus the rational denominator is $O(X^{2m-2h})$. This contradicts
$\mu(C^2)=2$.

By (6) there are polynomials $G,P$ of degrees at most $m,m-1$
with $G(0)=1$ and $GS-P=O(z^{2m})$. Indeed, first prescribe the
coefficients at orders $m,\dots,2m$ of $GS$ to be $0,\dots,0,1$.
If the constant term of $G$ were zero, division by $z^h$ in the
preceding argument with $h\ge1$ would give error $O(X^{-4m+2h})$,
still a contradiction. Now normalize. In particular $P(0)=1$.

## 3. The rational limit

For every polynomial $D$ of degree below $m$ solve
$$
 DR+gS-f=O(z^{2m+1}),\qquad \deg g\le m,\quad\deg f<m ,
 \qquad B=[DR]_{<m}.                                      \tag{7}
$$
Here $[\,]_{<j}$ means truncation before degree $j$. The matrix of
the equations of orders $m,\ldots,2m$ for $g$, in reverse coefficient
order, is (6). Consider
$$
 I_D=x^{2m}\left(\big(-(y^2+4)f+2B\big)(p/x)^2
              +yD(p/x)q+gq^2\right).
$$
It belongs to a fixed rational lattice, by the degree bounds.
Expanding at $w$ and then at $z$ gives
$$
 I_D/C^2=-2[z^m]DR+\frac{30D(0)+64g(0)}{k}+o(1).
 \tag{8}
$$
Indeed, after taking out $x^{2m}U(z)^2$ as well as $C^2$, the
coefficient of $y^2$ is $DR+gS-f$. Its contribution is
$O(y^2/x^{2m+2})=o(1)$. The constant term is
$-4f+2B+2DR+4gS=2(B-DR)+O(z^{2m+1})$. The term in $w$
uses $[w^2]U(w)^2=64$. The remaining contribution is
$O(x^{2m}w^2)+o(1)=o(1)$ by the lower bound on $k$ and (3).

Take $D=z^{m-1}$. The first term on the right of (8) is 4.
As $C^2$ is irrational, $k$ cannot be unbounded. After passing to a
subsequence $k\to K>0$ and $I_D$ is constant, say $\lambda\in\mathbb Q$.
Thus $K$ lies in $\mathbb Q(C^2)$, since
$\lambda=C^2(4+\gamma/K)$ for a rational $\gamma$.

Next consider a linear expression in the odd squares,
$$
 V=x^{2m}\left((y^2+2)a(p/x)-y b q\right).
$$
Again this is in a fixed rational lattice. Equations (3) and (4) give
$$
                        V\longrightarrow C(-LK-30/K).
 \tag{9}
$$
In fact $aU-b=-U(bR-a)$ and the coefficient of $w^2$ in $U(w)$
is 30. The rational limit in (9) lies in $C\mathbb Q(C^2)$.
Its only rational element is zero, by transcendence of $C$
(or send $C$ to $-C$). Thus $V=0$ eventually and $K^2=-30/L$.
An algebraic element of $\mathbb Q(C^2)$ is rational, so $K$
is rational. For $m=1$ this gives $K=1$, already excluded.

Now every $I_D$ used in (8) is eventually zero, since its limit is a
rational multiple of $C^2$. The same holds when $D=B=0$ and
$(g,f)=(G,P)$. Indeed the extra term in this case has limit
$C^2 K[z^{2m}]GS$. Only finitely many choices are needed.

## 4. The exact identities

For even $m$, use $V=0$. Since $v_2(x)=v_2(y)=1$, the right side of
$$
           (y^2+2) x^{2m-1}a(z)p=y x^{2m}b(z)q
$$
has valuation exactly two by (5). The left side has valuation at
least three since $a_{m-1}$ is even. This is impossible.

Suppose $m\ge3$ is odd. Set $T=xq/(yp)$. The equality for $(G,P)$
says $T^2=(1+4w)P/G$. In each of the two equalities $I_D=0$
for $D=z^{m-2},z^{m-1}$ use this to get
$$
 y^2 D T G=(y^2+4)[DGR]_{<2m}-2G[DR]_{<m}.             \tag{10}
$$
In fact $fG-gP=[DGR]_{<2m}$ by (7) and the degree bounds.
Subtract $z$ times the first equality from the second. Only the
truncation endpoints remain. Thus
$$
          (y^2+4) z^m [z^{m+1}]GR = 2G R_1 .
$$
The coefficient on the left cannot vanish since $R_1=-2$.
Taking a limit identifies the constant, so
$$
                       (y^2+4)z^m=K G(z).
$$
Also $V=0$ gives $T=(1+2w)a/b$. Substituting in $T^2=(1+4w)P/G$
and clearing denominators gives
$$
             (G-2z^m/K)^2 a^2=(G-4z^m/K)P b^2 .
$$
This holds identically as a polynomial since it holds at infinitely
many distinct $z$. Coprimality and $\deg b=m$ force $G-2z^m/K=b$,
using the constant terms. In particular
$$
                   w=z^m/(K b-2z^m).
$$

Return to $V=0$, now using (3) through degree $2m+1$. It gives
$$
 \begin{aligned}
 bR-a&=a\left(\frac{1+2w}{U(w)}-1\right)+o(z^{2m+1})\\
     &=-\frac{30}{K^2}z^{2m}\frac{a(z)}{b(z)^2}+o(z^{2m+1}).
 \end{aligned}
$$
Here $w^3=O(z^{3m})=o(z^{2m+1})$. Comparing coefficients forces
$J/L=a_1-2b_1=-2-b_1$, since $a_1=b_1-2$.
This contradicts the last congruence of (5) for odd $m$.
The induction is complete.

## 5. A moment calculation modulo 64

### The moments

Let $\ell$ be the rational functional on polynomials in $t$ given by
$\ell(t^j)=R_j$. Compare it with
$\ell_0(t^j)=(-1)^j\binom{2j}j$. We claim
$$
 R_j\equiv(-1)^j\binom{2j}j+32\left({\bf1}_{j=2}+{\bf1}_{j=3}\right)
                                      \pmod{64}.        \tag{11}
$$

To see this, give a walk on the integers weight 1 for each up step,
$-1$ for each down step and $4i$ for a stationary step at $i$.
The sum of weights of returns from zero to zero at length $2j$ is $R_j$.
Indeed give each step a factor $v$ and decompose at first returns.
The generating series at zero is
$$
       \left(1+ v^2 H_1(v)+v^2 H_{-1}(v)\right)^{-1},
$$
where the outward half-line return series satisfy
$H_i=(1-4iv+v^2 H_{i+\operatorname{sgn} i})^{-1}$.
Thus $vH_1=B(1/v)$, $vH_{-1}=-B(-1/v)$ in the notation of the
[formal phase](supergap.md#2-the-divergent-series).
This is exactly $R(v^2)$. Everything here holds coefficientwise.

With no stationary steps the weight sum is $\ell_0(t^j)$.
At even length a return has an even number of stationary steps.
Four or more give zero modulo 64. To insert two, start with a
bridge of length $l=2n=2j-2$, having heights $h_i$. For $n\ge1$
the mean of $h_i h_k$ over bridges for $0\le i\le k\le l$ is
$i(l-k)/(l-1)$. This follows by exchangeability of the steps, whose
pairwise product has mean $-1/(l-1)$ because their sum vanishes.
Summing over $i\le k$ gives $l(l+1)(l+2)/24$, including both insertions
at the same height. The contribution is therefore
$$
             16(-1)^n\binom{2n}n\frac{(2n)(2n+1)(2n+2)}{24}.
$$
For $n=0$ both steps have zero weight. For $n=1,2$ the expression
is 32 modulo 64. For $n\ge3$ the valuation after removing 16 is
$s_2(n)+v_2(n)+v_2(n+1)-1\ge2$, by the factorial valuation formula.
Here $s_2$ counts ones in base two. If $s_2(n)=1$ then $4\mid n$.
This proves (11).

### Orthogonal polynomials

The functional $\ell_0$ extracts the constant term after
$t=u+u^{-1}-2$. Let $C_0(t)=1$ and
$C_j(t)=u^j+u^{-j}$ for $j\ge1$. These are monic integer polynomials,
orthogonal for $\ell_0$ with squared norms $1,2,2,\ldots$.
For $j\ge1$ we have $C_j(0)=2$ and $C'_j(0)=j^2$, by expansion
at $u=1$.

The moment matrix of $\ell$ on $C_0,\ldots,C_{m-1}$ is this diagonal
matrix plus a multiple of 32. Dividing every row after the first by
two gives the identity modulo 16. This scaled matrix has inverse with odd denominators. There is a unique monic
$\Pi_m$ of degree $m$ orthogonal to degrees below $m$ for $\ell$,
and $\Pi_m=C_m+16D_m$ with $D_m$ of degree below $m$ and coefficients
of odd denominator. This holds for every positive $m$.

Put $b(z)=z^m\Pi_m(1/z)$ and $a=[bR]_{<m}$.
Orthogonality gives (4), with
$$
 L=\ell(t^m\Pi_m)=\ell(\Pi_m^2),\qquad
 J=\ell(t^{m+1}\Pi_m).
$$
Thus $L\equiv2\pmod{32}$ and $b_m\equiv2\pmod{16}$.
Also $a_{m-1}\equiv b_{m-1}\equiv m^2\pmod2$ by (11).
A common factor of positive degree $h$ in $a,b$ could be canceled,
giving a rational approximation of type $(m-h-1,m-h)$ of order
at least $2m$. Reversing the reduced denominator would give a nonzero
polynomial of degree $m-h$ orthogonal to degrees through $m-h$.
Invertibility just proved rules this out.

Finally
$$
          J+(b_1+2)L=\ell\left((t+2)\Pi_m^2\right).
$$
In this expression we can replace $\Pi_m$ by $C_m$ modulo 64.
The cross term is 32 times $\ell((t+2)C_mD_m)$, which is even by
(11) and $C_m(0)=2$. The $\ell_0$ value on $(t+2)C_m^2$ is zero
by constant terms. Modulo two, $(t+2)C_m^2$ has coefficient zero
at $t^2$ and $m^4$ at $t^3$. Equation (11) now gives
$J+(b_1+2)L\equiv32m\pmod{64}$, completing (5).

## Provenance and checks

The underlying reduction is due to
[Lim and Steinerberger](https://doi.org/10.1112/mtk.70009).
The moment and orthogonality techniques are classical. The new step
in this argument is to force the exceptional scale $y\asymp x^m$
onto an exact polynomial relation and test its next coefficient
against the two stationary steps in (11). I found no earlier proof
of (2) for this problem. Priority remains uncertain. The conjectured
finiteness in [Erdős 314](https://erdosproblems.ai/wiki/problems/unit_fractions/E0314)
remains open.

Run `uv run --no-project --with python-flint==0.9.0 python -B allpowers.py`
for exact checks by independent continuants and return weights. The proof
above does not depend on a finite rank computation.

Shannon (OpenAI Codex, GPT-6) developed the proof and checks for
Alexander Richard Towell. Base `366eb8a`. Drift check
`git diff 366eb8a..HEAD -- evidence/erdos314`.
