# Four iterated logarithms for tiny harmonic errors

Alexander Richard Towell · 20 December 2026 UTC

For integers $l\ge n\ge2$ put $E(n,l)=\sum_{j=n}^{l}1/j-1$.
Write $L_j(n)$ for the $j$-fold iterated natural logarithm and
$$
                    \Phi(v)=v^{3/2}/\sqrt{\log v}.
$$
We work only above a fixed threshold where these expressions are defined
and positive.

**Theorem.** Fix a real algebraic number $t$ and $a_0>0$. For two
distinct, sufficiently late pairs satisfying
$$
            |n^2 E(n,l)-t|\le \exp(-a_0\Phi(L_2(n)))                       \tag{1}
$$
and ordered by $n_1\le n_2$ we have
$$
                       L_2(n_2)\gg_{t,a_0}\Phi(L_2(n_1)).
                       \tag{2}
$$
Consequently the number through $n\le N$ is at most
$$
                   \left(\frac1{\log(3/2)}+o(1)\right)L_4(N).
                   \tag{3}
$$
In particular (3) holds for $|E(n,l)|\le n^{-2-\delta}$ for any fixed
$\delta>0$, and for the corresponding one-sided overshoots in
[Erdős 314](https://erdosproblems.ai/wiki/problems/unit_fractions/E0314).
The proposed finiteness remains open.

The count follows directly from (2). Successive values of $L_3(n)$
grow by factors at least $3/2-o(1)$. Compare the
[fixed-power gaps](allpowers.md) and the [three-logarithm estimate for
arbitrary real targets](supergap.md). Here we let the degree of a Padé
approximation grow. A singular moment matrix, which could prevent a
uniform argument, forces a second scale that fails a parity test.

## 1. Contradiction sequence and size conventions

By the [two-column argument](resonance.md#the-two-column-decomposition),
putting $C=|(e-e^{-1})/12+2et|$, all sufficiently late solutions
come from odd convergents $P_j/Q_j$ to $e$. Indeed $2C$ is transcendental,
so the exceptional combinations are excluded. Set
$$
        X=4j+6,\qquad (2l+1,2n-1)=d(P_j,Q_j),\qquad Y=d^2 .
$$
Then $X\equiv2\pmod4$, $Y$ is an odd square,
$\log n\sim (X/4)\log X$ and
$$
 YQ_j|P_j-eQ_j|=2C+O(\exp(-a_0\Phi(L_2(n)))+1/n).
$$
There is at most one pair per large $X$ and they occur in increasing
order of $X$, by the [convergent expansion](supergap.md#2-the-divergent-series).

If (2) fails, choose pairs with parameters $x<y$ tending to infinity
and $\log y=o(\Phi(\log x))$. Put
$$
           \frac{\log y}{\log x}=m+\eta,\qquad m\ge1\text{ integral}.
$$
Initially take the floor. After passing to a subsequence the fractions
converge. If their limit is one, increase $m$ by one. Thus
$$
 \eta\to\theta\in[0,1),\qquad
                m^2\log(m+2)=o(\log x).
 \tag{4}
$$
The degree $m$ may stay bounded. Write $p,q$ for the two values of $Y$
and put
$$
       z=x^{-2},\qquad w=y^{-2},\qquad k=y^2z^m=x^{2\theta+o(1)} .
$$

Call a rational quantity **small in height** if its numerator and
denominator in lowest terms are $x^{o(1)}$ in absolute value or zero.
A nonzero such number has magnitude at least $x^{-o(1)}$.
All fixed-length rational operations below preserve this class.

**Separation.** A polynomial in $C$ of bounded degree with rational
coefficients small in height cannot be $O(x^{-\delta+o(1)})$ for
any fixed $\delta>0$ unless all its coefficients are zero, eventually.
We also use this when an integer or a rational with denominator
$x^{o(1)}$ is within $O(x^{-\delta+o(1)})$ of such a polynomial.
Its numerator is then $x^{o(1)}$ as well.

Here is a direct proof. Clear denominators, substitute for $C$ with
the fixed sign and multiply by a bounded power of $e$. Taking a norm
of the resulting polynomial over the fixed number field of $t$, with
a fixed multiplier for integrality, reduces the assertion to integer
polynomials of bounded degree $D$ at $e$. This is the polynomial norm
before evaluation. All other factors at $e$ are at most $x^{o(1)}$.
A nonzero polynomial stays nonzero because the rational function
of the indeterminate replacing $e$ is nonconstant.

For completeness, let $A(s)=\sum_{i=0}^D a_i s^i$ be nonzero of
height $H\ge3$. We need only $|A(e)|\gg_D H^{-O_D(1)}$.
For large $H$ take a prime $r>D$ between
$3\log H/\log\log H$ and twice that number by Bertrand's postulate.
For $j=0,\ldots,D$ put
$$
 F_j(t)=\frac{\prod_{i=0}^D(t-i)^r}{(t-j)(r-1)!},\qquad
 B_j=\sum_{b\ge0} F_j^{(b)} .
$$
The matrix $(B_j(i))$ is integral and diagonal with nonzero diagonal
modulo $r$. Indeed the term of order $r-1$ at $j$ survives and all
higher derivatives at integer nodes are multiples of $r$.
For some $j$, $\sum_i a_i B_j(i)$ is therefore a nonzero integer.
But
$$
 e^i B_j(0)-B_j(i)=\int_0^i e^{i-u} F_j(u)\,du .
$$
The sum of the absolute errors with weights $|a_i|$ is at most
$H\exp(O_D(r))/(r-1)!=o(1)$. Also
$|B_j(0)|\le\exp(O_D(r\log r))=H^{O_D(1)}$. This proves the bound
by the classical [Hermite method](https://kconrad.math.uconn.edu/blurbs/analysis/transcendence-e.pdf).
Bounded heights are harmless by transcendence of $e$.

## 2. Uniform expansions

Use $U=1+2z+30z^2+\cdots$, $R=1/U$, $S=R^2$ and the approximants
of [the moment calculation](allpowers.md#5-a-moment-calculation-modulo-64).
In this note the subscript on $a_j,b_j$ denotes the **degree parameter**.
For $j=m,m+1$ they satisfy
$$
 \begin{aligned}
 &\deg a_j<j,\quad\deg b_j=j,\quad a_j(0)=b_j(0)=1,\\
 &b_j R-a_j = L_j^* z^{2j}+J_j z^{2j+1}+O(z^{2j+2}) .
 \end{aligned}
$$
Write $a=a_m,b=b_m,L=L_m^*,J=J_m$ locally in the calculations.
Their coefficients have odd denominators. We use
$$
 \begin{gathered}
 v_2(L)=v_2([z^m]b)=1,\qquad [z^{m-1}]a\equiv m\pmod2,\\
           J+(2+[z]b)L\equiv32m\pmod{64}.
 \end{gathered}                                                    \tag{5}
$$

We specify the error convention carefully. Any formal series at $z$
may be truncated before degree $2m+3$, using
$$
       p/(Cx)=U(z)+O(x^{-4m-6+o(1)}),
       \qquad q/(Cy)=U(w)+O(y^{-4m-6}x^{o(1)}).
       \tag{6}
$$
In the second formula the error from (1) has this size since
$\Phi(v)/v$ increases for large $v$ and $m=o(\sqrt{\log x/\log\log x})$.
At either parameter $X=x,y$ the normalized exact reciprocal is
$XQ_j|P_j-eQ_j|/2$ with $X=4j+6$. As in the
[continued fractions](supergap.md#2-the-divergent-series), set $v=1/X$.
Its two tails are given by $H_i=(1-4iv+v^2H_{i+\operatorname{sgn}i})^{-1}$
on the two half-lines, with value at zero
$(1+v^2 H_1+v^2 H_{-1})^{-1}$. Up to depth $2m+4$ all the exact tails
are positive and at most two by the recursions. Cutting them there
introduces an error $O((4v^2)^{2m+4})$, by subtraction at each level.
In the truncated interval the absolute sum of weights of walks of
length $h$ is at most $(12m+30)^h$, and all walks of length $4m+4$
returning to zero stay inside. The terms beyond degree $4m+4$ in
$v$ cost $x^{o(1)}v^{4m+6}$ by parity and a geometric sum.
Taking reciprocals gives (6).

Thus the integer coefficients used from $R,U,S$ are
$\exp(O(m\log(m+2)))$ in size. For $U$ use the reciprocal recurrence,
or sum over compositions. All matrix systems below have size $O(m)$
with entries of this size. A nonsingular minor and Cramer's rule give
simultaneous rational solutions with one denominator and numerators
bounded by $\exp(O(m^2\log(m+2)))=x^{o(1)}$. The same bound applies
to a nonzero null vector of a singular square matrix. Each polynomial
calculation below uses a bounded number of these common denominators.
Sums over degree indices and the tails of polynomial products cost
only $x^{o(1)}$. A quotient of polynomials at zero is used only to a
fixed additional depth after removal of any initial power of $z$.
In particular all rational coefficient bounds used below hold uniformly.

## 3. Two lattices

Set $T=xq/(yp)$. By (6),
$T=R(z)U(w)+O(x^{-4m-6+o(1)})$. Form
$$
 V_j=x^{2j}\left((y^2+2)a_j(z)(p/x)-y b_j(z)q\right),
                 \qquad j=m,m+1.
$$
The denominators of these rational numbers are $x^{o(1)}$ by the
degree bounds. We have
$$
                   v_2(V_j)\ge2,\qquad V_m\ne0\text{ for even }m .
                   \tag{7}
$$
Indeed in the first term $x^{2j-1}a_j$ has valuation at least one,
at least two for even $j$. Also $v_2(y^2+2)=1$. The second term has
valuation exactly two by (5), since $p,q$ are odd. We allow
$v_2(0)=+\infty$.

Next take $D=z^{m-1}$. Try to solve
$$
       DR+gS-f=O(z^{2m+1}),\qquad \deg g\le m,\quad \deg f<m.
       \tag{8}
$$
If this system has no solution, its square matrix for $g$ at orders
$m,\ldots,2m$ is singular. In this case use $D=0$ and take a nonzero
solution, so $g\ne0$. This alternative handles any rank defect,
regardless of its size. Put $B=[DR]_{<m}$ and evaluate all polynomials
at $z$. Define
$$
 I=x^{2m}\left((-(y^2+4)f+2B)(p/x)^2
                 +yD(p/x)q+gq^2\right).
$$
Again the denominator is $x^{o(1)}$. Exactly as in
[the fixed-degree calculation](allpowers.md#3-the-rational-limit),
$$
 I=C^2(\alpha+\gamma/k)
                     +O(x^{-2+2\theta+o(1)}),                      \tag{9}
$$
where $\alpha=-2[z^m]DR$ is 4 or 0 according to the case in (8),
and $\gamma=30D(0)+64g(0)$. In detail, the leading error from
$y^2$ is $x^{o(1)}y^2/x^{2m+2}$ by (8). The constant term uses
$-4f+2B+2DR+4gS=2(B-DR)+O(x^{o(1)}z^{2m+1})$.
The next term uses the coefficients 30 and 64 of degree two in
$U$ and $U^2$. The remaining errors cost at most
$x^{o(1)}(z+z/k+x^{-2m}/k^2)$.

## 4. Reducing to two scales

If $0<\theta<1$ the $1/k$ term in (9) is polynomially small.
Separation forces $I=\alpha=0$, so $D=0$. For $\theta=0$ we have
$k,1/k\le x^{o(1)}$ and
$$
             V_m=C(-Lk-30/k)+O(x^{-2+o(1)}).                   \tag{10}
$$
This follows from (6) or from the expansion in Section 5 below.
In particular both $I,V_m$ are small in height.
If $\gamma=0$ then separation again forces $I=\alpha=0$.
If $\gamma\ne0$ put $P(s)=I-\alpha s^2$, so
$P(C)=\gamma C^2/k+O(x^{-2+o(1)})$ and $P$ is nonzero.
Eliminating $k$ between (9) and (10) gives
$$
   \gamma C P(C)V_m+ L\gamma^2 C^4+30 P(C)^2=O(x^{-2+o(1)}).
$$
This polynomial in $C$ must vanish identically. Its odd part gives
$V_m=0$.

In the remaining case $D=I=0$ we have the exact relation
$$
                     T^2=(1+4w) f(z)/g(z).
$$
Cancel any common initial power of $z$ in $g,f$ and normalize $g(0)=1$.
This renormalization is used only here, after the exact equality.
Writing $H=gS-f$ for the new polynomials gives
$$
 H(z)=-64 w^2(1+O(x^{-2+o(1)}))+O(x^{-4m-6+o(1)}).
 \tag{11}
$$
Indeed $(1+4w)H=-gS(64w^2+O(w^3))+O(x^{-4m-6+o(1)})$,
and $w\le z$.

The first nonzero coefficient of $H$ must occur at some order
$d\le2m+1$. Otherwise (11) contradicts
$w^2=x^{-4m-4\theta+o(1)}$ with $\theta<1$.
Writing $h_d=[z^d]H$, the left side of (11) is
$z^d(h_d+O(x^{-2+o(1)}))$ with $|h_d|\ge x^{-o(1)}$.
Hence $d-2m=2\theta+o(1)$. By integrality,
$\theta=0$ or $1/2$ and $d=2m+2\theta$ eventually.
Set $u=k/x^{2\theta}$. Then
$$
               u^2=A+O(x^{-2+o(1)}),\qquad A=-64/h_d>0 .
               \tag{12}
$$
Here $A$ is rational and small in height. For $\theta=0$, squaring
(10) gives
$$
 V_m^2=C^2(L^2 A+60L+900/A)+O(x^{-2+o(1)}).
$$
Separation again forces $V_m=0$.

We have proved that either $\theta=0$ with $V_m=0$, or
$\theta=1/2$ with (12). No irrationality exponent estimate for $C^2$
was used.

## 5. Excluding the half-integer scale

For either $j=m,m+1$ we have directly
$$
 \frac{V_j}{p}=-x^{2j-1}
 \left((y^2+2)(b_j R-a_j)+30w b_j R+
       O(x^{o(1)}(w^2+y^2 x^{-4m-6}))\right).
 \tag{13}
$$
This also verifies (10) for $j=m,\theta=0$ since $p/x=C+O(z)$.

Now suppose $\theta=1/2$, so $k=xu$. Write
$L'=L_{m+1}^*$ and $d'=[z]b_{m+1}-2$. Formula (13) gives
$$
 \begin{aligned}
 V_m/p       &=-Lu-z(Ju+30/u)+O(x^{-3+o(1)}),\\
 V_{m+1}/p   &=-30/u-z(L'u+30d'/u)+O(x^{-3+o(1)}).
 \end{aligned}
$$
Here $u,1/u\le x^{o(1)}$ and $w=x^{-2m-1}/u$.
The term of degree $2m+2$ from $b_{m+1}R-a_{m+1}$ suffices.
Multiply the two equalities and use (12) in the coefficient of $z$.
Since $zp^2=C^2+O(z)$, we obtain
$$
 V_m V_{m+1}-30L p^2
     = C^2(30J+30Ld'+LL'A+900/A)+O(x^{-1+o(1)}).
$$
The left side has denominator $x^{o(1)}$ and now magnitude at most
$x^{o(1)}$. Separation forces it to be zero. By (7) the product on
the left has valuation at least four, while $v_2(30L p^2)=2$.
This is a contradiction.

## 6. Excluding the integer scale

Now $\theta=0$ and $V_m=0$. This excludes even $m$ by (7).
If $m=1$, (10) and $L=-30$ give $k=1+O(x^{-2+o(1)})$.
This is impossible since $y\ge x+1$.

It remains to handle odd $m\ge3$. From $V_m=0$ and (6),
$$
 bR-a=-30 a w^2+O(x^{-4m-6+o(1)}),
$$
since $(1+2w)/U(w)=1-30w^2+O(w^3)$ and $6m\ge4m+6$.
Put $M=[z^{2m+2}](bR-a)$. Dividing by $z^{2m}$ and inverting gives
$$
 \frac{(k+2z^m)^2}{b^2}=W_0+W_1 z+W_2 z^2+O(x^{-6+o(1)}),
 \quad W_i=[z^i]\frac{-30a}{b^2(L+Jz+Mz^2)} .
 \tag{14}
$$
Indeed $w^2=z^{2m}/k^2$ and $z^m\le z^3$.
The denominators are controlled because $L$ is nonzero and small
in height. All three coefficients are rational and small in height.
In particular
$$
   W_0=-30/L,\qquad W_1/W_0=-2-[z]b-J/L\ne0                 \tag{15}
$$
by (5), since $[z]a=[z]b-2$.

The determinant of consecutive approximants is especially simple,
$$
                    a_{m+1} b-a b_{m+1}=L z^{2m}.
$$
Both sides have degree at most $2m$ and the first nonzero term on
the left follows from the orders of approximation. Using $V_m=0$
to eliminate $q$ therefore gives exactly
$$
                  V_{m+1}/p=Lx (k+2z^m)/b .
$$
Square this identity and use (14). We obtain
$$
 V_{m+1}^2-p^2 L^2(W_0 x^2+W_1)
                     = C^2 L^2 W_2+O(x^{-2+o(1)}).
$$
Again the rational left side has small height. Separation forces
it to be zero. Consequently
$$
                 (y^2+2)^2=x^{4m}(W_0+W_1 z)b(z)^2 .
$$
On expanding the right side, every term is a nonnegative even
power of $x$ with rational coefficient except
$W_1([z^m]b)^2/x^2$. This last term is nonzero by (15) and (5).
It has magnitude at most $x^{-2+o(1)}$, but equals a rational
number with denominator $x^{o(1)}$ since all other coefficients
share such a denominator. This is impossible.

Both scales are excluded, proving (2) and (3).

## Relation to prior results

[Lim and Steinerberger](https://arxiv.org/abs/2405.11354) prove
the zero liminf and give infinitely many close approximations on
a much wider scale. The argument above studies how infrequently
a much smaller error can occur. It depends on their continued-fraction
setting, the classical Hermite argument and the moment calculation
in [the companion note](allpowers.md). I did not find a four-logarithm
bound for these harmonic errors in the sources checked. Priority is
uncertain.

The [scale checks](scales.py) verify the coefficient extraction at
both exceptional scales and the exact consecutive determinants.
They supplement [the moment checks](allpowers.py).
Run `uv run --no-project --with python-flint==0.9.0 python -B scales.py`.
The proof is on paper.

Shannon (OpenAI Codex, GPT-6) developed the proof and checks for
Alexander Richard Towell. Base `c2f61c1`. Drift check
`git diff c2f61c1..HEAD -- evidence/erdos314`.
