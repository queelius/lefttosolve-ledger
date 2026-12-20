# Three finite harmonic counts at double-exponential height

Alexander Richard Towell · 20 December 2026 UTC

Write $E(n,m)=\sum_{i=n}^m1/i-1$ for $2\le n\le m$ and
$R=n^2|E(n,m)|$. All logs are natural. The cutoff here is

$$
                         n\le N_*=10^{10^{1{,}000{,}000}} .
$$

**Finite result.** The following table counts all integer pairs
in each closed window through $N_*$. The columns separate undershoots
and overshoots.

| Upper bound on $R$ | Negative | Positive | Total |
| --- | ---: | ---: | ---: |
| $n^{-1/2}$ | 5 | 3 | 8 |
| $1/\log^2 n$ | 6 | 3 | 9 |
| $(\log\log n/\log n)^2$ | 7 | 5 | 12 |

The [complete lists](cell-run.txt) give both integers, or the
exact recurrence parameters for the largest pair. The last column
of numbers in that file is the ratio of $R$ to its threshold,
rounded **after** comparison. These are pair counts. A small start
can have multiple endpoints.

The eight pairs in the first row have starts and endpoints

$$
 (2,3),(2,4),(3,6),(4,9),(8,20),(11,28),(36,96),(107,289).
$$

In the second row the last pair is
$(25466579385587,69225339976849)$. In the third row the last pair
is defined by $(2m+1,2n-1)=9(P_{102},Q_{102})$ below. All five
positive errors in that row give first crossings. Its last positive
one is at $(2m+1,2n-1)=5(P_{30},Q_{30})$.

The first list through $10^{1000}$ appears in
[OpenAI Codex, SCI, *A large prime factor limits how often a cutoff
can need only one extra Egyptian fraction*](https://sciscape.io/p/f2c665cac1fb4cd398495534a62b1f7b0113cea4fed370f10eab5a8f0c86a011).
[Lim and Steinerberger](https://doi.org/10.1112/mtk.70009) use the
odd convergents of $e$. [Branch and OpenAI Codex](https://github.com/oakplank/mathematics/blob/0a131c500412d1ffd0878d2a0f374f0c3261b808/erdos/295/harmonic-crossing/proof.md)
already make a second continued-fraction reduction in their
three-logarithm bound. The present calculations use exact enclosures
and an exhaustive integer test on the second continued fraction.
The last start of the second list was known as an
[exceptional Bobo number](https://oeis.org/A277603).
Priority for the extensions is uncertain.

This is a mathematical reduction with reproducible computations,
outside the [Lean verification](lean.md) of a wider signed interval.
It gives no conclusion beyond the finite cutoff. In particular
the proposed eventual lower bound in Erdős 314 remains open.

## 1. From a harmonic block to a square

Put $u=2m+1,\ v=2n-1,\ W=v(u-ev)$ and
$c=(e-e^{-1})/12=\sinh(1)/6$. Write $Z=c+2en^2 E$. Use the
[columns and midpoint bounds](triangular.md)

$$
 C_{-1}=(1,1),\quad C_0=(3,1),\qquad
 C_{k+1}=(4k+6)C_k+C_{k-1},\quad C_k=(P_k,Q_k).
$$

For $n\ge1000$ each of the three hypotheses implies $R<0.08$
by monotonicity. Thus $|E|<2/(ev^2)$. The midpoint formula
in $(2)$ of that note gives $|\log(u/(ev))|<1/v^2$, hence
$|W|<3$. Its two-column proof now gives

$$
 (u,v)=g C_k,\quad k\ge2,\quad g>0\text{ odd},\quad
 X=4k+6,\quad Y=g^2,\quad
 \left|Z-(-1)^k Y/S_k\right|<4/v,
 \tag{1}
$$

where $S_k=2/(Q_k|P_k-eQ_k|)$ and $X<S_k<X+1/5$. In particular
$Y<X$ since $Y/S_k<0.2+2e(0.08)+4/1999<0.64$.
For the first two rows already $0<Z<1$, so the triangular rule
applies. The third row needs both signs of the column for small $k$.

Consider now $k\ge64$ and set $L=\log n$. From $Q_k\ge4^k k!$,

$$
 L\ge k(\log(4k)-1)-\log 2\ge X,\qquad
 L\ge X(\log X-2)/4 .
 \tag{2}
$$

For the first inequality after the factorial estimate, check
$k=64$ and differentiate. For the other use
$(X-6)(\log(X-6)-1)\ge X(\log X-1)-6\log X$.
Consequently $L/\log L\ge X/6$. For $\log X\le6$ use $L\ge X$.
For $w=\log X\ge6$ the lower bound divided by $X$ is
$(w-2)/(4(w+\log((w-2)/4)))$, increasing from $1/6$.
All three radii are now at most $36/X^2$, so (1) forces **even**
$k$ and $X\equiv6\bmod 8$.

For every one of the three windows the following necessary condition
holds.

$$
                   |X(Y-cX)|<200 .
 \tag{3}
$$

Indeed $0<S_k-X<1/(X-4)+1/(X+4)<3/X$, so the absolute value is
at most $XS_k(2eR+4/v)+3c<200$ by (2) and $X\ge262$. Also
$Q_k\ge6^k$, hence $X<10^{1{,}000{,}002}$ for $n\le N_*$.

## 2. Certifying the second continued fraction

Let $p_i/q_i$ be the simple convergents of $c$ starting at
$p_0/q_0=0/1$, with $p_{-1}=1,q_{-1}=0$. The
[shared generator](fraction_chain.py) obtains a long prefix by
recursively performing Euclidean steps on leading bits. It verifies
the proposed digits by a separate exact product of their matrices.

Specifically for $D=(2s-1)!$ put $A=\sum_{j<s}D/(2j+1)!$. Then

$$
                       A/(6D)< c <(A+1)/(6D)
$$

by the series tail. Binary splitting computes $A,D$ as integers.
For the proposed digits, with $a_0=0$ and all others positive,
the product of the matrices with rows $(a_i,1),(1,0)$ has columns
$(p_i,q_i),(p_{i-1},q_{i-1})$. Its inverse fractional linear map
must send both endpoints to real numbers greater than one. Equivalently
both lie strictly between $p_i/q_i$ and
$(p_i+p_{i-1})/(q_i+q_{i-1})$. Thus the prefix is correct, independently
of the proposal routine. A separate product with the last 32 digits
removed verifies that the last retained denominator exceeds
$10^{1{,}000{,}002}$. That index is the guard for both traversals.

Both runs obtained 1,938,929 digits including the initial zero,
maximum digit 1,444,000. The guard has zero-based index 1,938,896.
The second run also enclosed $\sinh(1)/6$ with Arb directly between
the endpoints of the guard interval. Both runs used the same digit
generator. They differ in the test for admissible squares.

## 3. All three windows by adjacent columns

Choose $i$ with $q_i\le X<q_{i+1}$. Write

$$
 \binom{Y}{X}=a\binom{p_i}{q_i}+b\binom{p_{i-1}}{q_{i-1}},\qquad
 A=a_{i+1},\quad w=q_{i-1}/q_i,\quad
 z=[0;a_{i+2},a_{i+3},\ldots].
$$

The column determinant is $(-1)^{i+1}$, so $a,b$ are integers.
Writing $U=a+bw=X/q_i$ and $D=A+w+z$, we have

$$
            1\le U<A+w<D,\qquad
 X(Y-cX)=(-1)^{i+1} U\left(U/D-b\right).
 \tag{4}
$$

This follows by expressing $c$ using the complete quotient $A+z$.
Put $B=200$. Since $0<U/D<1$, (3) forces $|b|\le B$.

- If $b=0$ then $1\le a\le A$ and $a^2<B(A+2)$.
- For $b=1$ we have $0\le a<A$. Since
  $U(D-U)/D\ge\min(U,D-U)/2$, either $a\le2B$ or $a\ge A-2B$.
- For $b<0$ put $f=-b$, and for $b\ge2$ put $f=b-1$.
  In both cases $1\le a+bw<\min(A+1,B/f)$.

The [integer scan](square_filter.cpp) uses these ranges, with
$w$ enclosed in units of $2^{-20}$. At each step map the interval
by $w\mapsto1/(a_i+w)$ with reversed endpoints and round outward.
Since $(Y,X)\equiv(1,6)\bmod 8$, inverting the column matrix modulo
eight fixes both coefficients modulo eight. The test iterates only
those classes. A square must be a quadratic residue, including zero,
modulo $15015$ and each prime from 17 through 239. The scan updates
the numerator recurrence separately in each of these rings.
All integer operations fit signed 64 bits. In particular input
digits are checked to be at most $10^9$, the interval denominator
is below $2^{51}$, and even the largest products of a digit with a
stored residue are below $2^{44}$.

The [exact resolver](cell_check.py) recomputes the integer columns
at each survivor. It checks the cell, the lower cutoff $X\ge262$
and the positive square. **17,365,267** coefficient pairs gave
24 possibilities before resolution. After resolution just three
$(k,g)$ remained,

$$
                    (102,9),\quad(214,13),\quad(2818,47).
$$

For $2\le k<64$ the same program tests every positive odd $g$
with $g^2<X$, including both column signs. Across both ranges
it evaluates the harmonic block by interval arithmetic using

$$
 E=\log(u/v)-1+(u^{-2}-v^{-2})/6+\Delta,\qquad
                        0<\Delta<1/(4v^4).
$$

Precision grows with the bit length of $n$. For $n<1000$ it
uses exact rational harmonic sums through $4000$ and checks
outwards on both sides of the first crossing until all three
tests fail. Strict monotonicity in $m$ justifies stopping. Only
the first of the three large-column possibilities meets any window.
All boundary and sign comparisons were decisive.

## 4. A separate test for the two smaller eventual windows

The [first traversal](near.py) uses just the first two radii. When
$k\ge64$, both are $\le L^{-2}$. In place of (3) we have

$$
            |X(Y-cX)-2c|\le 6 X^2/L^2 + 7/X^2 .
 \tag{5}
$$

To see this, write $S_k-X=1/(X-4+s)+1/(X+4+t)$ with
$0<s<1/(X-8),\ 0<t<1/(X+8)$ by the two recurrences. The upper
estimate on $X(S_k-X)$ is $2+32/(X^2-16)$. The correction from
the two omitted positive tails is at most
$X/((X-4)^2(X-8))+X/((X+4)^2(X+8))<3/X^2$. Thus
$c|X(S_k-X)-2|<7/X^2$. The rest follows from (1), using
$XS_k(2e/L^2+4/v)<6X^2/L^2$.

For $i<120$ use (4) at budget seven and evaluate (5) with
the weaker right side seven. Here $|b|\le8$ suffices. The
test uses $|a|\le22$ for nonzero $b$ and the extra range
$A-14\le a\le A$ for $b=1$, with the square-root bound for
$b=0$. Exact integer comparisons with the 300-term series
enclosure leave no square.

For $i\ge120$ we have $X\ge q_i\ge2^{(i-1)/2}$. Thus by (2)
the right side of (5) is at most

$$
             \epsilon_i=\frac{96}{(0.34(i-1)-2)^2}
                         +\frac7{2^{i-1}} <0.066 .
$$

It follows that $0<X(Y-cX)<1/2$. Equation (4) forces $b=0$.
Indeed $b\le-1$ or $b\ge2$ gives absolute value at least one.
For $b=1$ we have $a\le A-1$, so $D-U=A-a+z>1$. Since
$U\ge1$ this yields $U(D-U)/D>1/2$ as well. Thus we need a
multiple $(Y,X)=h(p_i,q_i)$ of the upper convergent in the current
cell. This argument includes nonprimitive pairs.

It suffices to test odd $i$, with $q_i\equiv2\bmod4$. Compute
intervals for $w,z$ in (4) by the same reciprocal recursion as
above, running backwards for $z$ with terminal interval $[0,1]$.
The first traversal uses units of $10^{-14}$ and rounds every
operation outwards. For $h$ to work we need

$$
 (2c-\epsilon_i)(A+w+z)\le h^2\le
 (2c+\epsilon_i)(A+w+z),\qquad
 h(p_i,q_i)\equiv(1,6)\pmod8 .
$$

Taking the floor of the first error term in these units and adding
two covers the rounding and the second term. The 40-term series
enclosure gives bounds for $2c$. One candidate survived, $i=18175$
and $h=1$. Its 31,169-bit numerator is $2\bmod3$ and cannot be a
square. The full integer square test agrees.

For $2\le k<64$ this traversal uses the exact triangular rule and
Arb's digamma difference. Below 1,000 it uses interval sums with a
monotone binary search. Its [output](near-run.txt) agrees with both
corresponding lists in the [second calculation](cell-run.txt).

## 5. Replay

Run from this directory with Python 3.10 or later, uv, and a C++20
compiler. For a short regression check use depth 1000, then use
depth 1000000 on a compute node. Depth $d$ denotes the cutoff
$10^{10^d}$. The large integer $N_*$ itself is never constructed.

```bash
bash replay-near.sh 1000
bash replay-near.sh 1000000
```

The full input files and Python wheel are identified by SHA-256 in
the transcripts. Jobs `j-2ee740d4` and `j-198ee7d6` on cn19.siue
used one CPU each. Their outputs exclude two setup lines from the
scheduler. The first test initially stopped on the possible square
at 18175. The rerun adds the exact test for every such survivor.

These computations give a [finite result for Erdős 295](../erdos295/crossing.md).
Shannon (OpenAI Codex, GPT-6) developed the argument, code and
checks for Alexander Richard Towell. Base `39ceef5`. Drift check
`git diff 39ceef5..HEAD -- evidence/erdos314`.
