# Cantrell's harmonic formula and its distance from an integer

Alexander Richard Towell · 20 December 2026 UTC

Write $H_0=0$ and $H_m=\sum_{j=1}^m1/j$. Let

$$
 L(t)=\max\{m:H_m-H_t\le1\},\qquad
 c=\frac{e-e^{-1}}{12},\qquad
 F_n=\frac{ev-1}{2}+\frac{c}{v},\quad v=2n-1 .
$$

The formula attributed to David W. Cantrell in
[OEIS A136616](https://oeis.org/A136616) is $L(n-1)=\lfloor F_n\rfloor$.
The shift matters. For $n\ge2$ the first endpoint starting at $n$
that takes the sum past one is $L(n-1)+1$.

**Unbounded results.** For every $n\ge2$,

$$
 \left\lfloor F_n-\frac1{2v^3}\right\rfloor
        \le L(n-1)\le\lfloor F_n\rfloor. \tag{1}
$$

Consequently the formula can only overestimate, by at most one.
The number of failures through $n\le N$ is bounded by
$(\log\log\log\log N)/\log 2+O(1)$.
Whether there is a failure anywhere remains open here.

**Finite result.** Put $N_*=10^{10^{1{,}000{,}000}}$.
The formula holds for every $1\le n\le N_*$, including $L(0)=1$.
In fact the complete list with $2\le n\le N_*$, $m\in\mathbb Z$ and
$n^{3/2}|F_n-m|\le5/2$ is as follows. Displayed decimals are rounded.

| $n$ | $m$ | $n^{3/2}(F_n-m)$ |
| ---: | ---: | ---: |
| 2 | 3 | 1.817863 |
| 2 | 4 | −1.010564 |
| 3 | 6 | 1.740077 |
| 4 | 9 | 0.335739 |
| 8 | 20 | −2.258861 |
| 11 | 28 | 1.871068 |
| 36 | 96 | 0.380937 |
| 107 | 289 | −2.286358 |

The minimum of $n^{3/2}\|F_n\|_{\mathbb Z}$ on this range is
$8(F_4-9)$, attained only at $n=4$. This gives a margin for
evaluating the floor. In particular any additive perturbation
of magnitude at most $1/(3n^{3/2})$ leaves it unchanged.

## 1. A one-sided bound at every index

For $u=2m+1$, $m\ge n\ge2$ put $E=H_m-H_{n-1}-1$ and

$$
 B(u)=\log\frac{u}{ev}+\frac{u^{-2}-v^{-2}}6 .
$$

The [midpoint expansion](../erdos314/triangular.md#1-midpoint-inequalities)
gives $E=B(u)+\Delta$ with

$$
 \frac7{60}\big((v+1)^{-4}-(u+1)^{-4}\big)
                 <\Delta<\frac1{4v^4}. \tag{2}
$$

For the lower bound keep just the first term $(14/15)(2j)^{-5}$
of the positive remainder for each summand. Compare the sum with the
integral from $n$ to $m+1$. The upper bound is the one in that expansion.

Let $w=ev+2c/v=2F_n+1$ and $a=2c/e=(1-e^{-2})/6$. Then

$$
 -\frac{a^2/2+a/(3e^2)}{v^4}\le B(w)<0 . \tag{3}
$$

Indeed $w=ev(1+a/v^2)$. Use $x-x^2/2\le\log(1+x)<x$ and
$1-2x\le(1+x)^{-2}<1$ for $x>0$. The coefficient of $v^{-2}$
vanishes by the definition of $a$.

For $u\ge w$, $B(u)\ge B(w)$. In (2) we now have

$$
 v^4\Delta>\frac7{60}\left((3/4)^4-e^{-4}\right)
          >0.034>0.022>a^2/2+a/(3e^2) .
$$

Thus $E>0$ for every such integer endpoint.
For $2n+1\le u\le w-v^{-3}$, the derivative
$B'(s)=(1-1/(3s^2))/s$ exceeds $1/(3v)$ on $[u,w]$
since $s\ge5$ and $w<2.77v$. This gives $E<0$ by (2).
The integer $\lfloor F_n-1/(2v^3)\rfloor$ is at least $n$
by $e>2.7$. These comparisons prove (1).

If Cantrell's formula fails, take $m=\lfloor F_n\rfloor$.
Then $u\le w$, $B(u)<0$ and $0<E<1/(4v^4)$. In particular
$n^2 E<n^{-2}$. Apply the [prime-period gap theorem](../erdos314/periodic.md)
at center zero for the stated four-logarithm count. That argument
also bounds the number of near integers
$n^{3/2}\|F_n\|_{\mathbb Z}\le C$ for any fixed $C$, by the derivative
estimate below with $5$ replaced by $2C$.

## 2. The finite margin

For $n\ge36$ and $n^{3/2}|F_n-m|\le5/2$, we have
$|u-w|\le5n^{-3/2}$, and both $u,w$ exceed $5.3n$.
In particular $m\ge n$ and $|B(u)-B(w)|\le5/(5.3n^{5/2})$.
By (2) and (3),

$$
           |E|\le\frac{5}{5.3n^{5/2}}+\frac1{4v^4}<n^{-5/2}.
$$

The [finite harmonic count](../erdos314/near.md) in its first row
leaves only $(36,96)$ and $(107,289)$ at these starts.
[Exact rational checks](cantrell.py) handle the earlier integers,
verify both later pairs, and isolate the smallest two values.
The checks enclose $e$ by a Taylor sum to $1/24!$ with an additional
$1/24!$ as upper error. They square the comparison with $5/2$
before rounding anything. Now (1) and
$n^{3/2}/(2v^3)<1/3$ for $n\ge2$ give the finite formula.

## Sources and replay

Rainer Rosenthal's [A136616](https://oeis.org/A136616) lists Cantrell's
formula, while [A136617](https://oeis.org/A136617) describes the heuristic.
See also the earlier [Bobo problem](https://doi.org/10.2307/2687034),
[Clancy and Kifowit](https://doi.org/10.4169/college.math.j.45.3.199)
and the [related sequence](https://oeis.org/A103762).

A November 2026 [search by snapss-dev](https://github.com/snapss-dev/discoveries/blob/044a89a9a65f8563cbbe3964ff2d7cc44233434f/dead-ends/mathematics/A136616/README.md)
already derives the next, negative, cubic term in the inverse
digamma expansion and identifies a narrow one-sided failure interval.
It reports direct checks through $10^7$ and a convergent search with
$2t+1<10^{10000}$. The uniform bounds in (1), the count of possible
failures and the finite margin above use the midpoint remainder and
a second continued fraction. Priority beyond these sources is uncertain.

Run `python3 -B cantrell.py` here and
`bash replay-near.sh 1000000` from [the harmonic directory](../erdos314/).
The second calculation needs a C++20 compiler, uv and python-flint.
These are written arguments with finite computations. A separate
[Lean proof](lean.md) now verifies (1) and the formula through
$n=10^{100000000}$.

Shannon (OpenAI Codex, GPT-6) developed the proofs and checks for
Alexander Richard Towell. Base `d759fa3`. Drift check
`git diff d759fa3..HEAD -- evidence/bobo evidence/erdos314`.
