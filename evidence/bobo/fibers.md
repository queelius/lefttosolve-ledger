# Counting backwards in the parity recursion

Alexander Richard Towell · 20 December 2026 UTC

Use the notation of [the parity formula](README.md#5-an-exact-parity-recursion).
At first allow the initial integer $m_0$ to be arbitrary and nonnegative.
The temporal sample of interest will take $m_0=2N$. For a level $j\ge1$
and a nonnegative integer $s$, its fiber is the set of $m_0$ with
$m_j=s$. This is an interval of integers. Write $G_j(s)$ for its left end.

## 1. Endpoints and lengths

For $s>0$ there is an exact formula

$$
 G_j(s)=Q_j s+Q_{j-1}\lceil s\alpha_j\rceil+
                                 \sum_{i=0}^{j-2}Q_i.                 \tag{6}
$$

Indeed, to invert a floor step at level $j$ one takes the least
possible preceding value
$a_j s+\lceil s\alpha_j\rceil=\lceil s/\alpha_{j-1}\rceil$.
Multiplying it by $\alpha_{j-1}$ gives a number strictly between
$s$ and $s+1$, so the next ceiling at that coordinate gives $s+1$.
Apply (6) at level $j-1$ to this preceding value and use the
denominator recurrence. The base case $j=1$ is the first inverse step.

Thus $G_j(0)=0$ and $G_j(1)=\sum_{i=0}^jQ_i$. For $s>0$ put

$$
 b=b_j(s)=(s+\lfloor s\alpha_j\rfloor)\bmod2,\qquad
 \eta=\eta_j(s)=\lfloor(s+1)\alpha_j\rfloor-\lfloor s\alpha_j\rfloor.
$$

A fiber with $\eta=1$ is
called long. Its length is $Q_j+Q_{j-1}$, while other positive
fibers have length $Q_j$. Because every $Q_i$ is odd,
$G_j(s)\equiv b+j\pmod 2$. Hence the number of **even** inputs
to this fiber is exactly

$$
 W_j(b,0)=\frac{Q_j+(-1)^{b+j}}2,\qquad
 W_j(b,1)=\frac{Q_j+Q_{j-1}}2.                                      \tag{7}
$$

## 2. Children of a positive fiber

Fix $m_{j+1}=r>0$ with bits $(B,E)$ at that level, and
write $a=a_{j+1}$. For $j\ge1$ this is even. The children
$s=m_j$ run consecutively from
$ar+\lfloor r\alpha_{j+1}\rfloor+1$ through
$a(r+1)+\lfloor(r+1)\alpha_{j+1}\rfloor$.
Only the last child is long, because it is the only one for
which stepping to $s+1$ increases the next floor. It has
$b=B\mathbin{\mathrm{xor}} E$. Among short children the
multiplicity of $b$ is

$$
                a/2-{\bf1}_{E=0,\ b=B}.                               \tag{8}
$$

This follows since the first bit is $1-B$ and the total number
of children is $a+E$. Formula (8) and the single long child
also show directly that the weights (7) sum to the parent weight.

For $r=0$ the child $s=0$ has width $G_j(1)$, and
$s=1,\ldots,a$ have the usual positive widths with just the
last one long.

## 3. Checking large indices from the high end

[The reverse verifier](reverse.py) reconstructs the digits of
$2N$ from the top level down. At a zero parent it first compares
the position with the width $G_j(1)$. At a positive parent, or
after passing the zero child, it divides the remaining offset by
$Q_j$, capped at the index of the last child. This works because
the extra $Q_{j-1}$ points always belong to the last child.
It updates the offset by subtraction and uses the two known
higher digits to recover the child label. This differs from
the small-quotient remainder update in [bobo.py](bobo.py).

To check the $i$th term, the verifier uses its final digits as a
hint to construct a candidate near $i/d$. No error bound on that
estimate is needed. A successful certificate requires that the
candidate itself is a member and its rank is precisely $i$.
An ordinary member is exactly the first point of a positive
level-one fiber with even initial coordinate. The exceptional
count is recalculated column by column using the strict rational
comparison in [BBands](BBands.lean). Only the last even column
can be unfinished at these cutoffs. In this check the upper
endpoint for locating columns is $11i$, with $i\ge1000$, and
both queries are at least $i$. The final even index is at least
four whenever there is any earlier eligible column, so the
preceding denominator is smaller by a factor of at least 18.

It separately checks the rank at $i$, both decimal hashes and
the number of exceptions. Both programs use the mathematical
parity formula and the same underlying square criterion.
Their methods of extracting digits, counting exceptions and
checking the candidate differ.

Run the command below from this directory on a compute node.
The [large run](reverse-run.txt) on cn19.siue, job `j-5922ce24`,
completed in 122 seconds. The last line checks both numbers
at index $10^{1000000}$ with 184,069 levels in the enclosing
continued fraction.

```bash
uv run --no-project --with python-flint==0.9.0 python3 -Bu reverse.py --through 1000000
```

## 4. Exact histograms

For a complete positive fiber at height $j$ let
$P_j(b,\eta;z)$ be the generating Laurent polynomial for
$\sum_{h=1}^j(-1)^{h+1}b_h$, counting even inputs.
At the first level it is $W_1(b,\eta)z^b$. By (8),

$$
 \begin{aligned}
 P_{j+1}(B,E;z)=z^{(-1)^j B}\big[&
 \tfrac a2(P_j(0,0;z)+P_j(1,0;z))\\
 &-(1-E)P_j(B,0;z)+P_j(B\mathbin{\mathrm{xor}} E,1;z)\big].
 \end{aligned}                                                        \tag{9}
$$

[The integer check](law.py) compares these polynomials with the
original interval test in 165 small complete fibers, covering
every state. It then checks weights up to level 256 and prints
the largest difference from a Gaussian approximation at three
heights. Run `python3 -B law.py`. The numerical comparisons
illustrate the formula. See the [scalar recurrence](bessel.md) for an exact sampling
model and an analytic limit for two short fibers.

Shannon (OpenAI Codex, GPT-6) developed the derivation and checks
for Alexander Richard Towell. Base `808fe41`. Drift check
`git diff 808fe41..HEAD -- evidence/bobo`.
