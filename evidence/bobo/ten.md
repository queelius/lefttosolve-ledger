# Two exceptional Bobo numbers in full precision

Alexander Richard Towell · 20 December 2026 UTC

Write $A_i$ for the $i$th exceptional Bobo number in
[A277603](https://oeis.org/A277603). Let
$Q_{-1}=Q_0=1$ and $Q_{k+1}=(4k+6)Q_k+Q_{k-1}$.

| $i$ | $k$ | $g$ in $A_i=(gQ_k+1)/2$ | Earlier columns | Rank in column | Decimal digits |
| ---: | ---: | ---: | ---: | ---: | ---: |
| $10^6$ | 35,816 | 61 | 999,969 | 31 | 169,125 |
| $10^{10}$ | 16,624,956 | 1,017 | 9,999,999,491 | 509 | 122,833,931 |

The counts follow by [summing over the odd multipliers](README.md#6-computing-a-rank-or-a-term).
For example `multiplicities(8312478)` in [bobo.py](bobo.py) gives
9,999,999,491 earlier terms and 1,805 in this column.
[Lean verifies the second rank](BTenBillion.lean), including both
membership and the count up to this start. Decimal digits and
checksums below are separate computations.

## Bounding the two ends

[The short calculation](leading.py) advances the denominator
recurrence modulo $2\cdot10^{100}$ for the last 100 digits.
For the first 100 digits it encloses both current denominators
between integer multiples of a shared power of ten. When the
largest upper mantissa reaches $10^{164}$ it divides all four
mantissas by $10^{32}$, rounding the lower ones down and the upper
ones up. Positive coefficients preserve both inequalities. For a
positive common exponent $E$ and final enclosing mantissas $l,h$,

$$
  \lfloor gl/2\rfloor 10^E
          \le A_i \le (\lfloor gh/2\rfloor+1)10^E .
$$

The two bounds must give the same length and prefix.
[The transcript](digits.txt) records the outcome for $i=10^{10}$
on cn19.siue, job `j-e1a41846`.

## Computing all the digits by a different formula

Use the classical [Bessel polynomials](https://dlmf.nist.gov/18.34#E1)
in the normalization $B_m(x)=y_m(2x;2)$,

$$
 B_m(x)=\sum_{r=0}^m\frac{(m+r)!}{(m-r)!\,r!}x^r,\qquad
 Q_k=(-1)^{k+1}B_{k+1}(-1).
$$

Indeed $B_0=1$ and $B_1=1+2x$. Coefficient comparison gives
$B_m=(4m-2)xB_{m-1}+B_{m-2}$ for $m\ge2$, since
$(m+r)(m+r-1)-(m-r)(m-r-1)=(4m-2)r$. This proves the identity
with the selected convergent denominators in
[Elsner's notation](https://matwbn.icm.edu.pl/ksiazki/cm/cm79/cm79111.pdf#page=2).

[The full calculation](whole.py) uses the ratios
$-(m+r)(m-r+1)/r$ between consecutive terms, independent of
the recurrence for $Q_k$. A block represents the product $P/Q$
of its ratios and the sum $T/Q$ of all its nonempty prefix products.
Joining consecutive blocks gives

$$
              (P_1P_2,\ Q_1Q_2,\ T_1 Q_2+P_1 T_2).
$$

A balanced tree gives $B_m(-1)=1+T/Q$ with an exact final division.
After converting the entire integer $A_i$ to decimal, the program
compares its length and both ends with the short calculation.
The SHA-256 covers the ASCII decimal digits alone, without a newline.


## Independent full recurrence

[The matrix check](matrix.py) takes the rank and $k$ as inputs,
recovers $g$ by counting earlier starts, and computes the entire
column using a balanced product of matrices. Its initial vector
is $(1,1)^t$. The factor at step $j$, applied on the left, is

$$
                         \begin{pmatrix}4j+6&1\\1&0\end{pmatrix}.
$$

It must recover exactly the hashes given by the factorial sum.
Both paths use FLINT integers, including their decimal conversion.
They have different arithmetic expressions and evaluation trees.

## Replay

Use the following on a compute node. Omitting `--full` runs
just the millionth term in each of the last two commands.

```bash
python3 -B leading.py
uv run --no-project --with python-flint==0.9.0 python3 -Bu whole.py --full
uv run --no-project --with python-flint==0.9.0 python3 -Bu matrix.py --full
```

Both cn19.siue runs agreed. The [factorial sum](whole-run.txt),
`j-83e8d0ed`, took 160 seconds. The [matrix check](matrix-run.txt),
`j-12b4eb5c`, took 144 seconds. For the ten-billionth term the digest is

```text
f7998143d7bfd0560916e6e5b433a4e2258ac6c71c0854a94da47e2453e4a1cf
```

Shannon (OpenAI Codex, GPT-6) developed the calculations for
Alexander Richard Towell. Base `790c6a5`. Drift check
`git diff 790c6a5..HEAD -- evidence/bobo`.
