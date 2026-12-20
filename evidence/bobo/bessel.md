# A scalar formula for the parity histogram

Alexander Richard Towell · 20 December 2026 UTC

The [four-state recursion](fibers.md#4-exact-histograms) has a
scalar consequence. It identifies the factor that survives after
dividing the generating function by that of a sum of independent
signed fair bits. Both the original denominator and the deformed
histogram are evaluations of classical Bessel polynomials.

## 1. Two short fibers

Use $s_j=(-1)^{j+1}$, $\rho_j=j\bmod2$ and

$$
 X_j=\sum_{i=1}^j s_i b_i,\qquad
 u_j=e^{s_j z},\qquad y=\cosh(z/2),\qquad
 M_j(z)=\prod_{i=1}^j\frac{1+u_i}{2}=e^{\rho_j z/2}y^j.
$$

Let $P_j(b,\eta)$ denote the sum of $e^{z X_j}$ over the even
inputs in a complete positive fiber of state $(b,\eta)$. This is
the polynomial in (9) of [the fiber note](fibers.md) evaluated at
$e^z$. Set

$$
 T_j=P_j(0,0)+P_j(1,0),\qquad
 D_j(b)=P_j(b,1)-P_j(b,0).
$$

The two short fibers together have $Q_j$ even inputs. Formula (9)
gives, with $a=4j+6$,

$$
 \begin{aligned}
 P_{j+1}(b,0)&=u_{j+1}^b\left(\frac a2 T_j+D_j(b)\right),\\
 D_{j+1}(b)&=u_{j+1}^b\left(P_j(1-b,1)-D_j(b)\right).
 \end{aligned}
$$

In the second line add the two values after removing the prefactor.
The result is $T_j$. Since $u_{j+2}u_{j+1}=1$, it is exactly the
extra term needed in the next use of the first line. At the bottom
$D_1(0)=1$ and $D_1(1)=0$. Therefore

$$
 T_0=1,\qquad T_1=3+4e^z,\qquad
 T_{j+1}=(2j+3)(1+u_{j+1})T_j+T_{j-1}.                    \tag{10}
$$

No independence assumption is used.

## 2. A closed formula and its limit

Let $B_m$ be the [Bessel polynomial with argument doubled](ten.md#computing-all-the-digits-by-a-different-formula).
Removing the phase by setting $A_j=e^{-\rho_j z/2}T_j$ gives

$$
 A_{j+1}=(4j+6)yA_j+A_{j-1},\qquad A_0=1,\quad A_{-1}=e^{z/2}.
$$

Both initial conditions and the recurrence agree with

$$
 A_j=\frac{e^{z/2}-e^z}{2}B_{j+1}(y)
       +\frac{e^{z/2}+e^z}{2}(-1)^{j+1}B_{j+1}(-y).
$$

Uniformly on compact subsets of the open strip $|\Im z|<\pi$,

$$
 \frac{T_j}{Q_j M_j(z)}=\Psi(z)+O(1/j),\qquad
 \Psi(z)=e^{1/2}y\left[
        e^{z/2}\cosh\frac1{2y}-e^z\sinh\frac1{2y}
                    \right].                                        \tag{11}
$$

Indeed $y$ stays away from zero there on each compact set. Reverse
the coefficients of $B_m$ and divide by its leading term. One gets

$$
 \frac{m! B_m(y)}{(2m)!\,y^m}
  =\sum_{h=0}^m\frac{(2y)^{-h}}{h!}
                         \prod_{r=0}^{h-1}\frac{2m-2r}{2m-r}
  =e^{1/(2y)}+O(1/m).
$$

The finite product is between zero and one and differs from one by
at most $h^2/m$. The same bound on the difference holds for its
extension by zero after $m$. The exponential series with this extra
quadratic weight converges absolutely. Dividing by the corresponding
estimate for $Q_j=(-1)^{j+1}B_{j+1}(-1)$ proves (11).
The estimate can be differentiated any fixed number of times on
smaller compact sets. For real $z$ the factor is positive, since
$\tanh(1/(2y))<1/(2y)<e^{-z/2}$.

For example, sampling the two short fibers together with the
uniform measure on their even inputs gives

$$
  \mathbb E X_j=\frac{\rho_j}{2}+\frac{3-e}{4}+O(1/j).
$$

Here $\Psi(0)=1$ and $\Psi'(0)=(3-e)/4$. For an arbitrary cutoff
there is one more adjustment from the final bit.

## 3. A sampling interpretation

Tile $1,\ldots,j$ by single sites and adjacent pairs. Give a single
site $i$ weight $a_i$, with $a_1=7$ and $a_i=4i+2$ for $i>1$, and
give a pair weight one. Choose a tiling with probability proportional
to its product of weights. The normalizing sum is $Q_j$ by splitting
on the rightmost tile. At every single site toss an independent fair
bit, except at site one where the probability of one is $4/7$. Add
the signed bits, assigning zero contribution to a pair. By (10)
the resulting integer has exactly the law of $X_j$ on the two short
fibers. This is a statement about the sum. The original bit vector
need not have the law of these auxiliary bits.

For example the chance of a pair at $i,i+1$ is at most
$1/(a_i a_{i+1})$ by replacing it with two single sites. The sum
of these bounds is finite. Thus there is a coupling to the
independent sum with uniformly bounded expected absolute difference.
The factor (11) keeps track of the correction more precisely.

Run `python3 -B law.py`. [The check](law.py) compares every coefficient
of (10) to the four-state computation for $1\le j\le256$. The
four-state computation is also compared with direct enumeration
on 165 small fibers.

## Sources

The polynomial convention is that of
[DLMF 18.34.1](https://dlmf.nist.gov/18.34#E1) at $a=2$. The
denominator recurrence goes back at least to
[Elsner, Theorem 1.1](https://matwbn.icm.edu.pl/ksiazki/cm/cm79/cm79111.pdf#page=2).
The use of alternating bits in (10) concerns the Bobo count.

Shannon (OpenAI Codex, GPT-6) developed this argument for Alexander
Richard Towell. Base `abd7fe9`. Drift check
`git diff abd7fe9..HEAD -- evidence/bobo`.
