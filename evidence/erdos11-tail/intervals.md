# Unions of congruence classes in an interval

This lemma supplies the uniform estimate in the [lower tail calculation](rates.md). It applies to arbitrary unions, including overlapping classes and repeated moduli. The comparison uses the theorem of [Bazzi](https://doi.org/10.1137/070691954) on disjunctive normal forms. See also [Razborov, Theorem 1](https://people.cs.uchicago.edu/~razborov/files/bazzi.pdf#page=2).

**Interval lemma.** Fix $A>0$. For some $c_A>0$, if $z\ge 2$ and $\log z\le c_A(\log r)^{1/3}$, then for any union $U$ of residue classes of positive moduli at most $z$ and any $r$ consecutive integers $I$,

$$
\left|\frac{\#(U\cap I)}r-\operatorname{dens}(U)\right|\ll_A z^{-A}.
$$

Here $\operatorname{dens}$ means the fraction over a common period. The period may greatly exceed $r$. There is no requirement that the moduli be coprime.

## Encode the prime powers

Take $z$ large. For each prime $p\le z$ write $Q_p=p^{e_p}$ for its largest power at most $z$. First take an integer $x$ uniformly over a full period of $\prod Q_p$. The residues $x\bmod Q_p$ are independent uniforms. Encode the base-$p$ digits $a_{p,j}$ of each, **least significant first**, as

$$
u_p=\sum_{j=0}^{e_p-1}a_{p,j}p^{-j-1}+V_p/Q_p,
$$

where the $V_p$ are auxiliary independent uniforms on $[0,1)$, independent of $x$. These $u_p$ are independent uniforms on $[0,1)$. A condition on $x\bmod p^j$ specifies membership in one half-open interval of length $p^{-j}$. Thus a class modulo $d\le z$ requires one such test for each distinct prime dividing $d$.

Keep the first $B=\lceil(A+6)\log_2 z\rceil$ binary digits of each $u_p$. In the period model their joint law $\nu$ is uniform on $N=B\,\pi(z)$ bits. For each interval test we can round inwards or outwards to the grid of mesh $2^{-B}$, giving lower and upper tests. Their difference has probability at most $2^{1-B}$. There are at most $\sum_{d\le z}d\le z^2$ distinct residue classes and at most $\log_2 z$ tests per class. The corresponding Boolean bounds $F_-\le\mathbf1_U\le F_+$ satisfy

$$
\mathbb E_\nu(F_+-F_-)\ll z^{-A}.
$$

A grid interval is a disjoint union of at most $2B+1$ dyadic intervals, each specified by a bit prefix. This follows by taking maximal dyadic subintervals, at most two of each length. A single class therefore gives a disjunction of at most $(2B+1)^{\omega(d)}$ conjunctions of bit literals, by distributing intersections over unions. Since $(\omega(d)+1)!\le d$, we have $\omega(d)=O(\log z/\log\log z)$ uniformly for $d\le z$. Both bounds are disjunctive normal forms with at most $z^{O_A(1)}$ terms.

## Compare the two distributions of bits

Take $x$ uniform on $I$ instead and repeat the randomization. Write $\mu$ for the resulting law of the bits. For any $k$ coordinates of the bits, the necessary residues involve at most $k$ distinct primes. Their distribution has sum of absolute differences at most $z^k/r$ from the period distribution, by counting the classes modulo the product of the corresponding $Q_p$. Randomization cannot increase that distance.

For completeness, the following correction permits using the theorem for **exact** independence. For each nonempty set $S$ of at most $k$ bits set $\chi_S(b)=(-1)^{\sum_{i\in S}b_i}$ and $a_S=\mathbb E_\mu\chi_S$. Then

$$
\delta=\sum_{1\le |S|\le k}|a_S|\le (N+1)^k z^k/r .
$$

If $f=d\mu/d\nu$, the new density

$$
f'=\frac{f+\delta-\sum_{1\le |S|\le k}a_S\chi_S}{1+\delta}
$$

is nonnegative and integrates to one. Its law is within total variation $\delta$ of $\mu$, since it retains a fraction $1/(1+\delta)$ of $\mu$. By orthogonality all nonconstant Walsh coefficients through degree $k$ vanish. This is exactly uniformity on every set of at most $k$ coordinates, as seen by expanding indicators of prescribed bits.

Bazzi's theorem bounds the bias of an $m$-term disjunctive normal form under such a distribution by $m^{O(1)}\exp(-\Omega(\sqrt{k}))$. Take $k=\lceil C_A(\log z)^2\rceil$ with $C_A$ sufficiently large for bias at most $z^{-A}$. We have $\delta\le\exp(O_A((\log z)^3))/r\le z^{-A}$ if $c_A$ is sufficiently small. Both Boolean bounds now have expectations within $O_A(z^{-A})$ of their period expectations, proving the lemma by comparison. Bounded values of $z$ are absorbed into the implicit constant.

An immediate consequence is that for any fixed $B_0>0$, union densities for moduli up to $(\log r)^{B_0}$ are reproduced on every length-$r$ interval with error $O_{A,B_0}((\log r)^{-A})$ for every fixed $A>0$. One can apply the lemma at the larger cutoff $\exp(c_1(\log r)^{1/3})$.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6). Written proof, 20 December 2026 UTC.
