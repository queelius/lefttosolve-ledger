# Certified Upper Bound $p_c^{\mathrm{site}}(\mathbb{Z}^3) \le 849/2000 = 0.4245$

**Claimed enclosure:**
$$p_c^{\mathrm{site}}(\mathbb{Z}^3) \in \left[\frac{1261}{5000},\,\frac{849}{2000}\right] = [0.2522,\, 0.4245].$$

- **New contribution (upper bound):** $p_c^{\mathrm{site}}(\mathbb{Z}^3) \le 849/2000 = 0.4245$, certified from scratch by `run.py` in exact scaled-integer arithmetic via a 6-link $3 \times 3 \times 3$ full-union block renormalization bootstrap starting from Campanino–Russo's theorem $p_c^{\mathrm{site}}(\mathbb{Z}^3) < 1/2$.
- **Lower bound (literature baseline):** $p_c^{\mathrm{site}}(\mathbb{Z}^3) > 1261/5000 = 0.2522$, established by Georgakopoulos and Panagiotis (*Combin. Probab. Comput.* 32 (2023), 912–955; arXiv:2107.06272, eq. (16)) using Barequet and Shalah's upper bound $\lambda_3 < 9.3835$ on the growth constant of polycubes.

---

## 1. Mathematical Theorem & Renormalization Coupling

Partition $\mathbb{Z}^3$ into pairwise disjoint $3 \times 3 \times 3$ blocks $B_v = 3v + \{0,1,2\}^3$ ($v \in \mathbb{Z}^3$). For each block $B_v$ entered across one of its 6 faces (canonicalized by a cube isometry to the $x=0$ face) with nonempty entry mask $U \subseteq \{0,1,2\}^2$, let $\omega \in \{0,1\}^{27}$ be i.i.d. $\mathrm{Bern}(p)$ site states on $B_v$. Define the **full union** $\mathcal{U}(U, \omega)$ to be the union of all open nearest-neighbor connected components inside $B_v$ that intersect $\{0\} \times U$.

Let $E_0, E_1, E_2, E_3, E_4 \subseteq \{0,1,2\}^2$ be the traces of $\mathcal{U}(U, \omega)$ on the 5 remaining faces of $B_v$ (face $0$: opposite face $x=2$; faces $1,2,3,4$: lateral faces $y=0, y=2, z=0, z=2$). Under the dihedral symmetry group $D_4$ of the entry face, the 512 subsets of $\{0,1,2\}^2$ partition into $102$ equivalence classes $c(m) \in \{0, 1, \dots, 101\}$ with $c(\emptyset) = 0$.

### Link Condition ($p \to q$)

Fix an integer denominator $D = 2048 = 2^{11}$, a vector of rational activation targets $r_c = R[c]/D \in [0,1]$ ($c = 0, \dots, 101$, with $R[0] = 0$), a $D_4$-equivariant entry-pattern map $\mathrm{pat}(U)$ (either $P=1$ isotropic, or $P=9$ given by the center-of-mass sign skew $(\mathrm{sgn}(\#(y=0)-\#(y=2)),\,\mathrm{sgn}(\#(z=0)-\#(z=2))) \in \{-1,0,1\}^2$, which has 3 $D_4$-orbits), $D_4$-equivariant nonnegative integer score weights $v_{\mathrm{pat}}(x)$ ($x \in \{0,1\}^5$, $v_{\mathrm{pat}}(0) = 0$), and thresholds $\tau[c] \in \{1, \dots, \mathrm{SM}\}$.

Given $(U, \omega)$, let $c_f = c(E_f)$ for $f = 0, \dots, 4$, and define the exact rational 5-face activation-product distribution
$$\pi(x; \omega) = \prod_{f=0}^4 r_{c_f}^{x_f}(1 - r_{c_f})^{1 - x_f}, \qquad x \in \{0,1\}^5,$$
and the deterministic rounded integer score
$$S(U, \omega) = \left\lfloor \frac{1}{2^{55}}\left(\sum_{x \in \{0,1\}^5} v_{\mathrm{pat}(U)}(x)\, 2^{55}\pi(x;\omega) + 2^{54}\right)\right\rfloor.$$
Define the raw activation event $A(U) = \{S(U, \omega) \ge \tau[c(U)]\}$. Note that $v_{\mathrm{pat}}(0) = 0$ and $\tau[c] \ge 1$ imply that $A(U)$ occurs only when at least one exit face is nonempty (hence $\mathcal{U}(U,\omega) \neq \emptyset$).

**Theorem (One-Step Bootstrap).** Suppose for fixed rationals $0 < p < q \le 1/2$:
1. *(Root activation)* $r_{c(\{0,1,2\}^2)} = R[\mathrm{cid}[511]]/D \ge q$.
2. *(Activation mass)* For every active class $c \in \{1,\dots,101\}$ with $R[c] > 0$,
   $$\mathbb{P}_p(A(U_c)) \ge \frac{R[c]}{D}.$$
3. *(Strassen stochastic domination)* For every active class $c$ with $R[c] > 0$, the conditional 5-face offspring law
   $$\mu_c(x) = \frac{\mathbb{E}_p[\mathbf{1}_{A(U_c)}\,\pi(x; \omega)]}{\mathbb{P}_p(A(U_c))}, \qquad x \in \{0,1\}^5,$$
   stochastically dominates $\nu_q = \mathrm{Bern}(q)^5$; equivalently, by Strassen's theorem,
   $$\mu_c(E) \ge \nu_q(E) \quad \text{for every nontrivial increasing subset } E \subseteq \{0,1\}^5 \text{ (all } 7{,}579 \text{ such events)}.$$

Then $\theta(q) > 0 \implies \theta(p) > 0$.

**Proof sketch.** Perform a standard dynamic breadth-first exploration of blocks $B_v$ ($v \in \mathbb{Z}^3$) starting from the root block $B_0$ with full entry mask $U_0 = \{0,1,2\}^2$ (a finite 9-site seed $\{0\} \times \{0,1,2\}^2$). For each newly encountered block $B_v$ with entry mask $U_v$ of class $c$, independently thin $A(U_v)$ by an auxiliary Bernoulli coin of probability $(R[c]/D)/\mathbb{P}_p(A(U_v)) \in (0,1]$ to obtain a thinned event $\tilde{A}_v \subseteq A(U_v)$ with exact probability $R[c]/D$ and unchanged conditional law $\mathbb{P}_p(\,\cdot \mid \tilde{A}_v) = \mathbb{P}_p(\,\cdot \mid A(U_v))$.

When an active block $B_v$ is popped from the queue, reveal $\omega_v$ conditioned on $\tilde{A}_v$, giving exit classes $(c_0, \dots, c_4)$. For each of the 5 neighbors $w_f$ of $v$ in $\mathbb{Z}^3$: if $w_f$ has not yet been tested, reveal *only* the binary indicator $X_f = \mathbf{1}(\tilde{A}_{w_f})$ (not the internal sites of $B_{w_f}$); if $w_f$ was already tested earlier, attach a dummy independent $\mathrm{Bern}(R[c_f]/D)$ coin $X_f$. Because the untested neighbor blocks are pairwise disjoint and previously unrevealed, conditional on $\omega_v$ the indicators $(X_0, \dots, X_4)$ are mutually independent $\mathrm{Bern}(R[c_f]/D)$, so averaging over $\omega_v \mid \tilde{A}_v$ yields exact law $\mu_c$. By Condition 3 and Strassen's theorem, $(X_0, \dots, X_4)$ couples monotonically above i.i.d. $(Y_0, \dots, Y_4) \sim \mathrm{Bern}(q)^5$ independent of the past; restricting to unexplored neighbors preserves i.i.d. $\mathrm{Bern}(q)$ and leaves every newly queued block conditioned strictly on $\tilde{A}_{w_f}$, independent of everything else. By Condition 1, the root block itself activates with probability $\ge q$. Thus the active-block cluster stochastically dominates the open cluster of $0$ in $\mathrm{Bern}(q)$ site percolation on $\mathbb{Z}^3$. Since every exit mask $E_f$ of an active block lies in the full union $\mathcal{U}(U_v, \omega_v)$ and connects inside $B_v$ to $U_v$, an infinite active-block cluster implies an infinite open path starting from the finite 9-site seed $\{0\}\times\{0,1,2\}^2$, whence $\theta(p) > 0$. $\square$

---

## 2. The 6-Link Certified Chain

Chaining 6 verified links from Campanino–Russo's theorem $\theta(1/2) > 0$ yields $\theta(849/2000) > 0$, hence $p_c^{\mathrm{site}}(\mathbb{Z}^3) \le 849/2000 = 0.4245$:

| Link | Pattern split | $p \to q$ | Root $R[\mathrm{root}]/D$ | Min $R$-margin | Min Dedekind margin | Max $p$-err | Max $\mu$-err |
|---:|---:|---|---:|---:|---:|---:|---:|
| 0 | $P=1$ (isotropic) | $23/50 \to 1/2$ (`0.4600 -> 0.5000`) | `0.9541` | `2.4e-5` | `2.5e-5` | `2.1e-6` | `3.1e-6` |
| 1 | $P=1$ (isotropic) | $11/25 \to 23/50$ (`0.4400 -> 0.4600`) | `0.8828` | `2.0e-5` | `9.7e-5` | `2.0e-6` | `3.0e-6` |
| 2 | $P=1$ (isotropic) | $433/1000 \to 11/25$ (`0.4330 -> 0.4400`) | `0.8789` | `2.4e-5` | `4.5e-5` | `2.0e-6` | `3.0e-6` |
| 3 | $P=9$ (3 $D_4$-orbits) | $107/250 \to 433/1000$ (`0.4280 -> 0.4330`) | `0.8491` | `2.9e-5` | `1.8e-5` | `2.1e-6` | `3.1e-6` |
| 4 | $P=9$ (3 $D_4$-orbits) | $851/2000 \to 107/250$ (`0.4255 -> 0.4280`) | `0.8179` | `2.0e-5` | `7.0e-5` | `2.1e-6` | `3.1e-6` |
| 5 | $P=9$ (3 $D_4$-orbits) | $849/2000 \to 851/2000$ (`0.4245 -> 0.4255`) | `0.7930` | `2.1e-5` | `2.4e-5` | `2.1e-6` | `3.1e-6` |

The 32-entry score vectors $v_{\mathrm{pat}}$ were designed offline via LP-dual subgradient optimization over the Strassen domination polytope and quantized to nonnegative integers, while the discrete targets $R[c]$ and thresholds $\tau[c]$ were computed by monotone Tarski fixed-point iteration. Only the resulting certificate is needed for verification; `run.py` verifies every link independently from first principles.

---

## 3. Exact Enumeration & Rigorous Error Analysis in `run.py`

1. **Exact Inclusion–Exclusion over Entry Masks $U$:** For each 27-bit configuration $\omega$ with $p_0 \neq \emptyset$, let $C_1, \dots, C_{n_r}$ be the open connected components of $\omega$ meeting plane $x=0$, with entry-face footprints $e_b = C_b \cap \{x=0\}$. For any nonempty subset $J \subseteq \{1,\dots,n_r\}$, the full union equals $\bigcup_{b \in J} C_b$ iff $U$ intersects every $e_b$ ($b \in J$) and misses every $e_b$ ($b \notin J$). By exact inclusion–exclusion over $I \subseteq J$, this indicator decomposes into signed superset events $\{U \subseteq \mathrm{sup}(I)\}$ with $\mathrm{sup}(I) = \{0,1,2\}^2 \setminus \bigcup_{b \notin I} e_b$ and sign $(-1)^{|J \setminus I|}$, evaluated for all 512 masks simultaneously by an exact 9-bit superset Möbius transform.
2. **Exact $D_4$ Orbit Partition (Zero Approximation):** All $2^{18}$ pairs $(p_0, p_1)$ are partitioned into $34{,}858$ nonempty $D_4$-orbits (checked to sum to $512^2$).
   - **Part A ($30{,}183$ orbits with $\le 1$ component touching $x=1$, $86.6\%$):** Any sites of $p_1$ outside the single $p_0$-component reaching $x=1$ (call them $\mathrm{float}_1$) are disjoint from and non-adjacent to $p_0$ and all other $p_0$-components, so plane $x=2$ cannot merge distinct $p_0$-components. All 512 plane-2 masks are compressed via exact 18-bit $(x=1, x=2)$ flood-fill for each of the $1{,}164$ active $(\mathrm{seed}, \mathrm{float}_1)$ pairs, asserting that the compressed multiplicities sum identically to $\binom{9}{k_2}$ for every $k_2 = 0, \dots, 9$.
   - **Part B ($4{,}675$ orbits with $\ge 2$ components touching $x=1$, $13.4\%$):** Evaluated by full 27-bit 3D vectorized flood-fill over all $512$ plane-2 masks.
3. **Exact Scaled-Integer Bounds (Zero Floating-Point Proof Assumptions):**
   - Configuration weights $p^k(1-p)^{27-k}$ are scaled by $S = 2^{48}$ and floored in exact Python integer arithmetic: $W_{27}[k] = \lfloor S p^k (1-p)^{27-k} \rfloor$, giving per-configuration truncation error in $[0, 1)$ (so absolute error $\le \mathrm{mult}$ per orbit configuration, tracked explicitly in `pe_acc`).
   - Exact product probabilities $2^{55}\pi(x;\omega) \in [0, 2^{55}]$ are computed in `int64`. Scores $S(U,\omega)$ are screened using bit-exact integer `float64` BLAS on $p_{\mathrm{red}} = \lfloor 2^{55}\pi / 2^{33} \rfloor$ (asserted $< 2^{50} \ll 2^{53}$), with every column within the proven exact remainder bound $\max_pt \sum_x v_{pt}(x)\,(2^{33}-1)$ of a $2^{55}$ rounding boundary recomputed in exact `int64` — guaranteeing 100% bit-exact scores.
   - Channel contributions use $p_{\mathrm{red}} = \lfloor 2^{55}\pi / 2^{33} \rfloor$ and $\lfloor |w|\,p_{\mathrm{red}} / 2^{22} \rfloor$, whose per-term error relative to $|w|\pi$ is strictly bounded by $e_w + \lfloor |w|/2^{22} \rfloor + 1$ (or $+2$ when $|w| \ge 2^{40}$ uses overflow-proof hi/lo splitting), accumulated conservatively in `me_acc`. Static terms use exact Python arbitrary-precision integers.
   - Every `np.bincount` batch asserts $\sum |w| < 2^{52}$ and $\sum e_\mu < 2^{52}$ so IEEE-754 `float64` accumulation inside `bincount` is bit-exact integer arithmetic before casting back to `int64`.
   - At the end of each link, using exact arbitrary-precision Python `int`:
     - Activation mass is checked with the strict lower bound $D(p_c - \mathrm{pe}_c) \ge R[c]\cdot 8S$.
     - Strassen domination is checked for all $7{,}579$ nontrivial increasing events $E \subseteq \{0,1\}^5$ using the worst-case outward bounds $\mu_{\mathrm{lo}}(x) = \max(0, \mu_c(x) - \mathrm{me}_c)$ and $\mu_{\mathrm{hi}}(x) = \mu_c(x) + \mathrm{me}_c$:
       $$(q_{\mathrm{den}}^5 - \nu_q(E)) \sum_{x \in E} \mu_{\mathrm{lo}}(x) \ge \nu_q(E) \sum_{x \notin E} \mu_{\mathrm{hi}}(x),$$
       which implies $\mu_c(E)/\mu_c(\{0,1\}^5) \ge \nu_q(E)$ for every exact distribution consistent with the error intervals.
4. **Independent Cross-Check:** The methodology was independently cross-checked offline against a literal zero-$D_4$, zero-Möbius $2^{27}$ brute-force C++ enumerator across representative classes, confirming exact agreement.

---

## 4. References & Disclosure

- M. Campanino and L. Russo (1985), *An upper bound on the critical percolation probability for the three-dimensional cubic lattice*, Ann. Probab. 13(2), 478–491.
- G. Barequet and M. Shalah (2022), *Improved upper bounds on the growth constants of polyominoes and polycubes*, Algorithmica 84, 3559–3586.
- A. Georgakopoulos and C. Panagiotis (2023), *Analyticity results in Bernoulli percolation*, Combin. Probab. Comput. 32(6), 912–955 (arXiv:2107.06272).
- Prior open-math-agents PRs `#221404` and `#224908` (whose block-renormalization framing inspired extending to LP-dual 32-entry scoring and $D_4$-equivariant pattern splitting).
- **AI Assistance Disclosure:** Certificate search, C++ prototyping, and verifier optimization were carried out by Alexander Richard Towell (`queelius`) with substantial assistance from AI coding agents (Antigravity / `gemini-4-neon`). All final mathematical claims are certified deterministically by `run.py` in exact integer arithmetic.
