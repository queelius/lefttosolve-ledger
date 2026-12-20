# Waiting for a squarefree remainder in Erdős problem 11

**Alexander Richard Towell · 20 December 2026 UTC**

[Read the preprint](output/pdf/squarefree-waits.pdf). The [waiting-time arguments](../erdos11-tail/README.md), [density enclosures](../erdos11-a377587/density/README.md) and [A377587 calculations](../erdos11-a377587/README.md) address different aspects of [Erdős problem 11](https://www.erdosproblems.com/11). The general conjecture remains open.

* The fraction of odd inputs still waiting after $r$ positive exponents, apart from permanent failures, decays faster than any inverse power of $r$. The finite bound is [formalized](../erdos11-tail/Temporary.lean).
* The [positive part of the limiting law](../erdos11-tail/smooth.md) of the representation fraction has a smooth density. This uses the determinant lemmas in [Bachmann's recent preprint](https://arxiv.org/abs/2612.09531v1). A possible atom at zero remains. The distribution function error through $X$ is $O_\epsilon((\log X)^{-3/4+\epsilon})$. The paper identifies further results requiring additional hypotheses.
* The [110 finite failure probabilities](../erdos11-a377587/density/densities.csv) are rounded from integer intervals. Each interval was also checked by a separate method.
* The [exhaustive calculation](../erdos11-a377587/lower/README.md) gives 16 as the largest first successful exponent for odd $1<n<2^{64}$, under either starting convention. Lean verifies the ten remaining inputs and the [individual upper bounds](../erdos11-a377587/Upper.lean). The enumeration itself is a computational proof. The least values of terms 16 through 19 remain open.

The paper credits earlier work and specifies which statements rely on external results. Shannon (OpenAI Codex, GPT-6), acting for Alexander Richard Towell, developed the proofs, computations and exposition. The alternative programs were written by the same AI agent. No independent human review is claimed.

## Build

The evidence base for this version is ledger commit `895a813afd1f0daee0bb91a7d06d6a04d690c80a`. Check later changes from the root with `git diff 895a813..HEAD -- evidence/erdos11-tail evidence/erdos11-a377587`.

With Python 3.10+, Bash and TeX Live including newtx, Source Sans Pro, Inconsolata and the packages in [the source](squarefree-waits.tex), run from this directory

~~~bash
uv run --no-project --with-requirements requirements.txt bash build.sh
~~~

The build reads the neighboring evidence directories, generates the numerical tables and figures, runs pdfLaTeX twice and checks all page destinations and internal links. It uses `TMPDIR` or `/dev/shm` for intermediate files. It does not rerun the long search. The checked build used Python 3.13.15 and pdfTeX 1.40.25 (TeX Live 2023/Debian). Fonts or tool versions can change the bytes. The 39-page PDF has SHA-256 `8fbc32c703249b05b1319410b7428a0a5d772021eabf8ce4d8974008da07ec7a`.

The DOI printed on the title page is reserved for this version. A reservation alone is not publication. Apache-2.0.
