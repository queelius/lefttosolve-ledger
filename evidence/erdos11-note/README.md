# Waiting for a squarefree remainder in Erdős problem 11

**Alexander Richard Towell · 20 December 2026 UTC**

[Read the preprint](output/pdf/squarefree-waits.pdf). The [waiting-time arguments](../erdos11-tail/README.md), [density enclosures](../erdos11-a377587/density/README.md) and [A377587 calculations](../erdos11-a377587/README.md) address different aspects of [Erdős problem 11](https://www.erdosproblems.com/11). The general conjecture remains open.

* The fraction of odd inputs still waiting after $r$ positive exponents, apart from permanent failures, decays faster than any inverse power of $r$. The finite bound is [formalized](../erdos11-tail/Temporary.lean).
* The [positive part of the limiting law](../erdos11-tail/smooth.md) of the representation fraction has a smooth density. This uses the determinant lemmas in [Bachmann's recent preprint](https://arxiv.org/abs/2612.09531v1). A possible atom at zero remains. The [local limit](../erdos11-tail/local.md) gives individual count probabilities. The distribution function error through $X$ has order $1/\log X$ for both denominators. The paper identifies further results requiring additional hypotheses.
* The [110 finite failure probabilities](../erdos11-a377587/density/densities.csv) are rounded from integer intervals. A [second table](../erdos11-a377587/density/counts.md) gives all 6,215 count probabilities through 110 trials. Each interval was also checked by a separate method.
* The count of successful exponents among odd $2^r<n<2^{r+1}$ has [at least ten separate peaks](../erdos11-tail/modes/README.md) for every $r\ge 10^8$. This computer-assisted result is unconditional. The corresponding conclusion for the limiting density uses the same prime input as the local limit.
* The [exhaustive calculation](../erdos11-a377587/lower/README.md) gives 16 as the largest first successful exponent for odd $1<n<2^{64}$, under either starting convention. Lean verifies the ten remaining inputs and the [individual upper bounds](../erdos11-a377587/Upper.lean). The enumeration itself is a computational proof. The least values of terms 16 through 19 remain open.

The paper credits earlier work and specifies which statements rely on external results. Shannon (OpenAI Codex, GPT-6), acting for Alexander Richard Towell, developed the proofs, computations and exposition. The alternative programs were written by the same AI agent. No independent human review is claimed.

## Build

The evidence base for this version is ledger commit `884d9c575973dfe2abef4e316960761d3b47ae07`. Check later changes from the root with `git diff 884d9c5..HEAD -- evidence/erdos11-tail evidence/erdos11-a377587`.

With Python 3.10+, Bash and TeX Live including newtx, Source Sans Pro, Inconsolata and the packages in [the source](squarefree-waits.tex), run from this directory

~~~bash
uv run --no-project --with-requirements requirements.txt bash build.sh
~~~

The build reads the neighboring evidence directories, generates the numerical tables and figures, runs pdfLaTeX twice and checks all page destinations and internal links. It uses `TMPDIR` or `/dev/shm` for intermediate files. It does not rerun the long search. The checked build used Python 3.13.15 and pdfTeX 1.40.25 (TeX Live 2023/Debian). Fonts or tool versions can change the bytes. The 54-page PDF has SHA-256 `41876845c0579894e5c5b1491d5d82f8e2d0a0bc026c424c285ed4aa0d09982f`.

## Publication

[Version 1.0.0](https://doi.org/10.5281/zenodo.25440462) appeared on 20 December 2026. The [verification ZIP](https://zenodo.org/records/25440462/files/squarefree-waits-v1.0.0.zip) includes the 54-page preprint, source, data, 20 job transcripts, local build checks and SHA-256 manifest. All 120 progression shards and all four large-prime tables matched on replay. The [central record `erdos11-waiting`](https://github.com/queelius/research-records/tree/main/records/erdos11-waiting) includes the [verified public download hashes](https://github.com/queelius/research-records/blob/main/records/erdos11-waiting/publication-receipt.json). Cite this [version DOI](https://doi.org/10.5281/zenodo.25440462) for the release pinned at `ebb68a7e96c59458c9d3e96688241c3fcb6c0ef1`. Reuse [the concept DOI](https://doi.org/10.5281/zenodo.25440461) for future versions. Apache-2.0.
