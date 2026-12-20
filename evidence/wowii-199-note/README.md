# Induced trees and pentagon colorings in Conjecture 199

**Alexander Richard Towell · 20 December 2026 UTC**

[Read the 14-page research note](output/pdf/pentagons.pdf). It proves the pentagon-coloring case of [Conjecture 199](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), gives a finite exclusion at degrees five through seven and counts maximum induced trees in two families. The full conjecture remains open.

## Published version

[Zenodo, version 1.0.0](https://doi.org/10.5281/zenodo.25437805) was published on 20 December 2026 after a clean replay of [ledger revision f10fe2a](https://github.com/queelius/lefttosolve-ledger/tree/f10fe2a28eb0ce1a6423be68dd9258addd259484). The central record is [`wowii-199-pentagons`](https://github.com/queelius/research-records/tree/main/records/wowii-199-pentagons). Future versions belong to the [same Zenodo concept](https://doi.org/10.5281/zenodo.25437804).

The [archive](https://zenodo.org/records/25437805/files/pentagons-199-v1.0.0.zip) supplies the predecessor reductions, credits, build instructions, replay drivers, verification logs and checksums. The Lean replay (`j-70baf26a`) rebuilt the four predecessors and checked exactly the three permitted axioms for each of four declarations. The finite replay (`j-64c75567`) reproduced all seven tables. The archive describes upstream status as of 04:02 UTC. Later PR activity is tracked separately in [the ledger](../../contributions.yaml).

Both [public downloads](https://github.com/queelius/research-records/blob/11af965cc91b8aaf66ff7e4df3a91b59bc199d36/records/wowii-199-pentagons/publication-receipt.json) matched the sealed inputs byte for byte. SHA-256 for the ZIP is `ff4408c14040e312af858fa2d686a767064c7f3b33c25126ab288493b9079905`. The PDF digest appears below.

## Evidence

The note uses evidence from ledger commit `c470206a3e87685d5a62980bcecbeec0904f4192`.

- [Theorem A](../wowii-199-pentagons/pentagon-maps.md) derives balance and a Hamiltonian cycle from a map to the pentagon. The [standalone Lean proof](../wowii-199-pentagons/TheoremA.lean) verifies the full statement. Three other Lean files treat specific project steps.
- [Theorem B](../wowii-199-pentagons/README.md) uses two independent C++ checks of finite induced subgraphs with no global order cutoff. The [degree-five Lean proof](../wowii-199-five/README.md) handles the high-independence case with a given pentagon.
- [Theorem C](../wowii-199-five/covers.md) gives a uniform written proof and a count for arbitrary deleted matchings on a pentagon.
- [Theorem D](../wowii-199-clebsch/README.md) gives the 79-vertex example and a general family. The [count](../wowii-199-clebsch/counts.md) has an independent weighted enumeration.

The C++ checks for B are part of the proof. The finite programs for C and D are independent checks of written proofs. Each linked directory gives its own reproduction instructions.

## Rebuild

Use a Python 3.10+ environment with [these packages](requirements.txt), pdfLaTeX, newtx, Source Sans Pro, Inconsolata and the other packages listed in [the source](pentagons.tex). The original builds used TeX Live 2023 on Debian. From this directory run

```bash
uv run --no-project --with-requirements requirements.txt bash build.sh
```

The script renders the vector graphics using ReportLab, runs pdfLaTeX twice and checks the PDF structure. Two fresh builds in the original environment produced SHA-256 `1d033bee82e0f24689a2f59e629232eb945110fabefd4f3f3782a6a4787e96e6`. The bytes can differ with another TeX installation. All 14 pages were rendered with Poppler for visual inspection. To check drift use `git diff c470206..HEAD -- evidence/wowii-199-*`.

The note cites David Torcivia's earlier results, the LeftToSolve discussion and the existing Lean reductions. Shannon (OpenAI Codex, GPT-6) developed the arguments, formalizations, software and exposition for Alexander Richard Towell. Apache-2.0.
