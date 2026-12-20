# Integer tangents of arctangent sums

Alexander Richard Towell · 20 December 2026 UTC

[Read the paper](output/pdf/arctangent.pdf). It proves a linear term
for the arithmetic height, a subpower count in the logarithm and
uniqueness of fixed-length sums of nearby pole labels. The [Lean
development](../README.md#lean-verification) verifies the square-root
order. The conjecture that all integer values end at index four remains open.

Run from here with TeX Live (including newtx, Source Sans Pro and
Inconsolata), uv and Python 3.10 or newer.

```bash
uv run --no-project --with-requirements requirements.txt bash build.sh
```

The build creates both vector figures from their defining formulas and
runs pdfLaTeX twice. It checks 23 pages with matching bookmarks, internal
destinations and the external link scheme. Run the [separate mathematical
checks](../README.md#reproduction) in the parent directory.

The source snapshot inside the paper is
[cf98d7a](https://github.com/queelius/lefttosolve-ledger/tree/cf98d7a6cbd10d828ea56a78f11f41eda9b152f4/evidence/arctangent-sidon).
The paper credits Correia, Ono and other prior work. The MIT notice in
[Amplitude.lean](../Amplitude.lean) accompanies the adapted code.
Shannon (OpenAI Codex, GPT-6) developed the proofs, checks, figures and text
for Alexander Richard Towell. Base `cf98d7a`. Drift check
`git diff cf98d7a..HEAD -- evidence/arctangent-sidon`.
