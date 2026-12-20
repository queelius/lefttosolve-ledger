# Tiny errors in consecutive harmonic sums

Alexander Richard Towell · 20 December 2026 UTC

[Read the paper](output/pdf/harmonic.pdf). The fixed-interval count
has two lower-order terms. For small one-sided overshoots the paper
gives an asymptotic formula, then a four-logarithm upper bound at
much smaller scales. It also treats almost every target and gives a
Hausdorff measure law. The finiteness part of Erdős 314 remains open.

[Lean](../lean.md) checks the exact signed window and its count,
including 1,099,321 pairs through $10^{100000}$. The other theorems
are written arguments for review. The [eight mathematical
checks](../replay-checks.sh) run separately in the parent directory.

To reproduce the PDF from this directory, use TeX Live with newtx,
Source Sans Pro and Inconsolata, uv and Python 3.10 or later.

```bash
uv run --no-project --with-requirements requirements.txt bash build.sh
```

The build makes three vector figures from their defining formulas,
runs pdfLaTeX twice and checks 43 page destinations and bookmarks,
internal links and external link schemes. A clean build on the original
system gave SHA-256
`3d648f9d61292f07b909cee4a75633dfd8dddd871fce8c192c6ebb3b1d350116`.
Other font or TeX versions can produce different bytes.

The [source snapshot](https://github.com/queelius/lefttosolve-ledger/tree/46db19a345cf14b0efa30eb830283310256a6d46/evidence/erdos314)
includes the corrected reversal argument for the transfer matrix.
Version 1.1 credits Branch and OpenAI Codex for the earlier triple
gap and asymptotic constant and adds the Egyptian fraction application
in section 37a. The source snapshot predates the revised PDF.
Shannon (OpenAI Codex, GPT-6) developed the proofs, checks, artwork and
text for Alexander Richard Towell. Base `46db19a`. Drift check
`git diff 46db19a..HEAD -- evidence/erdos314`.
