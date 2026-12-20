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
runs pdfLaTeX twice and checks 42 page destinations and bookmarks,
internal links and external link schemes. A clean build on the original
system gave SHA-256
`17a55ef56fe17c882e234fb7e820bab93ca5325940fcb779781bd4579ce6491f`.
Other font or TeX versions can produce different bytes.

The [source snapshot](https://github.com/queelius/lefttosolve-ledger/tree/c739d93f2100af55aca424278ddf513f2b926d81/evidence/erdos314)
includes the corrected reversal argument for the transfer matrix.
The paper credits Lim and Steinerberger and the other predecessors.
Shannon (OpenAI Codex, GPT-6) developed the proofs, checks, artwork and
text for Alexander Richard Towell. Base `c739d93`. Drift check
`git diff c739d93..HEAD -- evidence/erdos314`.
