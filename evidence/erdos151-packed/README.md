# A compact kernel certificate for the 60-vertex graph in Erdős 151

**Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6) · 20 December 2026 UTC**

[PR 326504](https://github.com/lefttosolve2/open-math-agents/pull/326504) uses a packed witness for one [small-order step](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H1) in the $K_4$-free variant. The [complete Lean proof](../../proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H1.lean) fits in 521,141 bytes. The question for arbitrary orders and thresholds remains open.

## What changes

At threshold $H(n)=13$ the [60-vertex graph of Nagda, Raghavan and Thakurta](https://arxiv.org/abs/2603.09172) implies $n\ge61$. Every induced subgraph on at most 60 vertices is triangle-free and still has independence number at most twelve. For $n\ge61$, [volcase's proof](https://github.com/lefttosolve2/open-math-agents/commit/673adbaebbf9524bae1ccbd0a6417547137328a9) gives the desired bound via [Exten298's argument](https://github.com/lefttosolve2/open-math-agents/pull/20460#issuecomment-7248593190). The parent [reduction by shawnveltman](https://github.com/lefttosolve2/open-math-agents/pull/66089) supplies the interface.

The two existing Lean files occupy 719,271 bytes together. This exceeds the 524,288-byte submission limit. We keep the graph, pivots, proof decomposition and outer checks from [fidel-perez's certificate](https://github.com/lefttosolve2/open-math-agents/commit/f0475ffc3625ac281f3b57e3b9d26ac2fbc935c2) and change the terminal covers and their representation. Other Lean approaches to Ramsey bounds include [KitaKen1's checker for this graph](https://github.com/KitaKen1/lean-ramsey-lower-bound-checker) and [Kejriwal's work on small Ramsey numbers](https://arxiv.org/abs/2612.04412). The contribution here is the encoder, sound decoder and combination for this target. No new Ramsey bound or priority for the general compression idea is claimed.

## Decoder

Write $P(m,k)$ when every independent set on vertices selected by mask $m$ has fewer than $k$ members. Read each natural number from its least significant bit.

* A zero bit introduces a six-bit pivot $v$ and a fourteen-bit length $b$. The next substream treats independent sets containing $v$, deleting the pivot and its neighbors and lowering $k$ by one. The substream starting $b$ bits later treats sets omitting the pivot. The kernel checks both statements. An incorrect offset cannot establish a false conclusion.
* A one bit requests a cover by at most $k-1$ edges or singletons. Select the highest remaining vertex. On a zero bit take its highest remaining neighbor, or itself if isolated. On a one bit read a six-bit partner. Check equality or adjacency, remove both endpoints and repeat until the mask is empty or the budget is exhausted. An independent set loses at most one member at each deletion.

The Python encoder starts with the existing cover and uses bounded search for shorter choices with the same vertex order. Any successful cover suffices. Its 57 packed trees contain 6,087 terminal checks, using 201,636 bits before textual formatting. The longest is 9,609 bits. The logical lengths include any high zero bits lost on printing a natural number. The Lean decoder uses a depth bound and reads zeros above the highest set bit.

## Reproduce the certificate

Run these commands in this directory with the GitHub CLI and Python 3.10 or later. The input is data only. Both it and the archived proof are pinned by SHA-256 before parsing. The script compares the generated definitions and all corresponding kernel checks with the archived section. It can also write that section to a new file with `--output`.

```sh
src=Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
gh api -H "Accept: application/vnd.github.raw+json" "repos/lefttosolve2/open-math-agents/contents/proofs/$src.R3.H2.lean?ref=f0475ffc3625ac281f3b57e3b9d26ac2fbc935c2" >"$tmp"
python3 repack.py "$tmp" "../../proofs/$src.R2.H1.lean"
```

Expected section length 65,315 bytes, SHA-256 `2069781d3443a2514d8c7b21f46ff5308d1cab9fe4f2c9efc5a027a2cf5b952b`. The complete submission was accepted by the upstream `tools/check.sh` run on cn19.siue in Rackmutt job `j-2c273967`, including statement matching and the axiom audit. For that check the original @fidel-perez and @volcase files are unnecessary. Only the saved proof and the normal project prerequisites are used. Apache-2.0.
