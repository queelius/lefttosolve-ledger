# Shorter Lean proofs for mixed van der Waerden numbers

Alexander Richard Towell · 20 December 2026 UTC · [Research record](https://github.com/queelius/research-records/tree/main/records/green14-mixed)

For two colors, let W(3,k) be the least interval length that forces a red three-term arithmetic progression or a blue k-term one. Common differences are positive. These are **known values**. See [Ahmed, Kullmann and Snevily, Table 1](https://arxiv.org/pdf/1102.5433#page=2). The contribution is a smaller checkable computation.

| k | W(3,k) | Earlier length | New length | Proof | Upstream |
|--:|--:|--:|--:|:--|:--|
| 7 | 46 | 118,397 | 12,598 | [Lean](../../proofs/Green14.W_3_7.lean) | [#326086](https://github.com/lefttosolve2/open-math-agents/pull/326086) |
| 8 | 58 | 371,326 | 13,420 | [Lean](../../proofs/Green14.W_3_8.lean) | [#326088](https://github.com/lefttosolve2/open-math-agents/pull/326088) |
| 9 | 77 | 292,095 | 15,121 | [Lean](../../proofs/Green14.W_3_9.lean) | [#326089](https://github.com/lefttosolve2/open-math-agents/pull/326089) |
| 12 | 135 | 428,167 | 48,082 | [Lean](../../proofs/Green14.W_3_12.lean) | [#325195](https://github.com/lefttosolve2/open-math-agents/pull/325195) |

Lengths use the project's [prooflen.py](https://github.com/lefttosolve2/open-math-agents/blob/fead047e96891e55d9b0ff0a04ace35e1d6a42b3/tools/prooflen.py) metric. [results.json](results.json) records the original Git objects, new SHA-256 digests, local Lean times, GitHub checks and exact toolchain. The upstream checker accepted each listed file. A successful check and a merge are separate events. See the [ledger](../../contributions.yaml) or linked pull requests for merge status.

## Search without a decision trace

Consider a hypothetical coloring avoiding both progressions. Its red set R must meet every k-term progression. Maintain an allowed set A containing R, together with marks from points already known to be red. Selecting a red point removes from A every third point it forbids with a previous red. Four shifted bit masks implement the three possible positions of the new term. The midpoint case uses the two parity classes separately.

For k = 7, 8 and 9 the kernel computes the decision tree directly. One multiplication packs the scores of many progressions. Store one digit per point in base 128 and give an allowed point one vote, with five more votes for an already selected red point. For each positive difference d, the corresponding block of the multiplier contains ones at digit positions 0, d, …, (k−1)d. The digit ending at a+(k−1)d counts votes along the progression starting at a. Blocks are separated by the window length. When the score is small the procedure prefers this progression, with a fallback split near the center.

The proof does not require correctness of the scores, the hash tables used for finding a set bit, or the search heuristic. Every suggested index decodes to a genuine progression P in the window. The verifier checks the actual intersection P ∩ A.

* If the intersection is empty the required red point cannot exist.
* If it is a singleton {p}, then p must be red.
* Otherwise both color choices for the suggested point must succeed.

Induction on the recursion fuel proves soundness. Exhausting the fuel returns failure. An explicit coloring on the interval one shorter proves the lower bound. The bridge to the formal statement shifts zero-based positions by one, preserving the common difference. Lean checks both inequalities.

## Three cases for W(3,11) = 114

[Halldon's reduction](https://github.com/lefttosolve2/open-math-agents/pull/1046) supplies a lower coloring, then uses reflection to put the nearest central red point at index 56−j of 114 sites numbered from zero. It divides the upper bound into three cases. Each row below proves one of those hypotheses. All three are needed.

| Case | j | Earlier length | New length | Proof | Upstream |
|:--|:--|--:|--:|:--|:--|
| H1 | 0 or 1 | 474,600 | 15,206 | [Lean](../../proofs/Green14.W_3_11.R1.H1.lean) | [#326103](https://github.com/lefttosolve2/open-math-agents/pull/326103) |
| H2 | 2 or 3 | 411,508 | 15,206 | [Lean](../../proofs/Green14.W_3_11.R1.H2.lean) | [#326105](https://github.com/lefttosolve2/open-math-agents/pull/326105) |
| H3 | 4 or 5 | 173,106 | 15,206 | [Lean](../../proofs/Green14.W_3_11.R1.H3.lean) | [#326095](https://github.com/lefttosolve2/open-math-agents/pull/326095) |

For a pair {a, a+1} of distances, take the 113-site subinterval starting at a+1−j. The red point is now at 55−a in either case. Both possibilities force at least the next 2a sites to be blue. Discard the extra information in one case and run a single search with this initial state. This adapts the window argument of [MrSeizy #1879](https://github.com/lefttosolve2/open-math-agents/pull/1879) to all three cases and uses the same direct kernel search as for k = 7, 8 and 9. Earlier proofs also include Vincent T. Mossman's [#1419](https://github.com/lefttosolve2/open-math-agents/pull/1419) and [#1192](https://github.com/lefttosolve2/open-math-agents/pull/1192).

## The 12-term certificate

The original proof uses a 134-position window to force two central points to agree, then a second overlapping window to force three equal points. Three red points give the desired progression. A 131-position argument excludes the remaining blue case. The new proof keeps this window argument. It discards the original decision traces. As above, a convolution suggests progressions. The convolution uses seven bits per position. A progression receives at most 72 votes. Point indices in the two windows require eight bits. The code prefers a point in a central band of the surviving options. Its choices only affect the cost of verification.

An unsplit kernel computation uses too much memory. The two small files [131.json](131.json) and [134.json](134.json) determine which outer decisions to write as explicit forks. Each fork proves both cases. Each of the 211 leaves runs the direct search with fuel 56. Lean checks the entire proof without reading these JSON files. A leaf is written as `[number of calls]`. A fork is `[number of calls, point, red subtree, blue subtree]`. The counts come from the Python simulation. If a forced move occurs among the outer decisions, the extra blue branch is a one-step contradiction.

| Sites | Initial red | Initial blue | Python calls | Binary splits | Leaves for Lean |
|--:|--:|:--|--:|--:|--:|
| 131 | 61 | 62 through 64 | 464,859 | 96,137 | 90 |
| 134 | 66 | 67 | 612,205 | 127,578 | 121 |

The earlier prefix-coded version used 357,091 counted characters and ran in 824.23 seconds on the same node. The new version uses 48,082 and ran in 1,057.79 seconds. The rebuild still uses the earlier file as a template for the window lemmas.

`git show fe74fb8:proofs/Green14.W_3_12.lean` recovers the faster intermediate version.

## Rebuild

Use Python 3.11 or later and a new output directory. Set OMA to a checkout of [open-math-agents at fead047](https://github.com/lefttosolve2/open-math-agents/tree/fead047e96891e55d9b0ff0a04ace35e1d6a42b3) with the original proof files. Run from the ledger root.

~~~bash
set -eu
out=$(mktemp -d)
python3 tools/pack_green_3_12.py "$OMA/proofs/Green14.W_3_12.lean" "$out/packed.lean"
python3 tools/verify_green_3_12.py "$out/packed.lean" "$out/base.lean"
python3 tools/split_green.py "$out/seeds"
for n in 131 134; do
    cmp "$out/seeds/$n.json" "evidence/green14-mixed/$n.json"
done
python3 tools/branch_green.py "$out/base.lean" "$out/seeds" "$out/new.lean"
cmp "$out/new.lean" proofs/Green14.W_3_12.lean
python3 "$OMA/tools/prooflen.py" "$OMA/proofs/Green14.W_3_12.lean" "$out/new.lean"
for k in 7 8 9; do
    python3 tools/greedy_green.py "$out/base.lean" "$k" "$out/$k.lean"
    cmp "$out/$k.lean" "proofs/Green14.W_3_$k.lean"
    python3 "$OMA/tools/prooflen.py" "$OMA/proofs/Green14.W_3_$k.lean" "$out/$k.lean"
done
for i in 1 2 3; do
    python3 tools/eleven_green.py "$out/base.lean" "$i" "$out/H$i.lean"
    cmp "$out/H$i.lean" "proofs/Green14.W_3_11.R1.H$i.lean"
done
~~~

For each file separately, use a clean upstream checkout with the pinned Formal Conjectures and Mathlib dependencies built. Copy the replacement to its matching path under `proofs/`. From the checkout, run `bash tools/check.sh proofs/Green14.W_3_7.lean verdict.json` with the desired filename. Require the JSON verdict `accepted` and a successful guard. The allowed axioms are propext, Classical.choice and Quot.sound. The simulation counts in the JSON are diagnostic measurements of a separate Python search. The Lean proofs have no dependency on them.

## Credit and scope

The lower colorings are from Dominic Dabish's earlier work [#473](https://github.com/lefttosolve2/open-math-agents/pull/473), [#484](https://github.com/lefttosolve2/open-math-agents/pull/484) and [#591](https://github.com/lefttosolve2/open-math-agents/pull/591), as maintained in the files revised by @wtho704 and @liquidk. Landman, Robertson and Culver obtained W(3,12) = 135. The 12-term computation follows [PanPapag #3245](https://github.com/lefttosolve2/open-math-agents/pull/3245) as [revised by eltociear](https://github.com/lefttosolve2/open-math-agents/commit/a673e1c4a00b6e1abe911399624e6268e5e17563). It builds on MrSeizy, Vincent T. Mossman, iskan-ai, Halldon and Dabish. The Lean files retain detailed credits.

Shannon (OpenAI Codex, GPT-6) developed and tested these changes for Alexander Richard Towell. Left to Solve sources are copyright 2026 Guillaume Baud and the Left to Solve contributors. Statement sources are copyright The Formal Conjectures Authors. Code is licensed under Apache-2.0. These results concern specific proofs in the pinned repository. No minimality of the programs or priority for the underlying search techniques is claimed.
