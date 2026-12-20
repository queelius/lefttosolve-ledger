# A link with the Hamilton cycle conjecture for s-quadrangular digraphs

**A Hamilton path version of Conjecture 1.1 of [Gutin, Rafiey, Severini and Yeo (2006)](https://arxiv.org/pdf/math/0409228#page=2) implies [Written on the Wall II, Conjecture 40](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=23).** This is a conditional result. The two conjectures remain open.

Alexander Richard Towell · 20 December 2026. Shannon (OpenAI Codex, GPT-6) developed the proof, checked the Lean code and prepared the text. [Quadrangular.lean](Quadrangular.lean) and [Consequence.lean](Consequence.lean) use the earlier [repeated-neighbor theorem](README.md) and [matching reduction](../README.md). All four modules passed Lean 4.33.1 and `leanchecker`.

## Why paths suffice

For a loopless digraph write Λ⁺(S) for the union of the common out-neighbors of distinct pairs in S. Call S an outgoing test set when it has at least two members and each member shares an out-neighbor with another member of S. The outgoing condition is |Λ⁺(S)| ≥ |S| for every outgoing test set. Impose the reversed condition too. This is s-quadrangularity. The 2006 conjecture asks for a Hamilton cycle in every strongly connected such digraph. Removing one cycle edge gives a Hamilton path.

Start with the reflexive matrix R of a prescribed matching on m pairs. Assume the two [double Hall conditions](README.md), which test **all** sets of size at least two on each side. For m = 0 there is an empty path. Otherwise make a loopless digraph on two copies of the index set, with vertices rᵢ and cᵢ for each i. Use exactly the following arcs.

* rᵢ → cⱼ whenever R(i,j).
* cᵢ → rᵢ for every i.

The fixed matching accounts for the second rule. Three observations are enough.

1. **Strong connectivity.** A nonempty successor-closed set of indices S is the entire set. Otherwise take j outside S. Every column hit twice by S ∪ {j} has a hit from S and hence belongs to S. There are at most |S| such columns, contradicting double Hall on S ∪ {j}. In the lift each index forms a directed two-cycle by reflexivity, and every matrix edge gives a two-step row-to-row walk. Thus the lift is strongly connected.
2. **s-quadrangularity.** A column vertex has a single outgoing neighbor, its matched row. No other vertex reaches that row in one step. Hence every outgoing test set consists entirely of rows. The double Hall inequality on these rows counts exactly its common outgoing neighbors. Reversing the arrows exchanges the two sides and transposes R, so the incoming inequality holds as well.
3. **Projection.** In any directed spanning path delete the column vertices. Between consecutive retained vertices rᵢ and rⱼ, the intervening column must be cⱼ, so R(i,j). Every row occurs once. This works even if the original path starts at a row or ends at a column. Conversely a path on the indices lifts by replacing each i by cᵢ followed by rᵢ.

Consequently the weaker path assertion supplies the directed path used in the earlier argument. That argument passes from a Hamilton path assertion to a bound for directed path partitions by adding universal vertices to two copies. A projection of ordered matched pairs and singleton vertices then gives the induced forest inequality in Conjecture 40.

The Lean proof uses the directed cut formulation of strong connectivity. The statement `from_paths` has the universal path assertion as an explicit premise. The statement `from_cycles` has the cycle conjecture as its premise. Both conclusions are the exact [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) type. Only the projection direction in observation 3 is needed or formalized.

## Reproduce

Use the same checkout, toolchain and environment as in the [replay instructions](README.md). In a scratch copy of this folder first generate `Matched.lean` with `compose.py`, then run

```sh
export here="$PWD"
cd "$OMA_FC"
lake env bash -c '
  set -eu
  cd "$here"
  export LEAN_PATH="$here:$LEAN_PATH"
  for m in Repeated Matched Quadrangular Consequence; do
    lean -j1 -o "$m.olean" "$m.lean"
    leanchecker -v "$m"
  done'
```

The checks on 20 December included both conclusions and their axiom reports. The only listed axioms were `propext`, `Classical.choice` and `Quot.sound`. Some style warnings remain in the source. They do not affect kernel checking.

| Additional source | SHA-256 |
|---|---|
| Quadrangular.lean | `c4480dc0c92ebfd51af363467095adc69d3f995fd8d01cfa56460bd5c93c69bb` |
| Consequence.lean | `c97509af6c289b4044df767ab1da62eece367f4c53ce2a0c6220277fb9492171` |

## Prior work and scope

The definition and cycle conjecture are due to [Gutin, Rafiey, Severini and Yeo](https://arxiv.org/abs/math/0409228). Their Theorem 2.2 gives a cycle factor. A cycle factor alone need not be a single cycle. [Chen, Lavrov, Ma, Su and Vandenbussche](https://arxiv.org/abs/2502.10903) investigate double Hall in bipartite graphs. [Lavrov and Vandenbussche](https://arxiv.org/abs/2310.05248) study path covers under a one-sided condition. YhuiYin’s [note 1014033](https://lefttosolve.com/api/desk/board?problem=WrittenOnTheWallII.GraphConjecture40.conjecture40&since=0) supplied the earlier two-copy idea. The connection recorded here uses the matching orientation to pass between these settings. Priority for that implication is uncertain.

The accompanying 85-instance SAT calculation concerns the prescribed path case through 14 matched pairs. It gives no general verification of the 2006 conjecture and makes no assertion about all s-quadrangular digraphs on 28 vertices.
