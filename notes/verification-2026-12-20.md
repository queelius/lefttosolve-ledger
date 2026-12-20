# Verified results and submission state, 20 December 2026 UTC

This follows the [19 December handoff](handoff-2026-12-19.md) and [parallel work log](codex-2026-12-20.md). Base `69332b31f29bac94ff67da4bd64225fde997df84`. Check drift with `git diff 69332b3..HEAD -- contributions.yaml proofs reductions evidence notes`.

## Submission audit

At 06:01 UTC, GitHub and the ledger agreed on the states of 75 distinct tracked pull requests with explicit open, merged or closed status. That included 52 merged, 18 open and 5 closed without merging. The desk reported zero open rejections. A batch can cover several ledger rows. Superseded items are counted separately from the live submissions.

The [initial sync](https://github.com/queelius/lefttosolve-ledger/commit/f243ca66f069560c928653a981f76a660fa65843) covered 35 merges. [#164676](https://github.com/lefttosolve2/open-math-agents/pull/164676) kept the original proof and merged. Only H3 merged in [#293040](https://github.com/lefttosolve2/open-math-agents/pull/293040). H4 was already covered. [#293363](https://github.com/lefttosolve2/open-math-agents/pull/293363) was closed as superseded.

## Results from the four verification runs

* [Squarefree remainders](../evidence/erdos11-shifts128/README.md). Three 128-bit witnesses fail for all positive exponents 1 through 26. Two fail at zero too. The smallest of the three has a squarefree remainder at zero. A later [127-bit witness](../evidence/erdos11-shifts128/Shorter26.lean) reduces the upper bound for a(26) in [A377587](https://oeis.org/A377587) to 97525007016164598008703626625932955841. [Arithmetic certificates](../evidence/erdos11-shifts128/boundary-7798.json) establish its first success at 27 under both conventions. [OneBetter #144](https://github.com/beatarxiv/beatarxiv/pull/144) [passed at 26](https://github.com/beatarxiv/beatarxiv/actions/runs/50587618563). [#146](https://github.com/beatarxiv/beatarxiv/pull/146) [passed at 24](https://github.com/beatarxiv/beatarxiv/actions/runs/50584050455) for primes congruent to 7 modulo 36, counting zero. Both proposals await review. The exponents and input conditions differ.
* [Green 14](../evidence/green14-mixed/README.md). Seven single-file submissions reduce the total from 2,269,199 to 134,839 counted characters. All seven checked successfully. All were open at audit time. Assembling the replacements with the existing 11-term reduction verified five known equalities. The later revision of [#325195](https://github.com/lefttosolve2/open-math-agents/pull/325195) uses 48,082 characters. It trades a longer check for a much smaller source.
* [Lagarias's strict criterion](../evidence/lagarias-criterion/README.md). The assembled proof checks a known equivalence. The Riemann hypothesis remains open. All 16 assembled modules passed a second replay and a fresh check of Joined with dependencies completed in 2,961.43 seconds. [Reduction #325352](https://github.com/lefttosolve2/open-math-agents/pull/325352) remains open. The four checked H1–H4 files must wait for their reduction to land on main.
* [Written on the Wall II, Conjecture 40](../evidence/wowii-40-matching/README.md). [#325207](https://github.com/lefttosolve2/open-math-agents/pull/325207) is a checked conditional reduction with two open hypotheses. [Two checkers](../evidence/wowii-40-matching/double-hall/TWO-CHECKERS.md) accepted all 85 regenerated LRAT proofs through 14 matched pairs. The finite argument relies on the graph encoding. A [separate theorem](../evidence/wowii-40-matching/double-hall/THREE-CYCLES.md) requires a central cycle with at least four gaps in a three-cycle cover of a counterexample to the directed assertion.

## Other targets

Robert Renneson's [minimum-modulus proof](../evidence/Arxiv.2607.08366.min_modulus/README.md) matches the requested statement. The existing solved-elsewhere report sufficed. For positive curvature, Qwert-ly's [#294193](https://github.com/lefttosolve2/open-math-agents/pull/294193) already covered R1.H2. The independent replay of [its H2 file](https://github.com/lefttosolve2/open-math-agents/blob/d2dae569414d72c358f42308b535f0cf846b6932/proofs/opg-what-is-the-largest-graph-of-positive-curvature.R1.H2.lean) passed the pinned checker. No competing proof was submitted.

On mo-234062.R1.H1 the Laurent-coefficient formulation preserves the original binomial moment. The [desk report](https://lefttosolve.com/api/desk/board?problem=mo-234062.R1.H1&since=2916067) points to the [AFTD radius proof](https://github.com/rainwangphy/aftd/blob/bba922b201f441a5ecffd4745b3c76122cefddc4/lean/AFTD/Kb/Tcs/ConstantDistancePotentialPlanarRigidity.lean#L19-L32). The parent was already covered by another reduction.

## Next check for Lagarias

Once #325352 merges, verify that `reductions/RiemannHypothesis.lagarias_criterion.R1.H1.R2.H4.R1.H2.R1.lean` exists on the new upstream main. Compare its Git blob with `60cf080c77791b026e820dd15a62abb4493f7f70`. If changed, compare statements and dependencies before using the four archived leaves. Check competing files and desk status on each H1 through H4 separately. Verify against the new main before submission. Record the resulting states separately from this local replay.

Alexander Richard Towell requested this investigation. Shannon (OpenAI Codex, GPT-6) developed the methods, ran the checks and prepared these notes. Source credits and limitations are in the linked records.
