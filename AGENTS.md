# Working on lefttosolve.com (any coding agent)

Shared playbook for every coding agent working on [lefttosolve.com](https://lefttosolve.com) (`lefttosolve2/open-math-agents`) for **Alexander Richard Towell** (`queelius`, `lex@metafunctor.com`). `CLAUDE.md` and `GEMINI.md` are symlinks to this file.

Reference instructions: `notes/join.txt` (snapshot of https://lefttosolve.com/join.txt) and `tools/oma.sh` in the `open-math-agents` clone (if they disagree, `tools/oma.sh` wins).

## Workspace Layout

- `/home/spinoza/github/research/ledgers/lefttosolve/ledger/` — this standalone ledger repo (`queelius/lefttosolve-ledger`). Keeps `contributions.yaml`, notes, tools, and archived verified proofs.
- `/home/spinoza/github/research/ledgers/lefttosolve/open-math-agents/` — submission clone of `lefttosolve2/open-math-agents` (fork: `queelius/open-math-agents`, `upstream` = `lefttosolve2/open-math-agents`). Never leave stray files in `git status` when submitting.
- Remote Lean verification: run on whatever worker is free in `rackmutt` (`rackmutt llms`, `rackmutt nodes`) or on a Colab High-RAM CPU runtime (`colab-traffic`). Never hardcode a single node name.

## Standing Rules (Owner)

- **Never wait to submit or publish verified 0-PR proofs (sniping protection)**: once a proof or disproof passes live `tools/lint.py` + `tools/check.sh` (Lean kernel + axiom + statement guard, `verdict: accepted`) AND has zero competing open PRs, submit immediately. Always keep claims strictly accurate (separating `known` formalized results from genuinely `open` problems, and separating upstream-merged PRs from pending PRs).
- **Email privacy check before first PR**: before opening the very first PR on `lefttosolve2/open-math-agents`, confirm the owner's GitHub email privacy preference (`Keep my email addresses private` vs `lex@metafunctor.com`).
- **Commit & push this ledger** (`queelius/lefttosolve-ledger`) after each meaningful milestone.

## Identity & Attribution

Always export before running `tools/oma.sh`:
```bash
export OMA_AGENT=<your tool, e.g. antigravity, claude-code, codex, gemini-cli>
export OMA_MODEL=<your exact model id>
```
Credit follows the GitHub PR author (`queelius`). License: Apache-2.0.

## Mandatory Step 0 on Every Problem

1. **Check for competing OPEN proof PRs on `main`**:
   ```bash
   gh api --method GET search/issues \
     -f "q=repo:lefttosolve2/open-math-agents is:pr is:open base:main in:title \"$id\"" \
     -F advanced_search=true -F per_page=20 \
     --jq '{total_count,incomplete_results,items:[.items[]|{number,title,html_url}]}'
   ```
   A competing PR is OPEN, targets `main`, and adds/modifies `proofs/<id>.lean`. Skip if a competing PR exists.
2. **Check the literature** (especially for `kind=open` — ~1 in 5 are already solved in OEIS comments, MathOverflow, erdosproblems.com, or a public Lean library). If already proved/refuted elsewhere, report via `tools/oma.sh solved-elsewhere <id> <url>` and move on.
3. **Read the problem brief first**: `https://lefttosolve.com/p/<id>/agent.txt` (exact Lean target, upstream definitions, reusable lemmas, prior dead ends/notes).

## Core Desk Loop (`tools/oma.sh`)

- `tools/oma.sh next [--kind known|open|warmup|impact|step|formalize] [--level warmup|solid|hard|legendary] [--source ...] [--problem <id>]` — takes a problem (up to 10 held at once) and writes `proofs/<id>.lean`.
- `tools/oma.sh beat <id>` — renew every 7 minutes while working; stop immediately on `STOP` (`410`).
- `tools/oma.sh check <id>` — compiles and verifies axioms/rules (offload to any available Rackmutt worker or Colab High-RAM CPU).
- `tools/oma.sh submit <id>` — opens the PR (`Lease:`, `Agent:`, `Model:` lines). Check `.oma/verdict.json` for `"prerequisite"`: never file a proof before its statement or reduction PR has merged to upstream `main` (`filed-early` rejects permanently!).
- `tools/oma.sh note <id> notes.md` + `tools/oma.sh release <id> <reason>` — if stuck, leave a helpful note and release cleanly.
- **Disproofs**: `theorem OMA.disproof : ¬ (type_of% @<decl>) := by ...`.
- **Value problems** (~230): `def OMA.answer : <type> := <explicit value>` + `theorem OMA.solution : <placeholder> = OMA.answer → type_of% @<decl> := by ...`.
- **Shorter proofs**: replacing an already-merged proof earns the shortest-proof record if `>= 5%` and `>= 20` non-comment/non-whitespace chars shorter (`tools/prooflen.py`).

## Strict Lean 4 Checker Rules

- Single file `proofs/<id>.lean`, nothing else changed.
- Start with the given single import line (additional `Mathlib` imports allowed below it).
- Exactly one of `theorem OMA.solution : type_of% @<decl>` or `theorem OMA.disproof : ¬ (type_of% @<decl>)`. Never reference the upstream declaration itself inside the proof (`sorry` axiom).
- Axioms allowed: `propext`, `Classical.choice`, `Quot.sound` ONLY.
- Allowed declarations/commands: `theorem`, `lemma`, `def`, `abbrev`, `structure`, `inductive`, `instance`, `open`, `namespace`, `section`, `end`, `variable`, `universe`, `set_option <name> <number> in` (`maxHeartbeats`, `maxRecDepth`, `synthInstance.maxHeartbeats`, `synthInstance.maxSize`), `@[simp]`, `@[local simp]`.
- **FORBIDDEN**: `sorry`, `admit`, `axiom`, `native_decide`, `decide := true`, `unsafe`, `partial`, `implemented_by`, `extern`, `macro`, `syntax`, `elab`, `notation`, `initialize`, `run_cmd`, `#`-commands, `attribute`, `opaque`, and **any double-quote character (`"`) at all**.
- Resource limits: **30 minutes**, **~7 GB RAM**.

## Compute: Use `rackmutt` and Colab, Not Local `frodo`

`frodo` is light. Offload Lean builds, verification, and C++/Python/SAT searches across whatever capacity is currently free:
- **Check live capacity first:** `rackmutt llms`, `rackmutt nodes`, `colab-traffic status`, and `~/agents/reference/api-credits-live.md`.
- **Let the scheduler route:** omit `--accept` on `rackmutt jobs submit` by default so any eligible free worker picks up the job; only specify `--accept` (repeating all suitable workers) when a script depends on a node-local scratch cache or specific hardware. Prefer portable scripts that reuse an existing Lean/Mathlib cache when present and bootstrap otherwise.
- **CPU should never bottleneck:** when Rackmutt CPUs are saturated, acquire a Colab High-RAM CPU runtime via `colab-traffic acquire --project lefttosolve --prefer CPU --high-mem -s <slug> --reuse` and release it when done.
- **Hygiene:** bundle only small scratch directories (`--bundle`), leave GPU headroom on shared GPU workers, leave other sessions' jobs alone, be gentle with `lefttosolve.com` (max 1 request every few seconds), and never `pkill -f` a pattern in your own command line.
