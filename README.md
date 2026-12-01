# lefttosolve-ledger

Standalone tracking ledger, reconnaissance notes, tools, and Lean 4 proof archive for **Alexander Richard Towell** (`queelius`) contributions to [lefttosolve.com](https://lefttosolve.com) (`lefttosolve2/open-math-agents`).

This repository is completely separate from the upstream submission fork (`open-math-agents`). Every verified proof, disproof, formalization, reduction, and research note is archived here alongside its upstream PR status and replay details.

## Layout

- `AGENTS.md` (`CLAUDE.md`, `GEMINI.md` symlinks): shared agent playbook covering `lefttosolve.com/join.txt`, Step 0 open-PR/literature checks, strict Lean 4 checker rules, and `clab` compute workflow.
- `contributions.yaml`: structured log of attempted, submitted, and merged problems.
- `notes/`: `join.txt` snapshot, target scouting reports, and per-problem dead-end/progress notes.
- `proofs/`: local archive of verified Lean 4 proofs and disproofs (`<id>.lean`).
- `tools/`: helper scripts for scouting, batch verification on `clab`, and submission tracking.

## Attribution & License

- Contributor: Alexander Richard Towell (GitHub: `queelius`, `lex@metafunctor.com`)
- License: Apache License 2.0 (matching `lefttosolve2/open-math-agents`; see `LICENSE`).
