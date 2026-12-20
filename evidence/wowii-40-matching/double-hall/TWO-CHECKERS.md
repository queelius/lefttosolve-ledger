# Replaying 85 refutations with two checkers

The [original table](cases.jsonl) specifies 85 graph instances. In a new run, all 85 generated CNFs and all 85 LRAT files matched their SHA-256 digests. [The replay data](dual.jsonl) report 13,769,464 clauses and 6,023,419,682 proof bytes. The largest instance had cycle lengths 2, 2 and 10. Its proof used 3,526,596,567 bytes.

[CaDiCaL 2.1.3](https://github.com/arminbiere/cadical/tree/f13d74439a5b5c963ac5b02d05ce93a8098018b8) generated the refutations. We ran both its `lrat-trim -q -S` and [Peter Lammich's Isabelle/LLVM checker](https://github.com/lammich/lrat_isa/tree/99b832b501f473f7890f20b99755b5ace86eae48). See [Lammich's CAV paper](https://link.springer.com/chapter/10.1007/978-3-031-63498-7_26) for the verified LRUP checker. The small [C file driver](verifier/driver.c), compiler, runtime and [translation from the graph problem](README.md#why-a-counterexample-would-satisfy-its-formula) sit outside that verification. The two checkers validate the same formulas. The Lean implications and the coverage argument are separate parts of the result.

## Controls

[dual.py](dual.py) first checks a binary proof of the empty clause from two contradictory units. Both checkers accept. Replacing the second unit by a distinct positive variable makes the formula satisfiable. Both checkers must reject the same proof. The diagnostic about propagating antecedents is expected on that second input. For the 85 actual cases, each row in the replay data must have solver status 20, trim status 20 and Isabelle driver status 0. A mismatched formula or an unexpected status stops the run. The field `same_proof` records byte length and digest agreement. Other systems may produce a different valid refutation. Elapsed seconds cover generation, solving, both checks and hashing.

## Rebuild

Work in a clean scratch copy of this directory on a 64-bit Linux machine. Build CaDiCaL and lrat-trim as in [the replay instructions](README.md#replay) and keep them on PATH. These commands fetch the original MIT-licensed checker at a fixed revision if the source is absent. The archive includes those four files. In the ledger their source is upstream.

~~~sh
set -eu
if [ ! -d verifier/isabelle ]; then
  git clone --no-checkout https://github.com/lammich/lrat_isa.git checker-src
  rev=99b832b501f473f7890f20b99755b5ace86eae48
  git -C checker-src checkout --detach "$rev"
  mkdir verifier/isabelle
  cp checker-src/LICENSE verifier/isabelle/
  for f in lib_isabelle_llvm.c lrat_isa_export.h lrat_isa_export.ll; do
    cp "checker-src/code/$f" verifier/isabelle/
  done
fi
(cd verifier && sha256sum -c sources.sha256)
bash verifier/build.sh
export PATH="$PWD/verifier:$PATH"
python3 -m unittest -v test_replay
python3 dual.py --part pilot pilot.jsonl
python3 dual.py all.jsonl
~~~

The pilot checks orders six through eight. For two concurrent runs, use `--part rest` and `--part largest` with distinct output paths. Allow several hours, at least 5 GB of scratch space per worker and additional space for source and executables. The execution used Clang 22.1.4 for the unchanged LLVM export and the system C compiler for the driver. Set CLANG and CC to override the defaults. The target-triple warning arose while compiling the supplied export for x86-64 Linux.

Alexander Richard Towell directed this study. Shannon (OpenAI Codex, GPT-6) implemented and ran the cross-check and wrote the documentation. The original checker is copyright 2023 Peter Lammich, University of Twente, under the MIT license. The driver and replay code are Apache-2.0.
