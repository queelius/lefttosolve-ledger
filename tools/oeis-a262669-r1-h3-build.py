#!/usr/bin/env python3
"""Assemble proofs/oeis-a262669.R1.H3.lean using SWAR schedule opt_sched_swar.json."""
import json
from pathlib import Path

BASE = Path("/home/spinoza/.gemini/antigravity-cli/brain/0b4c7736-6443-4fc7-bc5a-f9ea3e1579fa/scratch/a262669")
WORK = BASE / "work"
PROOFS = WORK / "proofs"

sched = json.load(open(BASE / "opt_sched_swar.json"))
# Sanity check contiguous coverage [246, 9000)
cur = 246
for idx, (a, b, K, mc) in enumerate(sched):
    assert a == cur and a <= b <= 8999 and 1 <= mc, f"Bad block {idx}: {(a,b,K,mc)}"
    cur = b + 1
assert cur == 9000, f"End={cur} != 9000"
print(f"Schedule verified contiguous [246, 9000): {len(sched)} blocks")

p12 = (PROOFS / "H3Part12.lean").read_text()
assert p12.rstrip().endswith("end OMAA262669H3")
p12_body = p12.rstrip()[:-len("end OMAA262669H3")].rstrip() + "\n\n"
p3 = (PROOFS / "H3Part3_seg.lean").read_text().rstrip() + "\n\n"

# 1) Fast elaboration-only file (no part3_cert decide +kernel)
nosmoke = p12_body + p3 + "end OMAA262669H3\n"
assert '"' not in nosmoke, "Double quote in nosmoke!"
(PROOFS / "H3Part123_nosmoke.lean").write_text(nosmoke)
print(f"Wrote H3Part123_nosmoke.lean ({len(nosmoke)} bytes)")

# 2) Full submission file proofs/oeis-a262669.R1.H3.lean
# Partition the 7199 blocks DIRECTLY into 48 equal-weight sequential `def ... : PLift (...)`
# chunks so every `decide +kernel` runs sequentially with ~1/48th of total WHNF cache (~1.5 GB anon)!
N_CHUNKS = 48
block_weights = [K + 2 * mc for _, _, K, mc in sched]
total_w = sum(block_weights)
target_w = total_w / N_CHUNKS
chunks = []
cur_sub, cur_w = [], 0
for blk, w in zip(sched, block_weights):
    cur_sub.append(blk)
    cur_w += w
    if len(chunks) < N_CHUNKS - 1 and cur_w >= target_w:
        chunks.append((cur_sub[0][0], cur_sub[-1][1] + 1, [(b, K, mc) for _, b, K, mc in cur_sub]))
        cur_sub, cur_w = [], 0
if cur_sub:
    chunks.append((cur_sub[0][0], cur_sub[-1][1] + 1, [(b, K, mc) for _, b, K, mc in cur_sub]))
chunk_ws = [sum(K + 2 * mc for _, K, mc in tr) for _, _, tr in chunks]
print(f"Partitioned into {len(chunks)} equal-weight chunks: min_w={min(chunk_ws)}, max_w={max(chunk_ws)}, total_w={sum(chunk_ws)}")

lines = ["/-! ### Part 4: SWAR finite-range certificates for 246 <= n < 9000 and final assembly -/\n"]
for i, (start, end, triples) in enumerate(chunks):
    rows = []
    for j in range(0, len(triples), 10):
        rows.append(", ".join(f"({b},{k},{m})" for b, k, m in triples[j:j+10]))
    body = ",\n  ".join(rows)
    lines.append(f"def sc{i} : List (ℕ × ℕ × ℕ) := [\n  {body}\n]\n")
    lines.append(f"""set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_{i} :
    PLift (checkSchedV2 segTable recipPack {start} sc{i} {end} = true) :=
  ⟨by decide +kernel⟩

""")

lines.append("""theorem H3_lt_9000 (n : ℕ) (hn1 : 246 ≤ n) (hn2 : n < 9000) :
    (long n).card + 2 * (atLeastAverage n).card ≤ tot n := by
""")

for i, (start, end, _) in enumerate(chunks):
    if i < len(chunks) - 1:
        lines.append(f"  if h{i} : n < {end} then exact checkSchedV2_sound {start} {end} sc{i} part3_cert_{i}.down n (by omega) h{i}\n  else\n")
    else:
        lines.append(f"  exact checkSchedV2_sound {start} {end} sc{i} part3_cert_{i}.down n (by omega) hn2\n")

lines.append("""
theorem H3_holds : OMA.R_oeis_a262669_R1.H3 := by
  unfold OMA.R_oeis_a262669_R1.H3
  dsimp only
  intro n hn
  have hmain : (long n).card + 2 * (atLeastAverage n).card ≤ tot n := by
    by_cases h9000 : 9000 ≤ n
    · exact H3_ge_9000 n h9000
    · exact H3_lt_9000 n (by omega) (by omega)
  have hpairs : ((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun (b, d) => b.Coprime d ∧ n < b + d) = pairs n := by
    ext ⟨b, d⟩; simp [pairs]
  have hlong : (((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun (b, d) => b.Coprime d ∧ n < b + d)).filter
      (fun (b, d) => b * d < ∑ k ∈ Icc 1 n, Nat.totient k) = long n := by
    rw [hpairs]; unfold long tot; ext ⟨b, d⟩; simp only [mem_filter]
  have hala : (((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun (b, d) => b.Coprime d ∧ n < b + d)).filter
      (fun (b, d) => b * d ≤ ∑ k ∈ Icc 1 n, Nat.totient k) = atLeastAverage n := by
    rw [hpairs]; unfold atLeastAverage tot; ext ⟨b, d⟩; simp only [mem_filter]
  rw [hlong, hala]
  exact hmain

end OMAA262669H3

theorem OMA.solution : OMA.R_oeis_a262669_R1.H3 := OMAA262669H3.H3_holds
""")

full_src = p12_body + p3 + "".join(lines)
assert '"' not in full_src, "Double quote found in full_src!"
raw = full_src.encode("utf-8")
assert len(raw) <= 524288, f"File too large: {len(raw)} bytes!"
out_path = PROOFS / "oeis-a262669.R1.H3.lean"
out_path.write_text(full_src)
print(f"Wrote {out_path} ({len(raw)} bytes = {len(raw)/1024:.1f} KiB, {full_src.count(chr(10))} lines, 0 double-quotes!)")
