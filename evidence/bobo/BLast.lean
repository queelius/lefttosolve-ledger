/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
Unconditional estimates for the last harmonic endpoint (A136616).
-/
import BCantrell
import ESmall

namespace HarmonicWindow
open Real
noncomputable section

def endpoint (n : ℕ) : ℕ :=
  Nat.findGreatest (fun l => block n l ≤ 1) ⌊cantrell n⌋₊

private lemma size (n : ℕ) (hn : 2 ≤ n) :
    0 < correction n ∧ correction n < 1 ∧ (n:ℝ) ≤ cantrell n-correction n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hv : 3 ≤ 2*(n:ℝ)-1 := by linarith
  have hv0 : 0 < 2*(n:ℝ)-1 := by linarith
  have hc : 0 < correction n := by unfold correction; positivity
  have hd : correction n < 1 := by
    unfold correction
    rw [div_lt_iff₀ (by positivity)]
    have hh : (3:ℝ)^3 ≤ (2*(n:ℝ)-1)^3 := by gcongr
    linarith
  refine ⟨hc,hd,?_⟩
  unfold cantrell
  linarith only [hd, h, div_pos cbound.1 hv0, mul_lt_mul_of_pos_right elow hv0]

theorem endpoint_bounds (n : ℕ) (hn : 2 ≤ n) :
    n ≤ ⌊cantrell n-correction n⌋₊ ∧
    ⌊cantrell n-correction n⌋₊ ≤ endpoint n ∧
    endpoint n ≤ ⌊cantrell n⌋₊ ∧ ⌊cantrell n⌋₊ ≤ endpoint n + 1 := by
  obtain ⟨hp,hl,hs⟩ := size n hn
  have hlo := Nat.le_floor hs
  have h₁ : 0 ≤ cantrell n-correction n := le_trans (by positivity) hs
  have h₂ : 0 ≤ cantrell n := by linarith
  have a : ⌊cantrell n-correction n⌋₊ ≤ endpoint n := by
    unfold endpoint
    apply Nat.le_findGreatest (Nat.floor_mono (sub_le_self _ hp.le))
    exact ((cantrell_bridge _ _ hn hlo).2.2 (Nat.floor_le h₁)).le
  refine ⟨hlo,a,Nat.findGreatest_le _,?_⟩
  have hi : ⌊cantrell n⌋₊ < ⌊cantrell n-correction n⌋₊ + 2 := by
    apply (Nat.floor_lt h₂).mpr
    push_cast
    linarith only [hl,Nat.lt_floor_add_one (cantrell n-correction n)]
  omega

theorem endpoint_spec (n : ℕ) (hn : 2 ≤ n) :
    IsGreatest {l : ℕ | block n l ≤ 1} (endpoint n) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := endpoint_bounds n hn
  have hl := h₁.trans (h₂.trans h₃)
  have h : (n:ℝ) ≤ cantrell n-correction n := (size n hn).2.2
  have hc := (size n hn).1
  have hn0 : (0:ℝ) ≤ n := by positivity
  refine ⟨?_,?_⟩
  · exact Nat.findGreatest_spec (P:=fun l => block n l ≤ 1) hl
      ((block_mono n h₁).trans
        ((cantrell_bridge _ _ hn h₁).2.2 (Nat.floor_le (by linarith))).le)
  · intro l hm
    change block n l ≤ 1 at hm
    unfold endpoint
    apply Nat.le_findGreatest _ hm
    by_contra! he
    have hv := (Nat.floor_lt (show 0 ≤ cantrell n by linarith)).mp he
    exact hm.not_gt ((cantrell_bridge _ l hn (by omega)).1 hv.le)

theorem failure_window (n : ℕ) (hn : 2 ≤ n) (hbad : endpoint n ≠ ⌊cantrell n⌋₊) :
    let m := ⌊cantrell n⌋₊
    let v := 2*(n:ℝ)-1
    n ≤ m ∧ 0 < block n m - 1 ∧ block n m - 1 ≤ 1/(4*v^4) ∧
    0 < Z n m ∧ Z n m ≤ 1 ∧
    c-1/(2*v^2) < v*(2*(m:ℝ)+1-exp 1*v)/2 ∧ v*(2*(m:ℝ)+1-exp 1*v)/2 ≤ c := by
  let m := ⌊cantrell n⌋₊
  let v := 2*(n:ℝ)-1
  obtain ⟨ha,hb,hd,_⟩ := endpoint_bounds n hn
  obtain ⟨hpos,_,hs⟩ := size n hn
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hm : n ≤ m := ha.trans (hb.trans hd)
  have hlo : 1 < block n m := by
    by_contra! h'
    exact hbad (le_antisymm hd ((endpoint_spec n hn).2 (show m ∈ {l : ℕ | block n l ≤ 1} from h')))
  have ht : (m:ℝ) ≤ cantrell n := Nat.floor_le (by linarith)
  have hh := cantrell_bridge _ _ hn hm
  have hu := hh.2.1 ht
  have he : cantrell n-correction n < (m:ℝ) := by
    by_contra! h'
    exact hlo.not_ge (hh.2.2 h').le
  have hv : (n:ℝ) ≤ v := by unfold v; linarith
  have hv0 : 0 < v := by linarith
  have hn0 : 0 < (n:ℝ) := by positivity
  have hh₁ : (n:ℝ)^2 ≤ v^2 := by gcongr
  have hn₁ : 4 ≤ v^2 := by nlinarith
  have hh₂ : 4*(n:ℝ)^2 ≤ v^4 := by
    linarith only [hh₁,mul_le_mul_of_nonneg_right hn₁ (sq_nonneg v)]
  have hw : 2*exp 1*(n:ℝ)^2*(block n m-1) ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*exp 1*(n:ℝ)^2)).trans
    change 2*exp 1*(n:ℝ)^2 * (1/(4*v^4)) ≤ 1/2
    field_simp
    linarith only [hh₂, mul_lt_mul_of_pos_right ehigh (sq_pos_of_pos hn0),sq_pos_of_pos hn0]
  refine ⟨hm,sub_pos.mpr hlo,hu,?_,?_,?_,?_⟩
  · unfold Z
    exact add_pos cbound.1 (mul_pos (by positivity) (sub_pos.mpr hlo))
  · change Z n m ≤ 1
    unfold Z
    linarith only [hw,cbound.2]
  · change (exp 1*v-1)/2+c/v-1/(2*v^3) < (m:ℝ) at he
    change c-1/(2*v^2) < v*(2*(m:ℝ)+1-exp 1*v)/2
    field_simp at he ⊢
    linarith only [he]
  · change (m:ℝ) ≤ (exp 1*v-1)/2+c/v at ht
    change v*(2*(m:ℝ)+1-exp 1*v)/2 ≤ c
    field_simp at ht
    linarith only [ht]

end
end HarmonicWindow
