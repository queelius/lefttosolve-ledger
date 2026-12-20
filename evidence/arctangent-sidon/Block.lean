import Grid
import Count

/-! Passage from the gap polynomial to geometric observations at integer labels. -/

namespace AMMSidon
open Finset

lemma compare_scales {T U V : ℝ} (ht : 0 < T) (hu : 0 < U) (hv : 0 < V)
    (hw : 40000000*(U*V)^4 < T^2) :
    40000000*(T⁻¹)^2 < ((U⁻¹)^2)^2*((V⁻¹)^2)^2 := by
  field_simp
  linarith only [hw]

theorem local_sidon {K D q : ℝ} (hK : 1 ≤ K) (hD : 0 < D) (hq : 2 ≤ q) :
    ∃ J₀ : ℕ, 4 ≤ J₀ ∧ (∀ i ≥ J₀, 2*K < (D*q^i)^9) ∧
    ∀ S : Finset ℕ, (∀ i ∈ S, J₀ ≤ i ∧ Fits K (D*q^i)⁻¹) →
      ∀ J r : ℕ, 0 < J → 4 ≤ r → r < 16 →
        Sidon (S.filter (fun n => r*J ≤ n ∧ n < (r+1)*J)) := by
  obtain ⟨H,hH,hn⟩ := no_rectangle K
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  let M := 1+2*K+2000*H
  obtain ⟨d,hd⟩ := exists_nat_gt (max (M/D) (40000000/D^2))
  let J₀ := max 4 d
  have hlarge (i : ℕ) (hi : J₀ ≤ i) : M < D*q^i ∧ 40000000 < D^2*q^i := by
    have h₂ : (i:ℝ) ≤ (2:ℝ)^i := by exact_mod_cast (Nat.lt_two_pow_self (n:=i)).le
    have hdi : (d:ℝ) ≤ i := by exact_mod_cast (le_max_right 4 d).trans hi
    have hpow := (hdi.trans h₂).trans (pow_le_pow_left₀ (by norm_num) hq _)
    have h₁ := ((le_max_left _ _).trans_lt hd).trans_le hpow
    have h₃ := ((le_max_right _ _).trans_lt hd).trans_le hpow
    rw [mul_comm D,mul_comm (D^2)]
    exact ⟨(div_lt_iff₀ hD).mp h₁, (div_lt_iff₀ (by positivity)).mp h₃⟩
  refine ⟨J₀, le_max_left ..,?_,?_⟩
  · intro i hi
    have hm := (hlarge _ hi).1
    dsimp [M] at hm
    calc
      _ < D*q^i := by linarith
      _ = (D*q^i)^1 := by rw [pow_one]
      _ ≤ (D*q^i)^9 := pow_le_pow_right₀ (by linarith) (by decide)
  intro S hfit J r _ hr _ a h k hh hk hbox
  obtain ⟨ha,hb,hc,he⟩ := hbox
  obtain ⟨ha,ha₁,_⟩ := mem_filter.mp ha
  obtain ⟨he,_,he₂⟩ := mem_filter.mp he
  have hb := (mem_filter.mp hb).1
  have hc := (mem_filter.mp hc).1
  have hp (x : ℕ) (hx : 0 < x) : (q^x)⁻¹ ≤ 1/2 := by
    rw [←one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (hq.trans (by simpa only [pow_one] using pow_le_pow_right₀ hq1 (show 1 ≤ x by omega)))
  obtain ⟨hM,hbig⟩ := hlarge a (hfit a ha).1
  dsimp only [M] at hM
  have ht : 0 < D*q^a := by positivity
  have hsmall : 2000*H*((D*q^a)⁻¹)^2 < 1 := by
    field_simp
    nlinarith only [hH,hK,hM,sq_nonneg (D*q^a-1)]
  have hwidth : 4*(h+k) ≤ a := by
    rw [add_mul,one_mul] at he₂
    have hlow := (Nat.mul_le_mul_right J hr).trans ha₁
    omega
  have hw : 40000000*(q^h*q^k)^4 < (D*q^a)^2 := by
    rw [←pow_add,←pow_mul]
    calc
      _ ≤ 40000000*q^a := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hq1 (by omega)) (by norm_num)
      _ < D^2*q^a*q^a := mul_lt_mul_of_pos_right hbig (by positivity)
      _ = _ := by ring
  apply hn (D*q^a)⁻¹ (q^h)⁻¹ (q^k)⁻¹ (by positivity) (by positivity) (by positivity)
    (hp h hh) (hp k hk) hsmall (compare_scales (U:=q^h) (V:=q^k) ht (by positivity) (by positivity) hw)
    (hfit a ha).2
  · simpa only [pow_add,mul_inv,mul_assoc] using (hfit _ hb).2
  · simpa only [pow_add,mul_inv,mul_assoc] using (hfit _ hc).2
  · simpa only [pow_add,mul_inv,mul_assoc] using (hfit _ he).2

#print axioms local_sidon

end AMMSidon
