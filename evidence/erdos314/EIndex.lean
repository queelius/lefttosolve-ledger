/-
Alexander Richard Towell, 2026. Developed with Shannon (OpenAI Codex, GPT-6).
The parameter map is injective even after projecting to n.
-/
import EWindow

namespace HarmonicWindow

lemma q_strict : StrictMono fun k => (col k).q := by
  apply strictMono_nat_of_lt_succ
  intro k
  change (col k).q < (col (k+1)).q
  rw [q_step]
  have h := le_mul_of_one_le_left (col_growth k).2.1.le (show 1 ≤ X k by unfold X; omega)
  have := (col_growth k).1
  omega

def V (j i : ℕ) := mult i * (col (2*j)).q
def U (j i : ℕ) := mult i * (col (2*j)).p

lemma V_min (j i : ℕ) : (col (2*j)).q ≤ V j i :=
  le_mul_of_one_le_left (col_growth _).2.1.le (by unfold mult; omega)

lemma V_max {j i : ℕ} (h : tri i ≤ j) : V j i < (col (2*j+1)).q := by
  have hi : mult i ^ 2 + 1 ≤ X (2*j) := by rw [mult_sq]; unfold X; omega
  have hpos : 1 ≤ mult i := by unfold mult; omega
  have hd : mult i ≤ X (2*j) := by nlinarith only [hi,hpos]
  have hq := mul_le_mul_of_nonneg_right hd (col_growth (2*j)).2.1.le
  rw [q_step]
  exact lt_of_le_of_lt hq (lt_add_of_pos_right _ (col_growth (2*j)).1)

lemma V_sep {j i k r : ℕ} (hi : tri i ≤ j) (hj : j < k) : V j i < V k r :=
  lt_of_lt_of_le (V_max hi) ((q_strict.monotone (show 2*j+1 ≤ 2*k by omega)).trans (V_min k r))

theorem index_unique {j i k r : ℕ} (hi : tri i ≤ j) (hr : tri r ≤ k)
    (h : V j i = V k r) : j = k ∧ i = r := by
  have hj : j = k := by
    rcases lt_trichotomy j k with e|e|e
    · exact (ne_of_lt (V_sep (r:=r) hi e) h).elim
    · exact e
    · exact (ne_of_lt (V_sep (r:=i) hr e) h.symm).elim
  subst k
  have hd : mult i = mult r := mul_right_cancel₀ (col_growth (2*j)).2.1.ne' h
  unfold mult at hd
  exact ⟨rfl,by omega⟩

def entry (x : ℕ × ℕ) : ℕ × ℕ :=
  (((V x.1 x.2 + 1)/2).toNat, ((U x.1 x.2 - 1)/2).toNat)

lemma entry_facts (j i : ℕ) (h : 1 ≤ j) :
    2 ≤ (entry (j,i)).1 ∧ (entry (j,i)).1 ≤ (entry (j,i)).2 ∧
    2*((entry (j,i)).2:ℤ)+1 = U j i ∧ 2*((entry (j,i)).1:ℤ)-1 = V j i := by
  have ho : mult i % 2 = 1 := by unfold mult; omega
  have hu : U j i % 2 = 1 := by
    unfold U
    rw [Int.mul_emod, ho, (col_odd _).1]
    decide
  have hv : V j i % 2 = 1 := by
    unfold V
    rw [Int.mul_emod, ho, (col_odd _).2.1]
    decide
  have l : 71 ≤ V j i := by
    exact (column_large (2*j) (by omega) (mult i) (by unfold mult; omega)).1
  have lt : V j i < U j i :=
    mul_lt_mul_of_pos_left (col_growth _).2.2.2.1 (by unfold mult; omega)
  simp only [entry]
  omega

theorem unique_end (n l m : ℕ) (hn : 2 ≤ n) (hl : n ≤ l) (hm : n ≤ m)
    (zl : 0 < Z n l ∧ Z n l ≤ 1) (zm : 0 < Z n m ∧ Z n m ≤ 1) : l = m := by
  obtain ⟨i,j,_,hi,hl',hv⟩ := (triangular_window _ _ hn hl).mp zl
  obtain ⟨r,k,_,hr,hm',hw⟩ := (triangular_window _ _ hn hm).mp zm
  obtain ⟨rfl,rfl⟩ := index_unique hi hr (hv.symm.trans hw)
  omega

/-- Last column whose first entry has starting index at most N. -/
def last (N : ℕ) := Nat.findGreatest (fun j => (col (2*j)).q ≤ 2*(N:ℤ)-1) N

lemma last_iff (N j : ℕ) (h : 1 ≤ N) :
    j ≤ last N ↔ (col (2*j)).q ≤ 2*(N:ℤ)-1 := by
  constructor
  · intro hj
    have h₀ : (col (2*0)).q ≤ 2*(N:ℤ)-1 := by change (1:ℤ) ≤ _; omega
    have hl : (col (2*last N)).q ≤ 2*(N:ℤ)-1 :=
      Nat.findGreatest_spec (P := fun j => (col (2*j)).q ≤ 2*(N:ℤ)-1) (Nat.zero_le N) h₀
    exact (q_strict.monotone (show 2*j ≤ 2*last N by omega)).trans hl
  · intro hq
    have := (col_growth (2*j)).2.2.1
    exact Nat.le_findGreatest (by omega) hq

def width (j : ℕ) := (1+Nat.sqrt (8*j+1))/2
def partialWidth (N j : ℕ) :=
  min (width j) (((2*N-1)/(col (2*j)).q.toNat+1)/2)

lemma width_iff (i j : ℕ) : i < width j ↔ tri i ≤ j := by
  have h₁ : (2*i+1)^2 = 8*tri i+1 := by nlinarith only [tri_twice i]
  unfold width
  rw [show i < (1+Nat.sqrt (8*j+1))/2 ↔ 2*i+1 ≤ Nat.sqrt (8*j+1) by omega,
    Nat.le_sqrt',h₁]
  omega

lemma partial_iff (N i j : ℕ) (hN : 1 ≤ N) :
    i < partialWidth N j ↔ tri i ≤ j ∧ V j i ≤ 2*(N:ℤ)-1 := by
  have hq := (col_growth (2*j)).2.1
  have hp : 0 < (col (2*j)).q.toNat := by omega
  unfold partialWidth
  rw [lt_min_iff, width_iff]
  apply and_congr_right'
  rw [show i < ((2*N-1)/(col (2*j)).q.toNat+1)/2 ↔
      2*i+1 ≤ (2*N-1)/(col (2*j)).q.toNat by omega, Nat.le_div_iff_mul_le hp]
  have h : (2*i+1)*(col (2*j)).q.toNat ≤ 2*N-1 ↔
      (↑((2*i+1)*(col (2*j)).q.toNat):ℤ) ≤ ((2*N-1:ℕ):ℤ) := by omega
  rw [h, Nat.cast_sub (by omega), Nat.cast_mul, Int.toNat_of_nonneg hq.le]
  unfold V mult
  push_cast
  rfl

end HarmonicWindow
