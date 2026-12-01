import OMAReductions.R_mse_4941096_R2

-- Step mse-4941096.R2.H1: hypothesis H1 of reduction mse-4941096.R2
-- Credit: @queelius

namespace Mse4941096H1

open OMA.S_mse_4941096 OMA.R_mse_4941096_R2

private lemma no_closed_finset (out : ℤ → Finset ℤ)
    (hconn : ∀ u w, Relation.ReflTransGen (fun i j => j ∈ out i) u w)
    (K : Finset ℤ) (hKne : K.Nonempty) (hK : ∀ u ∈ K, out u ⊆ K) : False := by
  obtain ⟨a, ha⟩ := hKne
  have hall : ∀ z : ℤ, z ∈ K := by
    intro z
    induction hconn a z with
    | refl => exact ha
    | tail _ hstep ih => exact hK _ ih hstep
  let m : ℕ := (K.image Int.natAbs).sup id + 1
  have hm : (m : ℤ) ∈ K := hall (m : ℤ)
  have hmem : m ∈ K.image Int.natAbs := by
    refine Finset.mem_image.mpr ⟨(m : ℤ), hm, ?_⟩
    exact Int.natAbs_natCast m
  have hle : m ≤ (K.image Int.natAbs).sup id := Finset.le_sup (f := id) hmem
  omega

private lemma set2_comm {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α) = {b, a} := by
  ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h => by rcases h with rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl <;> simp⟩

private lemma set3_bac {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, a, c} := by
  ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩

private lemma set3_bca {α : Type*} [DecidableEq α] (a b c : α) :
    ({b, c, a} : Finset α) = {a, b, c} := by
  ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩

private lemma set3_cab {α : Type*} [DecidableEq α] (a b c : α) :
    ({c, a, b} : Finset α) = {a, b, c} := by
  ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩

private lemma set3_cba {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, b, a} := by
  ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩

private lemma card_insert_eq {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (ha : a ∉ s) :
    (insert a s).card = s.card + 1 := by
  have hdisj : Disjoint ({a} : Finset α) s := by
    rw [Finset.disjoint_singleton_left]
    exact ha
  have heq : insert a s = {a} ∪ s := Finset.insert_eq a s
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  omega

private lemma card_three_set {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  have h1 : b ∉ ({c} : Finset α) := by simp [hbc]
  have h2 : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
  rw [card_insert_eq a {b, c} h2, card_insert_eq b {c} h1, Finset.card_singleton]

private lemma card_two_set {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ({a, b} : Finset α).card = 2 := by
  have h1 : a ∉ ({b} : Finset α) := by simp [hab]
  rw [card_insert_eq a {b} h1, Finset.card_singleton]

private lemma biUnion_three_sdiff (out : ℤ → Finset ℤ) (a b c : ℤ) :
    let B : Finset ℤ := {a, b, c}
    B.biUnion out \ B = (out a \ B) ∪ (out b \ B) ∪ (out c \ B) := by
  intro B; ext t
  simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_union, B, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨u, hu, htu⟩, htB⟩
    rcases hu with rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨htu, htB⟩)
    · exact Or.inl (Or.inr ⟨htu, htB⟩)
    · exact Or.inr ⟨htu, htB⟩
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact ⟨⟨a, Or.inl rfl, h1⟩, h2⟩
    · exact ⟨⟨b, Or.inr (Or.inl rfl), h1⟩, h2⟩
    · exact ⟨⟨c, Or.inr (Or.inr rfl), h1⟩, h2⟩

private lemma card3_cycle (out : ℤ → Finset ℤ)
    (hirr : ∀ u, u ∉ out u) (hasym : ∀ u w, w ∈ out u → u ∉ out w)
    (B : Finset ℤ) (hB : B.card = 3) (hcyc : ∀ w ∈ B, ∃ u ∈ B, u ∈ out w) :
    ∃ a b c : ℤ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ B = {a, b, c} ∧
      b ∈ out a ∧ c ∈ out b ∧ a ∈ out c := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hB
  obtain ⟨u, huB, hua⟩ := hcyc a (by simp)
  have hu_ne : u ≠ a := fun h => hirr a (h ▸ hua)
  simp only [Finset.mem_insert, Finset.mem_singleton] at huB
  rcases huB with hu | hu | hu
  · exact absurd hu hu_ne
  · rw [hu] at hua
    obtain ⟨w, hwB, hwb⟩ := hcyc b (by simp)
    have hwb1 : w ≠ b := fun h => hirr b (h ▸ hwb)
    have hwb2 : w ≠ a := fun h => hasym a b hua (h ▸ hwb)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwB
    have hwc : w = c := by rcases hwB with h | h | h <;> tauto
    rw [hwc] at hwb
    obtain ⟨z, hzB, hzc⟩ := hcyc c (by simp)
    have hzc1 : z ≠ c := fun h => hirr c (h ▸ hzc)
    have hzc2 : z ≠ b := fun h => hasym b c hwb (h ▸ hzc)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzB
    have hza : z = a := by rcases hzB with h | h | h <;> tauto
    rw [hza] at hzc
    exact ⟨a, b, c, hab, hac, hbc, rfl, hua, hwb, hzc⟩
  · rw [hu] at hua
    obtain ⟨w, hwB, hwc⟩ := hcyc c (by simp)
    have hwc1 : w ≠ c := fun h => hirr c (h ▸ hwc)
    have hwc2 : w ≠ a := fun h => hasym a c hua (h ▸ hwc)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwB
    have hwb : w = b := by rcases hwB with h | h | h <;> tauto
    rw [hwb] at hwc
    obtain ⟨z, hzB, hzb⟩ := hcyc b (by simp)
    have hzb1 : z ≠ b := fun h => hirr b (h ▸ hzb)
    have hzb2 : z ≠ c := fun h => hasym c b hwc (h ▸ hzb)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzB
    have hza : z = a := by rcases hzB with h | h | h <;> tauto
    rw [hza] at hzb
    refine ⟨a, c, b, hac, hab, hbc.symm, ?_, hua, hwc, hzb⟩
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma out_eq_insert_sdiff (out : ℤ → Finset ℤ)
    (hirr : ∀ u, u ∉ out u) (hasym : ∀ u w, w ∈ out u → u ∉ out w)
    {a b c : ℤ} (hab_out : b ∈ out a) (hca_out : a ∈ out c) :
    out a = insert b (out a \ ({a, b, c} : Finset ℤ)) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxb : x = b
    · exact Or.inl hxb
    · refine Or.inr ⟨hx, ?_⟩
      rintro (h | h | h)
      · exact hirr a (h ▸ hx)
      · exact hxb h
      · exact hasym c a hca_out (h ▸ hx)
  · rintro (rfl | ⟨hx, _⟩)
    · exact hab_out
    · exact hx

private lemma cycle_budget (out : ℤ → Finset ℤ)
    (hirr : ∀ u, u ∉ out u) (hasym : ∀ u w, w ∈ out u → u ∉ out w)
    (heq : ∀ u, (out u).card = (second out u).card)
    {a b c : ℤ} (_hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c)
    (hab_out : b ∈ out a) (hbc_out : c ∈ out b) (hca_out : a ∈ out c) :
    let B : Finset ℤ := {a, b, c}
    let S : Finset ℤ := B.biUnion out \ B
    let A : Finset ℤ := out a \ B
    let B' : Finset ℤ := out b \ B
    let E : ℤ → Finset ℤ := fun u => out u \ (B ∪ S)
    (B' \ A).card + (A.biUnion E).card ≤ A.card := by
  intro B S A B' E
  have hoa : out a = insert b A := out_eq_insert_sdiff out hirr hasym hab_out hca_out
  have hbA : b ∉ A := by simp [A, B]
  have hcard_oa : (out a).card = A.card + 1 := by
    rw [hoa, card_insert_eq b A hbA]
  have hc_sec : c ∈ second out a := by
    simp only [second, Finset.mem_sdiff, Finset.mem_biUnion]
    refine ⟨⟨b, hab_out, hbc_out⟩, ?_⟩
    exact hasym c a hca_out
  have hBA_sec : B' \ A ⊆ second out a := by
    intro y hy
    simp only [Finset.mem_sdiff, B', A, B, Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [second, Finset.mem_sdiff, Finset.mem_biUnion]
    refine ⟨⟨b, hab_out, hy.1.1⟩, ?_⟩
    intro hya
    exact hy.2 ⟨hya, hy.1.2⟩
  have hAE_sec : A.biUnion E ⊆ second out a := by
    intro z hz
    simp only [Finset.mem_biUnion, E, Finset.mem_sdiff, Finset.mem_union] at hz
    obtain ⟨u, huA, hzu, hznBS⟩ := hz
    have hua : u ∈ out a := (Finset.mem_sdiff.mp huA).1
    simp only [second, Finset.mem_sdiff, Finset.mem_biUnion]
    refine ⟨⟨u, hua, hzu⟩, ?_⟩
    intro hza
    apply hznBS
    by_cases hzB : z ∈ B
    · exact Or.inl hzB
    · refine Or.inr (Finset.mem_sdiff.mpr ⟨?_, hzB⟩)
      exact Finset.mem_biUnion.mpr ⟨a, by simp [B], hza⟩
  have hsub : ({c} : Finset ℤ) ∪ (B' \ A) ∪ (A.biUnion E) ⊆ second out a := by
    intro z hz
    simp only [Finset.mem_union, Finset.mem_singleton] at hz
    rcases hz with (rfl | h) | h
    · exact hc_sec
    · exact hBA_sec h
    · exact hAE_sec h
  have hd1 : Disjoint ({c} : Finset ℤ) (B' \ A) := by
    rw [Finset.disjoint_singleton_left]
    simp [B', B]
  have hd2 : Disjoint (({c} : Finset ℤ) ∪ (B' \ A)) (A.biUnion E) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_biUnion, E, Finset.mem_sdiff, Finset.mem_union] at hz2
    obtain ⟨_, _, _, hznBS⟩ := hz2
    simp only [Finset.mem_union, Finset.mem_singleton] at hz1
    rcases hz1 with rfl | hzBA
    · exact hznBS (Or.inl (by simp [B]))
    · apply hznBS; right
      have h1 := (Finset.mem_sdiff.mp hzBA).1
      have h2 := Finset.mem_sdiff.mp h1
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨b, by simp [B], h2.1⟩, h2.2⟩
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_singleton, ← heq a, hcard_oa] at hcard_le
  omega

private lemma kill_pair (out : ℤ → Finset ℤ)
    (hirr : ∀ u, u ∉ out u) (hasym : ∀ u w, w ∈ out u → u ∉ out w)
    (hmin : ∀ u, 3 ≤ (out u).card)
    {a b c x y z : ℤ}
    (_hxy : x ≠ y) (_hxz : x ≠ z) (_hyz : y ≠ z)
    (hx_in : x ∈ out a ∧ x ∈ out b ∧ x ∈ out c)
    (hy_in : y ∈ out a ∧ y ∈ out b ∧ y ∈ out c)
    (hEx : (out x \ ({a, b, c, x, y, z} : Finset ℤ)).card ≤ 1)
    (hEy : (out y \ ({a, b, c, x, y, z} : Finset ℤ)).card ≤ 1) : False := by
  let U : Finset ℤ := {a, b, c, x, y, z}
  change (out x \ U).card ≤ 1 at hEx
  change (out y \ U).card ≤ 1 at hEy
  have hsub_x : out x ⊆ ({y, z} : Finset ℤ) ∪ (out x \ U) := by
    intro w hw
    by_cases hwU : w ∈ U
    · apply Finset.mem_union_left
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hwU ⊢
      rcases hwU with h | h | h | h | h | h
      · exact absurd (h ▸ hw) (hasym a x hx_in.1)
      · exact absurd (h ▸ hw) (hasym b x hx_in.2.1)
      · exact absurd (h ▸ hw) (hasym c x hx_in.2.2)
      · exact absurd (h ▸ hw) (hirr x)
      · exact Or.inl h
      · exact Or.inr h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hwU⟩)
  have hxy_out : y ∈ out x := by
    by_contra hny
    have hsub' : out x ⊆ ({z} : Finset ℤ) ∪ (out x \ U) := by
      intro w hw
      have h1 := hsub_x hw
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
      rcases h1 with (h | h) | h2
      · exact absurd (h ▸ hw) hny
      · exact Or.inl h
      · exact Or.inr h2
    have hc := (hmin x).trans (Finset.card_le_card hsub')
    have hc2 := hc.trans (Finset.card_union_le _ _)
    rw [Finset.card_singleton] at hc2
    omega
  have hsub_y : out y ⊆ ({x, z} : Finset ℤ) ∪ (out y \ U) := by
    intro w hw
    by_cases hwU : w ∈ U
    · apply Finset.mem_union_left
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hwU ⊢
      rcases hwU with h | h | h | h | h | h
      · exact absurd (h ▸ hw) (hasym a y hy_in.1)
      · exact absurd (h ▸ hw) (hasym b y hy_in.2.1)
      · exact absurd (h ▸ hw) (hasym c y hy_in.2.2)
      · exact Or.inl h
      · exact absurd (h ▸ hw) (hirr y)
      · exact Or.inr h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hwU⟩)
  have hyx_out : x ∈ out y := by
    by_contra hnx
    have hsub' : out y ⊆ ({z} : Finset ℤ) ∪ (out y \ U) := by
      intro w hw
      have h1 := hsub_y hw
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
      rcases h1 with (h | h) | h2
      · exact absurd (h ▸ hw) hnx
      · exact Or.inl h
      · exact Or.inr h2
    have hc := (hmin y).trans (Finset.card_le_card hsub')
    have hc2 := hc.trans (Finset.card_union_le _ _)
    rw [Finset.card_singleton] at hc2
    omega
  exact hasym x y hxy_out hyx_out

private lemma kill_case4 (out : ℤ → Finset ℤ)
    (hirr : ∀ u, u ∉ out u) (hasym : ∀ u w, w ∈ out u → u ∉ out w)
    (heq : ∀ u, (out u).card = (second out u).card)
    (hmin : ∀ u, 3 ≤ (out u).card)
    {a b c x y z : ℤ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdisj : Disjoint ({a, b, c} : Finset ℤ) ({x, y, z} : Finset ℤ))
    (hab_out : b ∈ out a) (hbc_out : c ∈ out b) (hca_out : a ∈ out c)
    (hA : out a \ ({a, b, c} : Finset ℤ) = {x, y})
    (hB' : out b \ ({a, b, c} : Finset ℤ) = {y, z})
    (hC : out c \ ({a, b, c} : Finset ℤ) = {x, y, z}) : False := by
  let B : Finset ℤ := {a, b, c}
  let S : Finset ℤ := {x, y, z}
  let U : Finset ℤ := B ∪ S
  let E : ℤ → Finset ℤ := fun u => out u \ U
  have hS_eq : B.biUnion out \ B = S := by
    dsimp only [B, S]
    rw [biUnion_three_sdiff, hA, hB', hC]
    ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hbudA := cycle_budget out hirr hasym heq hab hac hbc hab_out hbc_out hca_out
  have hbudB := cycle_budget out hirr hasym heq hbc hab.symm hac.symm hbc_out hca_out hab_out
  have hBrot : ({b, c, a} : Finset ℤ) = B := by ext t; simp [B]; tauto
  dsimp only at hbudA hbudB
  rw [hS_eq, hA, hB'] at hbudA
  rw [hBrot, hS_eq, hB', hC] at hbudB
  have hBA_card : (({y, z} : Finset ℤ) \ {x, y}).card = 1 := by
    have : ({y, z} : Finset ℤ) \ {x, y} = {z} := by
      ext t; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h2⟩ <;> tauto
      · rintro rfl; exact ⟨Or.inr rfl, by rintro (h | h); exact hxz h.symm; exact hyz h.symm⟩
    rw [this, Finset.card_singleton]
  have hCB_card : (({x, y, z} : Finset ℤ) \ {y, z}).card = 1 := by
    have : ({x, y, z} : Finset ℤ) \ {y, z} = {x} := by
      ext t; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h2⟩ <;> tauto
      · rintro rfl; exact ⟨Or.inl rfl, by rintro (h | h); exact hxy h; exact hxz h⟩
    rw [this, Finset.card_singleton]
  have hExy : (({x, y} : Finset ℤ).biUnion E).card ≤ 1 := by
    have h2 := card_two_set hxy
    rw [hBA_card, h2] at hbudA
    exact Nat.le_of_add_le_add_left (a := 1) (by omega)
  have hEyz : (({y, z} : Finset ℤ).biUnion E).card ≤ 1 := by
    have h2 := card_two_set hyz
    rw [hCB_card, h2] at hbudB
    exact Nat.le_of_add_le_add_left (a := 1) (by omega)
  have hEy_le : (E y).card ≤ 1 := (Finset.card_le_card (Finset.subset_biUnion_of_mem E (by simp : y ∈ ({x, y} : Finset ℤ)))).trans hExy
  have hEz_le : (E z).card ≤ 1 := (Finset.card_le_card (Finset.subset_biUnion_of_mem E (by simp : z ∈ ({y, z} : Finset ℤ)))).trans hEyz
  have hxa : x ∈ out a := (Finset.mem_sdiff.mp (hA ▸ (by simp : x ∈ ({x, y} : Finset ℤ)))).1
  have hya : y ∈ out a := (Finset.mem_sdiff.mp (hA ▸ (by simp : y ∈ ({x, y} : Finset ℤ)))).1
  have hyb : y ∈ out b := (Finset.mem_sdiff.mp (hB' ▸ (by simp : y ∈ ({y, z} : Finset ℤ)))).1
  have hzb : z ∈ out b := (Finset.mem_sdiff.mp (hB' ▸ (by simp : z ∈ ({y, z} : Finset ℤ)))).1
  have hxc : x ∈ out c := (Finset.mem_sdiff.mp (hC ▸ (by simp : x ∈ ({x, y, z} : Finset ℤ)))).1
  have hyc : y ∈ out c := (Finset.mem_sdiff.mp (hC ▸ (by simp : y ∈ ({x, y, z} : Finset ℤ)))).1
  have hzc : z ∈ out c := (Finset.mem_sdiff.mp (hC ▸ (by simp : z ∈ ({x, y, z} : Finset ℤ)))).1
  have hsub_y : out y ⊆ ({x, z} : Finset ℤ) ∪ E y := by
    intro t ht
    by_cases htU : t ∈ U
    · apply Finset.mem_union_left
      simp only [U, B, S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at htU ⊢
      rcases htU with (h | h | h) | (h | h | h)
      · exact absurd (h ▸ ht) (hasym a y hya)
      · exact absurd (h ▸ ht) (hasym b y hyb)
      · exact absurd (h ▸ ht) (hasym c y hyc)
      · exact Or.inl h
      · exact absurd (h ▸ ht) (hirr y)
      · exact Or.inr h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht, htU⟩)
  have hEy_card : (E y).card = 1 := by
    have h1 := (hmin y).trans ((Finset.card_le_card hsub_y).trans (Finset.card_union_le _ _))
    rw [card_two_set hxz] at h1
    omega
  obtain ⟨w, hEw⟩ := Finset.card_eq_one.mp hEy_card
  have hEx_sub : E x ⊆ {w} := by
    have hsub1 : {w} ⊆ ({x, y} : Finset ℤ).biUnion E := by
      rw [← hEw]; exact Finset.subset_biUnion_of_mem E (by simp)
    have heq1 : ({x, y} : Finset ℤ).biUnion E = {w} :=
      (Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_singleton]; exact hExy)).symm
    rw [← heq1]; exact Finset.subset_biUnion_of_mem E (by simp)
  have hyx : x ∈ out y := by
    by_contra hnx
    have hsub' : out y ⊆ ({z} : Finset ℤ) ∪ E y := by
      intro t ht
      rcases Finset.mem_union.mp (hsub_y ht) with h1 | h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h
        · exact absurd (h ▸ ht) hnx
        · exact Finset.mem_union_left _ (by rw [h]; simp)
      · exact Finset.mem_union_right _ h2
    have h1 := (hmin y).trans ((Finset.card_le_card hsub').trans (Finset.card_union_le _ _))
    rw [Finset.card_singleton, hEy_card] at h1; omega
  have hyz_out : z ∈ out y := by
    by_contra hnz
    have hsub' : out y ⊆ ({x} : Finset ℤ) ∪ E y := by
      intro t ht
      rcases Finset.mem_union.mp (hsub_y ht) with h1 | h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h
        · exact Finset.mem_union_left _ (by rw [h]; simp)
        · exact absurd (h ▸ ht) hnz
      · exact Finset.mem_union_right _ h2
    have h1 := (hmin y).trans ((Finset.card_le_card hsub').trans (Finset.card_union_le _ _))
    rw [Finset.card_singleton, hEy_card] at h1; omega
  have hxz_out : z ∈ out x := by
    by_contra hnz
    have hsub_x : out x ⊆ ({b} : Finset ℤ) ∪ {w} := by
      intro t ht
      by_cases htU : t ∈ U
      · apply Finset.mem_union_left
        simp only [U, B, S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at htU ⊢
        rcases htU with (h | h | h) | (h | h | h)
        · exact absurd (h ▸ ht) (hasym a x hxa)
        · exact h
        · exact absurd (h ▸ ht) (hasym c x hxc)
        · exact absurd (h ▸ ht) (hirr x)
        · exact absurd (h ▸ ht) (hasym y x hyx)
        · exact absurd (h ▸ ht) hnz
      · exact Finset.mem_union_right _ (hEx_sub (Finset.mem_sdiff.mpr ⟨ht, htU⟩))
    have h1 := (hmin x).trans ((Finset.card_le_card hsub_x).trans (Finset.card_union_le _ _))
    rw [Finset.card_singleton, Finset.card_singleton] at h1; omega
  have hsub_z : out z ⊆ ({a} : Finset ℤ) ∪ E z := by
    intro t ht
    by_cases htU : t ∈ U
    · apply Finset.mem_union_left
      simp only [U, B, S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at htU ⊢
      rcases htU with (h | h | h) | (h | h | h)
      · exact h
      · exact absurd (h ▸ ht) (hasym b z hzb)
      · exact absurd (h ▸ ht) (hasym c z hzc)
      · exact absurd (h ▸ ht) (hasym x z hxz_out)
      · exact absurd (h ▸ ht) (hasym y z hyz_out)
      · exact absurd (h ▸ ht) (hirr z)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht, htU⟩)
  have h1 := (hmin z).trans ((Finset.card_le_card hsub_z).trans (Finset.card_union_le _ _))
  rw [Finset.card_singleton] at h1
  omega

private lemma kill_case1 (out : ℤ → Finset ℤ)
    (hirr : ∀ u, u ∉ out u) (hasym : ∀ u w, w ∈ out u → u ∉ out w)
    (hconn : ∀ u w, Relation.ReflTransGen (fun i j => j ∈ out i) u w)
    (heq : ∀ u, (out u).card = (second out u).card)
    (hmin : ∀ u, 3 ≤ (out u).card)
    {a b c x y z : ℤ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdisj : Disjoint ({a, b, c} : Finset ℤ) ({x, y, z} : Finset ℤ))
    (hab_out : b ∈ out a) (hbc_out : c ∈ out b) (hca_out : a ∈ out c)
    (hA : out a \ ({a, b, c} : Finset ℤ) = {x, y})
    (hB' : out b \ ({a, b, c} : Finset ℤ) = {x, y})
    (hC : out c \ ({a, b, c} : Finset ℤ) = {y, z}) : False := by
  let B : Finset ℤ := {a, b, c}
  let S : Finset ℤ := {x, y, z}
  let U : Finset ℤ := B ∪ S
  let E : ℤ → Finset ℤ := fun u => out u \ U
  have hS_eq : B.biUnion out \ B = S := by
    dsimp only [B, S]
    rw [biUnion_three_sdiff, hA, hB', hC]
    ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hbudB := cycle_budget out hirr hasym heq hbc hab.symm hac.symm hbc_out hca_out hab_out
  have hbudC := cycle_budget out hirr hasym heq hac.symm hbc.symm hab hca_out hab_out hbc_out
  have hBrot1 : ({b, c, a} : Finset ℤ) = B := by ext t; simp [B]; tauto
  have hBrot2 : ({c, a, b} : Finset ℤ) = B := by ext t; simp [B]; tauto
  dsimp only at hbudB hbudC
  rw [hBrot1, hS_eq, hB', hC] at hbudB
  rw [hBrot2, hS_eq, hC, hA] at hbudC
  have hCB_card : (({y, z} : Finset ℤ) \ {x, y}).card = 1 := by
    have : ({y, z} : Finset ℤ) \ {x, y} = {z} := by
      ext t; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h2⟩ <;> tauto
      · rintro rfl; exact ⟨Or.inr rfl, by rintro (h | h); exact hxz h.symm; exact hyz h.symm⟩
    rw [this, Finset.card_singleton]
  have hAC_card : (({x, y} : Finset ℤ) \ {y, z}).card = 1 := by
    have : ({x, y} : Finset ℤ) \ {y, z} = {x} := by
      ext t; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h2⟩ <;> tauto
      · rintro rfl; exact ⟨Or.inl rfl, by rintro (h | h); exact hxy h; exact hxz h⟩
    rw [this, Finset.card_singleton]
  have hExy : (({x, y} : Finset ℤ).biUnion E).card ≤ 1 := by
    change (({y, z} : Finset ℤ) \ {x, y}).card + (({x, y} : Finset ℤ).biUnion E).card ≤ ({x, y} : Finset ℤ).card at hbudB
    rw [hCB_card, card_two_set hxy] at hbudB; omega
  have hEyz : (({y, z} : Finset ℤ).biUnion E).card ≤ 1 := by
    change (({x, y} : Finset ℤ) \ {y, z}).card + (({y, z} : Finset ℤ).biUnion E).card ≤ ({y, z} : Finset ℤ).card at hbudC
    rw [hAC_card, card_two_set hyz] at hbudC; omega
  have hxa : x ∈ out a := (Finset.mem_sdiff.mp (hA ▸ (by simp : x ∈ ({x, y} : Finset ℤ)))).1
  have hya : y ∈ out a := (Finset.mem_sdiff.mp (hA ▸ (by simp : y ∈ ({x, y} : Finset ℤ)))).1
  have hxb : x ∈ out b := (Finset.mem_sdiff.mp (hB' ▸ (by simp : x ∈ ({x, y} : Finset ℤ)))).1
  have hyb : y ∈ out b := (Finset.mem_sdiff.mp (hB' ▸ (by simp : y ∈ ({x, y} : Finset ℤ)))).1
  have hyc : y ∈ out c := (Finset.mem_sdiff.mp (hC ▸ (by simp : y ∈ ({y, z} : Finset ℤ)))).1
  have hzc : z ∈ out c := (Finset.mem_sdiff.mp (hC ▸ (by simp : z ∈ ({y, z} : Finset ℤ)))).1
  have hsub_y : out y ⊆ ({x, z} : Finset ℤ) ∪ E y := by
    intro t ht
    by_cases htU : t ∈ U
    · apply Finset.mem_union_left
      simp only [U, B, S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at htU ⊢
      rcases htU with (h | h | h) | (h | h | h)
      · exact absurd (h ▸ ht) (hasym a y hya)
      · exact absurd (h ▸ ht) (hasym b y hyb)
      · exact absurd (h ▸ ht) (hasym c y hyc)
      · exact Or.inl h
      · exact absurd (h ▸ ht) (hirr y)
      · exact Or.inr h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht, htU⟩)
  have hEy_le : (E y).card ≤ 1 := (Finset.card_le_card (Finset.subset_biUnion_of_mem E (by simp : y ∈ ({x, y} : Finset ℤ)))).trans hExy
  have hEy_card : (E y).card = 1 := by
    have h1 := (hmin y).trans ((Finset.card_le_card hsub_y).trans (Finset.card_union_le _ _))
    rw [card_two_set hxz] at h1; omega
  obtain ⟨w, hEw⟩ := Finset.card_eq_one.mp hEy_card
  have hwU : w ∉ U := (Finset.mem_sdiff.mp (hEw ▸ (by simp : w ∈ ({w} : Finset ℤ)))).2
  have hEx_sub : E x ⊆ {w} := by
    have hsub1 : {w} ⊆ ({x, y} : Finset ℤ).biUnion E := by
      rw [← hEw]; exact Finset.subset_biUnion_of_mem E (by simp)
    have heq1 : ({x, y} : Finset ℤ).biUnion E = {w} :=
      (Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_singleton]; exact hExy)).symm
    rw [← heq1]; exact Finset.subset_biUnion_of_mem E (by simp)
  have hEz_sub : E z ⊆ {w} := by
    have hsub1 : {w} ⊆ ({y, z} : Finset ℤ).biUnion E := by
      rw [← hEw]; exact Finset.subset_biUnion_of_mem E (by simp)
    have heq1 : ({y, z} : Finset ℤ).biUnion E = {w} :=
      (Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_singleton]; exact hEyz)).symm
    rw [← heq1]; exact Finset.subset_biUnion_of_mem E (by simp)
  have hwx : w ≠ x := fun h => hwU (Finset.mem_union_right _ (by rw [h]; simp [S]))
  have hwz : w ≠ z := fun h => hwU (Finset.mem_union_right _ (by rw [h]; simp [S]))
  have hoy : out y = {x, z, w} := by
    have hsub : out y ⊆ {x, z, w} := by
      intro t ht
      rcases Finset.mem_union.mp (hsub_y ht) with h1 | h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢; tauto
      · rw [hEw, Finset.mem_singleton] at h2; subst h2; simp
    exact Finset.eq_of_subset_of_card_le hsub (by rw [card_three_set hxz hwx.symm hwz.symm]; exact hmin y)
  have hyx : x ∈ out y := by rw [hoy]; simp
  have hyz_out : z ∈ out y := by rw [hoy]; simp
  have hyw : w ∈ out y := by rw [hoy]; simp
  have hwc : w ≠ c := fun h => hwU (Finset.mem_union_left _ (by rw [h]; simp [B]))
  have hcz : c ≠ z := fun h =>
    Finset.disjoint_left.mp hdisj (by simp : c ∈ ({a, b, c} : Finset ℤ)) (by rw [h]; simp)
  have hox : out x = {c, z, w} := by
    have hsub : out x ⊆ {c, z, w} := by
      intro t ht
      by_cases htU : t ∈ U
      · simp only [U, B, S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at htU ⊢
        rcases htU with (h | h | h) | (h | h | h)
        · exact absurd (h ▸ ht) (hasym a x hxa)
        · exact absurd (h ▸ ht) (hasym b x hxb)
        · exact Or.inl h
        · exact absurd (h ▸ ht) (hirr x)
        · exact absurd (h ▸ ht) (hasym y x hyx)
        · exact Or.inr (Or.inl h)
      · have htw := Finset.mem_singleton.mp (hEx_sub (Finset.mem_sdiff.mpr ⟨ht, htU⟩))
        rw [htw]; simp
    exact Finset.eq_of_subset_of_card_le hsub (by rw [card_three_set hcz hwc.symm hwz.symm]; exact hmin x)
  have hxz_out : z ∈ out x := by rw [hox]; simp
  have hxc_out : c ∈ out x := by rw [hox]; simp
  have hwa : w ≠ a := fun h => hwU (Finset.mem_union_left _ (by rw [h]; simp [B]))
  have hwb : w ≠ b := fun h => hwU (Finset.mem_union_left _ (by rw [h]; simp [B]))
  have hoz : out z = {a, b, w} := by
    have hsub : out z ⊆ {a, b, w} := by
      intro t ht
      by_cases htU : t ∈ U
      · simp only [U, B, S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at htU ⊢
        rcases htU with (h | h | h) | (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd (h ▸ ht) (hasym c z hzc)
        · exact absurd (h ▸ ht) (hasym x z hxz_out)
        · exact absurd (h ▸ ht) (hasym y z hyz_out)
        · exact absurd (h ▸ ht) (hirr z)
      · have htw := Finset.mem_singleton.mp (hEz_sub (Finset.mem_sdiff.mpr ⟨ht, htU⟩))
        rw [htw]; simp
    exact Finset.eq_of_subset_of_card_le hsub (by rw [card_three_set hab hwa.symm hwb.symm]; exact hmin z)
  have hB_sec_y : B ⊆ second out y := by
    intro t ht
    have htn : t ∉ out y := by
      rw [hoy]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · exact Finset.disjoint_left.mp hdisj ht (by rw [h]; simp)
      · exact Finset.disjoint_left.mp hdisj ht (by rw [h]; simp)
      · exact hwU (Finset.mem_union_left _ (h ▸ ht))
    simp only [second, Finset.mem_sdiff, Finset.mem_biUnion]
    refine ⟨?_, htn⟩
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨z, hyz_out, by rw [hoz]; simp⟩
    · exact ⟨z, hyz_out, by rw [hoz]; simp⟩
    · exact ⟨x, hyx, hxc_out⟩
  have hsec_y_eq : second out y = B := by
    refine (Finset.eq_of_subset_of_card_le hB_sec_y ?_).symm
    rw [← heq y, hoy, card_three_set hxz hwx.symm hwz.symm, card_three_set hab hac hbc]
  let K : Finset ℤ := insert w U
  refine no_closed_finset out hconn K ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp [B]))⟩ ?_
  intro u hu t ht
  have hu' : u = w ∨ u ∈ B ∨ u ∈ S := by
    simpa [K, U, Finset.mem_insert, Finset.mem_union] using hu
  rcases hu' with huw | huB | huS
  · rw [huw] at ht
    by_cases htoy : t ∈ out y
    · rw [hoy] at htoy
      simp only [Finset.mem_insert, Finset.mem_singleton] at htoy
      rcases htoy with h | h | h
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by rw [h]; simp [S]))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by rw [h]; simp [S]))
      · rw [h]; exact Finset.mem_insert_self _ _
    · have htsec : t ∈ second out y :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨w, hyw, ht⟩, htoy⟩
      rw [hsec_y_eq] at htsec
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ htsec)
  · by_cases htB : t ∈ B
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ htB)
    · have htS : t ∈ S := by
        rw [← hS_eq]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, huB, ht⟩, htB⟩
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ htS)
  · simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS
    rcases huS with rfl | rfl | rfl
    · rw [hox] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp [B]))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [S]))
      · exact Finset.mem_insert_self _ _
    · rw [hoy] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [S]))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [S]))
      · exact Finset.mem_insert_self _ _
    · rw [hoz] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp [B]))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp [B]))
      · exact Finset.mem_insert_self _ _

private lemma card_inter_three (out : ℤ → Finset ℤ)
    (hirr : ∀ u, u ∉ out u) (S : Finset ℤ) {p q r : ℤ} (hqr : q ≠ r)
    (hSpqr : S = {p, q, r}) :
    (out p ∩ S).card = (if q ∈ out p then 1 else 0) + (if r ∈ out p then 1 else 0) := by
  by_cases h1 : q ∈ out p <;> by_cases h2 : r ∈ out p
  · have hsub1 : out p ∩ S = {q, r} := by
      ext t; rw [hSpqr]
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, h | h | h⟩
        · exact absurd (h ▸ ht) (hirr p)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨h ▸ h1, Or.inr (Or.inl h)⟩
        · exact ⟨h ▸ h2, Or.inr (Or.inr h)⟩
    rw [hsub1, card_two_set hqr, if_pos h1, if_pos h2]
  · have hsub1 : out p ∩ S = {q} := by
      ext t; rw [hSpqr]
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, h | h | h⟩
        · exact absurd (h ▸ ht) (hirr p)
        · exact h
        · exact absurd (h ▸ ht) h2
      · intro h; exact ⟨h ▸ h1, Or.inr (Or.inl h)⟩
    rw [hsub1, Finset.card_singleton, if_pos h1, if_neg h2]
  · have hsub1 : out p ∩ S = {r} := by
      ext t; rw [hSpqr]
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, h | h | h⟩
        · exact absurd (h ▸ ht) (hirr p)
        · exact absurd (h ▸ ht) h1
        · exact h
      · intro h; exact ⟨h ▸ h2, Or.inr (Or.inr h)⟩
    rw [hsub1, Finset.card_singleton, if_neg h1, if_pos h2]
  · have hsub1 : out p ∩ S = ∅ := by
      ext t; rw [hSpqr]
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨ht, h | h | h⟩
      · exact hirr p (h ▸ ht)
      · exact h1 (h ▸ ht)
      · exact h2 (h ▸ ht)
    rw [hsub1, Finset.card_empty, if_neg h1, if_neg h2]

private lemma subset_three_classify {x y z : ℤ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (X : Finset ℤ) (hX : X ⊆ ({x, y, z} : Finset ℤ)) (hX2 : 2 ≤ X.card) :
    X = {x, y} ∨ X = {x, z} ∨ X = {y, z} ∨ X = {x, y, z} := by
  have hX3 : X.card ≤ 3 := (Finset.card_le_card hX).trans (card_three_set hxy hxz hyz).le
  by_cases h3 : X.card = 3
  · exact Or.inr (Or.inr (Or.inr (Finset.eq_of_subset_of_card_le hX (by rw [card_three_set hxy hxz hyz, h3]))))
  · have h2 : X.card = 2 := by omega
    by_cases hx : x ∈ X
    · by_cases hy : y ∈ X
      · left
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [h2, card_two_set hxy])).symm
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with h | h; exact h ▸ hx; exact h ▸ hy
      · right; left
        have hz : z ∈ X := by
          by_contra hnz
          have hsub1 : X ⊆ {x} := by
            intro t ht
            have h1 := hX ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
            rcases h1 with h | h | h
            · exact h
            · exact absurd (h ▸ ht) hy
            · exact absurd (h ▸ ht) hnz
          have := Finset.card_le_card hsub1; rw [Finset.card_singleton] at this; omega
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [h2, card_two_set hxz])).symm
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with h | h; exact h ▸ hx; exact h ▸ hz
    · right; right; left
      have hsub2 : X ⊆ {y, z} := by
        intro t ht
        have h1 := hX ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
        rcases h1 with h | h | h
        · exact absurd (h ▸ ht) hx
        · exact Or.inl h
        · exact Or.inr h
      exact Finset.eq_of_subset_of_card_le hsub2 (by rw [h2, card_two_set hyz])

private lemma kill_case3 (out : ℤ → Finset ℤ)
    (hirr : ∀ u, u ∉ out u) (hasym : ∀ u w, w ∈ out u → u ∉ out w)
    (hconn : ∀ u w, Relation.ReflTransGen (fun i j => j ∈ out i) u w)
    (heq : ∀ u, (out u).card = (second out u).card)
    (hmin : ∀ u, 3 ≤ (out u).card)
    {a b c x y z : ℤ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdisj : Disjoint ({a, b, c} : Finset ℤ) ({x, y, z} : Finset ℤ))
    (hab_out : b ∈ out a) (hbc_out : c ∈ out b) (hca_out : a ∈ out c)
    (hA : out a \ ({a, b, c} : Finset ℤ) = {x, y})
    (hB' : out b \ ({a, b, c} : Finset ℤ) = {y, z})
    (hC : out c \ ({a, b, c} : Finset ℤ) = {x, z}) : False := by
  let B : Finset ℤ := {a, b, c}
  let S : Finset ℤ := {x, y, z}
  let U : Finset ℤ := B ∪ S
  let E : ℤ → Finset ℤ := fun u => out u \ U
  have hS_eq : B.biUnion out \ B = S := by
    dsimp only [B, S]
    rw [biUnion_three_sdiff, hA, hB', hC]
    ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hbudA := cycle_budget out hirr hasym heq hab hac hbc hab_out hbc_out hca_out
  have hbudB := cycle_budget out hirr hasym heq hbc hab.symm hac.symm hbc_out hca_out hab_out
  have hbudC := cycle_budget out hirr hasym heq hac.symm hbc.symm hab hca_out hab_out hbc_out
  have hBrot1 : ({b, c, a} : Finset ℤ) = B := by ext t; simp [B]; tauto
  have hBrot2 : ({c, a, b} : Finset ℤ) = B := by ext t; simp [B]; tauto
  dsimp only at hbudA hbudB hbudC
  rw [hS_eq, hA, hB'] at hbudA
  rw [hBrot1, hS_eq, hB', hC] at hbudB
  rw [hBrot2, hS_eq, hC, hA] at hbudC
  have hBA_c : (({y, z} : Finset ℤ) \ {x, y}).card = 1 := by
    have : ({y, z} : Finset ℤ) \ {x, y} = {z} := by
      ext t; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, _⟩ <;> tauto
      · rintro rfl; exact ⟨Or.inr rfl, by rintro (h | h); exact hxz h.symm; exact hyz h.symm⟩
    rw [this, Finset.card_singleton]
  have hCB_c : (({x, z} : Finset ℤ) \ {y, z}).card = 1 := by
    have : ({x, z} : Finset ℤ) \ {y, z} = {x} := by
      ext t; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, _⟩ <;> tauto
      · rintro rfl; exact ⟨Or.inl rfl, by rintro (h | h); exact hxy h; exact hxz h⟩
    rw [this, Finset.card_singleton]
  have hAC_c : (({x, y} : Finset ℤ) \ {x, z}).card = 1 := by
    have : ({x, y} : Finset ℤ) \ {x, z} = {y} := by
      ext t; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, _⟩ <;> tauto
      · rintro rfl; exact ⟨Or.inr rfl, by rintro (h | h); exact hxy h.symm; exact hyz h⟩
    rw [this, Finset.card_singleton]
  have hExy : (({x, y} : Finset ℤ).biUnion E).card ≤ 1 := by
    change (({y, z} : Finset ℤ) \ {x, y}).card + (({x, y} : Finset ℤ).biUnion E).card ≤ ({x, y} : Finset ℤ).card at hbudA
    rw [hBA_c, card_two_set hxy] at hbudA; omega
  have hEyz : (({y, z} : Finset ℤ).biUnion E).card ≤ 1 := by
    change (({x, z} : Finset ℤ) \ {y, z}).card + (({y, z} : Finset ℤ).biUnion E).card ≤ ({y, z} : Finset ℤ).card at hbudB
    rw [hCB_c, card_two_set hyz] at hbudB; omega
  have hExz : (({x, z} : Finset ℤ).biUnion E).card ≤ 1 := by
    change (({x, y} : Finset ℤ) \ {x, z}).card + (({x, z} : Finset ℤ).biUnion E).card ≤ ({x, z} : Finset ℤ).card at hbudC
    rw [hAC_c, card_two_set hxz] at hbudC; omega
  have hEall : (S.biUnion E).card ≤ 1 := by
    by_contra hgt
    have htwo : 1 < (S.biUnion E).card := by omega
    obtain ⟨w1, hw1, w2, hw2, hne⟩ := Finset.one_lt_card.mp htwo
    simp only [Finset.mem_biUnion, S, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    obtain ⟨u1, hu1, hw1u⟩ := hw1
    obtain ⟨u2, hu2, hw2u⟩ := hw2
    have hkill2 : ∀ (p q : ℤ), (({p, q} : Finset ℤ).biUnion E).card ≤ 1 →
        (w1 ∈ E p ∨ w1 ∈ E q) → (w2 ∈ E p ∨ w2 ∈ E q) → False := by
      intro p q hle h1 h2
      have hsub : ({w1, w2} : Finset ℤ) ⊆ ({p, q} : Finset ℤ).biUnion E := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · rcases h1 with h | h
          · exact Finset.mem_biUnion.mpr ⟨p, by simp, h⟩
          · exact Finset.mem_biUnion.mpr ⟨q, by simp, h⟩
        · rcases h2 with h | h
          · exact Finset.mem_biUnion.mpr ⟨p, by simp, h⟩
          · exact Finset.mem_biUnion.mpr ⟨q, by simp, h⟩
      have hc := Finset.card_le_card hsub
      rw [card_two_set hne] at hc; omega
    rcases hu1 with h1 | h1 | h1 <;> rcases hu2 with h2 | h2 | h2
    · exact hkill2 x y hExy (Or.inl (h1 ▸ hw1u)) (Or.inl (h2 ▸ hw2u))
    · exact hkill2 x y hExy (Or.inl (h1 ▸ hw1u)) (Or.inr (h2 ▸ hw2u))
    · exact hkill2 x z hExz (Or.inl (h1 ▸ hw1u)) (Or.inr (h2 ▸ hw2u))
    · exact hkill2 x y hExy (Or.inr (h1 ▸ hw1u)) (Or.inl (h2 ▸ hw2u))
    · exact hkill2 x y hExy (Or.inr (h1 ▸ hw1u)) (Or.inr (h2 ▸ hw2u))
    · exact hkill2 y z hEyz (Or.inl (h1 ▸ hw1u)) (Or.inr (h2 ▸ hw2u))
    · exact hkill2 x z hExz (Or.inr (h1 ▸ hw1u)) (Or.inl (h2 ▸ hw2u))
    · exact hkill2 y z hEyz (Or.inr (h1 ▸ hw1u)) (Or.inl (h2 ▸ hw2u))
    · exact hkill2 y z hEyz (Or.inr (h1 ▸ hw1u)) (Or.inr (h2 ▸ hw2u))
  -- Fix first case of rcases cleanly above? Wait: check x/x case!
  by_cases hEempty : S.biUnion E = ∅
  · refine no_closed_finset out hconn U ⟨a, Finset.mem_union_left _ (by simp [B])⟩ ?_
    intro u hu t ht
    rcases Finset.mem_union.mp hu with huB | huS
    · by_cases htB : t ∈ B
      · exact Finset.mem_union_left _ htB
      · have htS : t ∈ S := by
          rw [← hS_eq]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, huB, ht⟩, htB⟩
        exact Finset.mem_union_right _ htS
    · by_contra htU
      have hmem : t ∈ S.biUnion E :=
        Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_sdiff.mpr ⟨ht, htU⟩⟩
      rw [hEempty] at hmem
      exact Finset.notMem_empty t hmem
  · have hEcard : (S.biUnion E).card = 1 := by
      have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEempty)
      omega
    obtain ⟨w, hEw⟩ := Finset.card_eq_one.mp hEcard
    have hwU : w ∉ U := by
      have hwmem : w ∈ S.biUnion E := hEw ▸ Finset.mem_singleton_self w
      obtain ⟨_, _, hws⟩ := Finset.mem_biUnion.mp hwmem
      exact (Finset.mem_sdiff.mp hws).2
    have hxa : x ∈ out a := (Finset.mem_sdiff.mp (hA ▸ (by simp : x ∈ ({x, y} : Finset ℤ)))).1
    have hya : y ∈ out a := (Finset.mem_sdiff.mp (hA ▸ (by simp : y ∈ ({x, y} : Finset ℤ)))).1
    have hyb : y ∈ out b := (Finset.mem_sdiff.mp (hB' ▸ (by simp : y ∈ ({y, z} : Finset ℤ)))).1
    have hzb : z ∈ out b := (Finset.mem_sdiff.mp (hB' ▸ (by simp : z ∈ ({y, z} : Finset ℤ)))).1
    have hxc : x ∈ out c := (Finset.mem_sdiff.mp (hC ▸ (by simp : x ∈ ({x, z} : Finset ℤ)))).1
    have hzc : z ∈ out c := (Finset.mem_sdiff.mp (hC ▸ (by simp : z ∈ ({x, z} : Finset ℤ)))).1
    have hEx_sub : E x ⊆ {w} := by rw [← hEw]; exact Finset.subset_biUnion_of_mem E (by simp [S])
    have hEy_sub : E y ⊆ {w} := by rw [← hEw]; exact Finset.subset_biUnion_of_mem E (by simp [S])
    have hEz_sub : E z ⊆ {w} := by rw [← hEw]; exact Finset.subset_biUnion_of_mem E (by simp [S])
    have hsub_x : out x ⊆ {b, w} ∪ (out x ∩ S) := by
      intro t ht
      by_cases htU : t ∈ U
      · rcases Finset.mem_union.mp htU with htB | htS
        · apply Finset.mem_union_left
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at htB
          rcases htB with h | h | h
          · exact absurd (h ▸ ht) (hasym a x hxa)
          · rw [h]; simp
          · exact absurd (h ▸ ht) (hasym c x hxc)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ht, htS⟩)
      · apply Finset.mem_union_left
        have htw := Finset.mem_singleton.mp (hEx_sub (Finset.mem_sdiff.mpr ⟨ht, htU⟩))
        rw [htw]; simp
    have hsub_y : out y ⊆ {c, w} ∪ (out y ∩ S) := by
      intro t ht
      by_cases htU : t ∈ U
      · rcases Finset.mem_union.mp htU with htB | htS
        · apply Finset.mem_union_left
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at htB
          rcases htB with h | h | h
          · exact absurd (h ▸ ht) (hasym a y hya)
          · exact absurd (h ▸ ht) (hasym b y hyb)
          · rw [h]; simp
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ht, htS⟩)
      · apply Finset.mem_union_left
        have htw := Finset.mem_singleton.mp (hEy_sub (Finset.mem_sdiff.mpr ⟨ht, htU⟩))
        rw [htw]; simp
    have hsub_z : out z ⊆ {a, w} ∪ (out z ∩ S) := by
      intro t ht
      by_cases htU : t ∈ U
      · rcases Finset.mem_union.mp htU with htB | htS
        · apply Finset.mem_union_left
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at htB
          rcases htB with h | h | h
          · rw [h]; simp
          · exact absurd (h ▸ ht) (hasym b z hzb)
          · exact absurd (h ▸ ht) (hasym c z hzc)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ht, htS⟩)
      · apply Finset.mem_union_left
        have htw := Finset.mem_singleton.mp (hEz_sub (Finset.mem_sdiff.mpr ⟨ht, htU⟩))
        rw [htw]; simp
    have hwa : w ≠ a := fun h => hwU (Finset.mem_union_left _ (h ▸ by simp [B]))
    have hwb : w ≠ b := fun h => hwU (Finset.mem_union_left _ (h ▸ by simp [B]))
    have hwc : w ≠ c := fun h => hwU (Finset.mem_union_left _ (h ▸ by simp [B]))
    have hwx : w ≠ x := fun h => hwU (Finset.mem_union_right _ (h ▸ by simp [S]))
    have hwy : w ≠ y := fun h => hwU (Finset.mem_union_right _ (h ▸ by simp [S]))
    have hwz : w ≠ z := fun h => hwU (Finset.mem_union_right _ (h ▸ by simp [S]))
    have hcx_le : (out x).card ≤ 2 + (out x ∩ S).card := by
      have h := (Finset.card_le_card hsub_x).trans (Finset.card_union_le _ _)
      rw [card_two_set hwb.symm] at h; exact h
    have hcy_le : (out y).card ≤ 2 + (out y ∩ S).card := by
      have h := (Finset.card_le_card hsub_y).trans (Finset.card_union_le _ _)
      rw [card_two_set hwc.symm] at h; exact h
    have hcz_le : (out z).card ≤ 2 + (out z ∩ S).card := by
      have h := (Finset.card_le_card hsub_z).trans (Finset.card_union_le _ _)
      rw [card_two_set hwa.symm] at h; exact h
    -- Count internal arcs in S: at most 3 total!
    have hix := card_inter_three out hirr S (p := x) (q := y) (r := z) hyz rfl
    have hiy := card_inter_three out hirr S (p := y) (q := x) (r := z) hxz (set3_bac x y z)
    have hiz := card_inter_three out hirr S (p := z) (q := x) (r := y) hxy (set3_cab x y z).symm
    have hp1 : (if y ∈ out x then 1 else 0) + (if x ∈ out y then 1 else 0) ≤ 1 := by
      split_ifs with h1 h2
      · exact absurd h2 (hasym x y h1)
      · omega
      · omega
      · omega
    have hp2 : (if z ∈ out x then 1 else 0) + (if x ∈ out z then 1 else 0) ≤ 1 := by
      split_ifs with h1 h2
      · exact absurd h2 (hasym x z h1)
      · omega
      · omega
      · omega
    have hp3 : (if z ∈ out y then 1 else 0) + (if y ∈ out z then 1 else 0) ≤ 1 := by
      split_ifs with h1 h2
      · exact absurd h2 (hasym y z h1)
      · omega
      · omega
      · omega
    have hsum_in : (out x ∩ S).card + (out y ∩ S).card + (out z ∩ S).card ≤ 3 := by omega
    have hmx := hmin x; have hmy := hmin y; have hmz := hmin z
    have hox_c : (out x).card = 3 := by omega
    have hoy_c : (out y).card = 3 := by omega
    have hoz_c : (out z).card = 3 := by omega
    have hix1 : (out x ∩ S).card = 1 := by omega
    have hiy1 : (out y ∩ S).card = 1 := by omega
    have hiz1 : (out z ∩ S).card = 1 := by omega
    have hne_BS : ∀ p ∈ B, ∀ q ∈ S, p ≠ q :=
      fun p hp q hq h => Finset.disjoint_left.mp hdisj hp (h ▸ hq)
    -- Each of x, y, z must contain b/c/a and w, plus its unique neighbor in S!
    have hbx_out : b ∈ out x ∧ w ∈ out x := by
      have hdisj_x : Disjoint ({b, w} : Finset ℤ) (out x ∩ S) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        have htS := (Finset.mem_inter.mp ht2).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
        rcases ht1 with rfl | rfl
        · exact Finset.disjoint_left.mp hdisj (by simp) htS
        · exact hwU (Finset.mem_union_right _ htS)
      have heq_x : out x = {b, w} ∪ (out x ∩ S) :=
        Finset.eq_of_subset_of_card_le hsub_x (by
          rw [Finset.card_union_of_disjoint hdisj_x, card_two_set hwb.symm, hix1, hox_c])
      rw [heq_x]; simp
    have hcy_out : c ∈ out y ∧ w ∈ out y := by
      have hdisj_y : Disjoint ({c, w} : Finset ℤ) (out y ∩ S) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        have htS := (Finset.mem_inter.mp ht2).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
        rcases ht1 with rfl | rfl
        · exact Finset.disjoint_left.mp hdisj (by simp) htS
        · exact hwU (Finset.mem_union_right _ htS)
      have heq_y : out y = {c, w} ∪ (out y ∩ S) :=
        Finset.eq_of_subset_of_card_le hsub_y (by
          rw [Finset.card_union_of_disjoint hdisj_y, card_two_set hwc.symm, hiy1, hoy_c])
      rw [heq_y]; simp
    have haz_out : a ∈ out z ∧ w ∈ out z := by
      have hdisj_z : Disjoint ({a, w} : Finset ℤ) (out z ∩ S) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        have htS := (Finset.mem_inter.mp ht2).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
        rcases ht1 with rfl | rfl
        · exact Finset.disjoint_left.mp hdisj (by simp) htS
        · exact hwU (Finset.mem_union_right _ htS)
      have heq_z : out z = {a, w} ∪ (out z ∩ S) :=
        Finset.eq_of_subset_of_card_le hsub_z (by
          rw [Finset.card_union_of_disjoint hdisj_z, card_two_set hwa.symm, hiz1, hoz_c])
      rw [heq_z]; simp
    -- Now close K := insert w U once we show out w ⊆ B!
    have how_sub_B : out w ⊆ B := by
      have hwnS : ∀ t ∈ S, t ∉ out w := by
        intro t ht
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with h | h | h
        · exact h ▸ hasym x w hbx_out.2
        · exact h ▸ hasym y w hcy_out.2
        · exact h ▸ hasym z w haz_out.2
      -- Two orientations on S: x->y->z->x or x->z->y->x
      by_cases hxy_o : y ∈ out x
      · have hyz_o : z ∈ out y := by
          by_contra h
          have h1 : x ∉ out y := hasym x y hxy_o
          rw [if_neg h1, if_neg h] at hiy; omega
        have hzx_o : x ∈ out z := by
          by_contra h
          have h1 : y ∉ out z := hasym y z hyz_o
          rw [if_neg h, if_neg h1] at hiz; omega
        have hox_eq : out x = {b, y, w} := by
          have hsub : ({b, y, w} : Finset ℤ) ⊆ out x := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · exact hbx_out.1
            · exact hxy_o
            · exact hbx_out.2
          have hby : b ≠ y := hne_BS b (by simp [B]) y (by simp [S])
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hox_c, card_three_set hby hwb.symm hwy.symm])).symm
        have hoy_eq : out y = {c, z, w} := by
          have hsub : ({c, z, w} : Finset ℤ) ⊆ out y := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · exact hcy_out.1
            · exact hyz_o
            · exact hcy_out.2
          have hcz : c ≠ z := hne_BS c (by simp [B]) z (by simp [S])
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hoy_c, card_three_set hcz hwc.symm hwz.symm])).symm
        have hoz_eq : out z = {a, x, w} := by
          have hsub : ({a, x, w} : Finset ℤ) ⊆ out z := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · exact haz_out.1
            · exact hzx_o
            · exact haz_out.2
          have hax : a ≠ x := hne_BS a (by simp [B]) x (by simp [S])
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hoz_c, card_three_set hax hwa.symm hwx.symm])).symm
        let D : Finset ℤ := out w \ B
        have hDx : (out w ∩ {a} ∪ D).card ≤ 1 := by
          have hcz_ne : c ≠ z := hne_BS c (by simp [B]) z (by simp [S])
          have hsub : ({c, z} : Finset ℤ) ∪ (out w ∩ {a} ∪ D) ⊆ second out x := by
            intro t ht
            simp only [second, Finset.mem_sdiff, Finset.mem_biUnion]
            have htn : t ∉ out x := by
              rw [hox_eq]
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter, D, Finset.mem_sdiff] at ht ⊢
              rcases ht with (rfl | rfl) | (⟨_, rfl⟩ | ⟨htw, htnB⟩)
              · rintro (h | h | h)
                · exact hbc h.symm
                · exact hne_BS _ (by simp [B]) _ (by simp [S]) h
                · exact hwc h.symm
              · rintro (h | h | h)
                · exact hne_BS _ (by simp [B]) _ (by simp [S]) h.symm
                · exact hyz h.symm
                · exact hwz h.symm
              · rintro (h | h | h)
                · exact hab h
                · exact hne_BS _ (by simp [B]) _ (by simp [S]) h
                · exact hwa h.symm
              · rintro (h | h | h)
                · exact htnB (by rw [h]; simp [B])
                · exact hwnS y (by simp [S]) (h ▸ htw)
                · exact hirr w (h ▸ htw)
            refine ⟨?_, htn⟩
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter, D, Finset.mem_sdiff] at ht
            rcases ht with (rfl | rfl) | (⟨htw, _⟩ | ⟨htw, _⟩)
            · exact ⟨b, hbx_out.1, hbc_out⟩
            · exact ⟨b, hbx_out.1, hzb⟩
            · exact ⟨w, hbx_out.2, htw⟩
            · exact ⟨w, hbx_out.2, htw⟩
          have hd : Disjoint ({c, z} : Finset ℤ) (out w ∩ {a} ∪ D) := by
            rw [Finset.disjoint_left]
            intro t ht1 ht2
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, D, Finset.mem_sdiff] at ht2
            rcases ht1 with h1 | h1 <;> rcases ht2 with ⟨_, h⟩ | ⟨htw, htnB⟩
            · exact hac (h.symm.trans h1)
            · exact htnB (by rw [h1]; simp [B])
            · exact hne_BS a (by simp [B]) z (by simp [S]) (h.symm.trans h1)
            · exact hwnS z (by simp [S]) (h1 ▸ htw)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd, card_two_set hcz_ne, ← heq x, hox_c] at hc
          omega
        have hDy : (out w ∩ {b} ∪ D).card ≤ 1 := by
          have hax_ne : a ≠ x := hne_BS a (by simp [B]) x (by simp [S])
          have hsub : ({a, x} : Finset ℤ) ∪ (out w ∩ {b} ∪ D) ⊆ second out y := by
            intro t ht
            simp only [second, Finset.mem_sdiff, Finset.mem_biUnion]
            have htn : t ∉ out y := by
              rw [hoy_eq]
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter, D, Finset.mem_sdiff] at ht ⊢
              rcases ht with (rfl | rfl) | (⟨_, rfl⟩ | ⟨htw, htnB⟩)
              · rintro (h | h | h)
                · exact hac h
                · exact hne_BS _ (by simp [B]) _ (by simp [S]) h
                · exact hwa h.symm
              · rintro (h | h | h)
                · exact hne_BS _ (by simp [B]) _ (by simp [S]) h.symm
                · exact hxz h
                · exact hwx h.symm
              · rintro (h | h | h)
                · exact hbc h
                · exact hne_BS _ (by simp [B]) _ (by simp [S]) h
                · exact hwb h.symm
              · rintro (h | h | h)
                · exact htnB (by rw [h]; simp [B])
                · exact hwnS z (by simp [S]) (h ▸ htw)
                · exact hirr w (h ▸ htw)
            refine ⟨?_, htn⟩
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter, D, Finset.mem_sdiff] at ht
            rcases ht with (rfl | rfl) | (⟨htw, _⟩ | ⟨htw, _⟩)
            · exact ⟨c, hcy_out.1, hca_out⟩
            · exact ⟨c, hcy_out.1, hxc⟩
            · exact ⟨w, hcy_out.2, htw⟩
            · exact ⟨w, hcy_out.2, htw⟩
          have hd : Disjoint ({a, x} : Finset ℤ) (out w ∩ {b} ∪ D) := by
            rw [Finset.disjoint_left]
            intro t ht1 ht2
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, D, Finset.mem_sdiff] at ht2
            rcases ht1 with h1 | h1 <;> rcases ht2 with ⟨_, h⟩ | ⟨htw, htnB⟩
            · exact hab (h1.symm.trans h)
            · exact htnB (by rw [h1]; simp [B])
            · exact hne_BS b (by simp [B]) x (by simp [S]) (h.symm.trans h1)
            · exact hwnS x (by simp [S]) (h1 ▸ htw)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd, card_two_set hax_ne, ← heq y, hoy_c] at hc
          omega
        have hDz : (out w ∩ {c} ∪ D).card ≤ 1 := by
          have hby_ne : b ≠ y := hne_BS b (by simp [B]) y (by simp [S])
          have hsub : ({b, y} : Finset ℤ) ∪ (out w ∩ {c} ∪ D) ⊆ second out z := by
            intro t ht
            simp only [second, Finset.mem_sdiff, Finset.mem_biUnion]
            have htn : t ∉ out z := by
              rw [hoz_eq]
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter, D, Finset.mem_sdiff] at ht ⊢
              rcases ht with (rfl | rfl) | (⟨_, rfl⟩ | ⟨htw, htnB⟩)
              · rintro (h | h | h)
                · exact hab h.symm
                · exact hne_BS _ (by simp [B]) _ (by simp [S]) h
                · exact hwb h.symm
              · rintro (h | h | h)
                · exact hne_BS _ (by simp [B]) _ (by simp [S]) h.symm
                · exact hxy h.symm
                · exact hwy h.symm
              · rintro (h | h | h)
                · exact hac h.symm
                · exact hne_BS _ (by simp [B]) _ (by simp [S]) h
                · exact hwc h.symm
              · rintro (h | h | h)
                · exact htnB (by rw [h]; simp [B])
                · exact hwnS x (by simp [S]) (h ▸ htw)
                · exact hirr w (h ▸ htw)
            refine ⟨?_, htn⟩
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter, D, Finset.mem_sdiff] at ht
            rcases ht with (rfl | rfl) | (⟨htw, _⟩ | ⟨htw, _⟩)
            · exact ⟨a, haz_out.1, hab_out⟩
            · exact ⟨a, haz_out.1, hya⟩
            · exact ⟨w, haz_out.2, htw⟩
            · exact ⟨w, haz_out.2, htw⟩
          have hd : Disjoint ({b, y} : Finset ℤ) (out w ∩ {c} ∪ D) := by
            rw [Finset.disjoint_left]
            intro t ht1 ht2
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, D, Finset.mem_sdiff] at ht2
            rcases ht1 with h1 | h1 <;> rcases ht2 with ⟨_, h⟩ | ⟨htw, htnB⟩
            · exact hbc (h1.symm.trans h)
            · exact htnB (by rw [h1]; simp [B])
            · exact hne_BS c (by simp [B]) y (by simp [S]) (h.symm.trans h1)
            · exact hwnS y (by simp [S]) (h1 ▸ htw)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd, card_two_set hby_ne, ← heq z, hoz_c] at hc
          omega
        intro t ht
        by_contra htnB
        have htD : t ∈ D := Finset.mem_sdiff.mpr ⟨ht, htnB⟩
        have hD_le : D.card ≤ 1 := (Finset.card_le_card Finset.subset_union_right).trans hDx
        have hna : a ∉ out w := by
          intro haw
          have hsub : ({a, t} : Finset ℤ) ⊆ out w ∩ {a} ∪ D := by
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨haw, by simp⟩)
            · exact Finset.mem_union_right _ htD
          have hat : a ≠ t := fun h => htnB (h ▸ by simp [B])
          have hc := Finset.card_le_card hsub; rw [card_two_set hat] at hc; omega
        have hnb : b ∉ out w := by
          intro hbw
          have hsub : ({b, t} : Finset ℤ) ⊆ out w ∩ {b} ∪ D := by
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hbw, by simp⟩)
            · exact Finset.mem_union_right _ htD
          have hbt : b ≠ t := fun h => htnB (h ▸ by simp [B])
          have hc := Finset.card_le_card hsub; rw [card_two_set hbt] at hc; omega
        have hnc : c ∉ out w := by
          intro hcw
          have hsub : ({c, t} : Finset ℤ) ⊆ out w ∩ {c} ∪ D := by
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hcw, by simp⟩)
            · exact Finset.mem_union_right _ htD
          have hct : c ≠ t := fun h => htnB (h ▸ by simp [B])
          have hc := Finset.card_le_card hsub; rw [card_two_set hct] at hc; omega
        have how_sub_D : out w ⊆ D := by
          intro q hq
          refine Finset.mem_sdiff.mpr ⟨hq, ?_⟩
          simp only [B, Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl)
          · exact hna hq
          · exact hnb hq
          · exact hnc hq
        have h3 := (hmin w).trans (Finset.card_le_card how_sub_D)
        omega
      · -- Orientation 2: x -> z -> y -> x!
        have hxz_o : z ∈ out x := by
          by_contra h; rw [if_neg hxy_o, if_neg h] at hix; omega
        have hzy_o : y ∈ out z := by
          by_contra h
          have h1 : x ∉ out z := hasym x z hxz_o
          rw [if_neg h1, if_neg h] at hiz; omega
        have hox_eq : out x = {b, z, w} := by
          have hsub : ({b, z, w} : Finset ℤ) ⊆ out x := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · exact hbx_out.1
            · exact hxz_o
            · exact hbx_out.2
          have hbz : b ≠ z := hne_BS b (by simp [B]) z (by simp [S])
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hox_c, card_three_set hbz hwb.symm hwz.symm])).symm
        have hay : a ≠ y := hne_BS a (by simp [B]) y (by simp [S])
        have hcy : c ≠ y := hne_BS c (by simp [B]) y (by simp [S])
        have hacy_sub : ({a, c, y} : Finset ℤ) ⊆ second out x := by
          intro t ht
          simp only [second, Finset.mem_sdiff, Finset.mem_biUnion]
          have htn : t ∉ out x := by
            rw [hox_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
            rcases ht with rfl | rfl | rfl
            · rintro (h | h | h)
              · exact hab h
              · exact hne_BS _ (by simp [B]) _ (by simp [S]) h
              · exact hwa h.symm
            · rintro (h | h | h)
              · exact hbc h.symm
              · exact hne_BS _ (by simp [B]) _ (by simp [S]) h
              · exact hwc h.symm
            · rintro (h | h | h)
              · exact hne_BS _ (by simp [B]) _ (by simp [S]) h.symm
              · exact hyz h
              · exact hwy h.symm
          refine ⟨?_, htn⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact ⟨z, hxz_o, haz_out.1⟩
          · exact ⟨b, hbx_out.1, hbc_out⟩
          · exact ⟨b, hbx_out.1, hyb⟩
        have hsec_eq : second out x = {a, c, y} := by
          refine (Finset.eq_of_subset_of_card_le hacy_sub ?_).symm
          rw [← heq x, hox_c, card_three_set hac hay hcy]
        intro t ht
        by_cases htox : t ∈ out x
        · rw [hox_eq] at htox
          simp only [Finset.mem_insert, Finset.mem_singleton] at htox
          rcases htox with h | h | h
          · rw [h]; simp [B]
          · exact absurd (h ▸ ht) (hwnS z (by simp [S]))
          · exact absurd (h ▸ ht) (hirr w)
        · have htsec : t ∈ second out x :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨w, hbx_out.2, ht⟩, htox⟩
          rw [hsec_eq] at htsec
          simp only [Finset.mem_insert, Finset.mem_singleton] at htsec
          rcases htsec with h | h | h
          · rw [h]; simp [B]
          · rw [h]; simp [B]
          · exact absurd (h ▸ ht) (hwnS y (by simp [S]))
    let K : Finset ℤ := insert w U
    refine no_closed_finset out hconn K ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp [B]))⟩ ?_
    intro u hu t ht
    have hu' : u = w ∨ u ∈ B ∨ u ∈ S := by
      simpa [K, U, Finset.mem_insert, Finset.mem_union] using hu
    rcases hu' with rfl | huB | huS
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (how_sub_B ht))
    · by_cases htB : t ∈ B
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ htB)
      · have htS : t ∈ S := by
          rw [← hS_eq]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, huB, ht⟩, htB⟩
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ htS)
    · by_cases htU : t ∈ U
      · exact Finset.mem_insert_of_mem htU
      · have htw : t ∈ ({w} : Finset ℤ) := by
          rw [← hEw]
          exact Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_sdiff.mpr ⟨ht, htU⟩⟩
        rw [Finset.mem_singleton.mp htw]
        exact Finset.mem_insert_self _ _

private lemma six_eq_union (a b c x y z : ℤ) :
    ({a, b, c, x, y, z} : Finset ℤ) = ({a, b, c} : Finset ℤ) ∪ ({x, y, z} : Finset ℤ) := by
  ext t
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
  tauto

private lemma sdiff_three_two {x y z : ℤ} (hxz : x ≠ z) (hyz : y ≠ z) :
    (({x, y, z} : Finset ℤ) \ {x, y}).card = 1 := by
  have : ({x, y, z} : Finset ℤ) \ {x, y} = {z} := by
    ext t; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h | h, h2⟩ <;> tauto
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by rintro (h | h); exact hxz h.symm; exact hyz h.symm⟩
  rw [this, Finset.card_singleton]

private lemma kill_case25 (out : ℤ → Finset ℤ)
    (hirr : ∀ u, u ∉ out u) (hasym : ∀ u w, w ∈ out u → u ∉ out w)
    (heq : ∀ u, (out u).card = (second out u).card)
    (hmin : ∀ u, 3 ≤ (out u).card)
    {a b c x y z : ℤ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hab_o : b ∈ out a) (hbc_o : c ∈ out b) (hca_o : a ∈ out c)
    (hS : ({a, b, c} : Finset ℤ).biUnion out \ {a, b, c} = {x, y, z})
    (hA : out a \ ({a, b, c} : Finset ℤ) = {x, y})
    (hB : out b \ ({a, b, c} : Finset ℤ) = {x, y, z})
    (hxC : x ∈ out c) (hyC : y ∈ out c) : False := by
  have hbud := cycle_budget out hirr hasym heq hab hac hbc hab_o hbc_o hca_o
  dsimp only at hbud
  rw [hS, hA, hB, sdiff_three_two hxz hyz, card_two_set hxy] at hbud
  have hle1 : (({x, y} : Finset ℤ).biUnion (fun u => out u \ (({a, b, c} : Finset ℤ) ∪ {x, y, z}))).card ≤ 1 := by
    omega
  have hEx : (out x \ ({a, b, c, x, y, z} : Finset ℤ)).card ≤ 1 := by
    rw [six_eq_union]
    exact (Finset.card_le_card (Finset.subset_biUnion_of_mem _ (by simp : x ∈ ({x, y} : Finset ℤ)))).trans hle1
  have hEy : (out y \ ({a, b, c, x, y, z} : Finset ℤ)).card ≤ 1 := by
    rw [six_eq_union]
    exact (Finset.card_le_card (Finset.subset_biUnion_of_mem _ (by simp : y ∈ ({x, y} : Finset ℤ)))).trans hle1
  have hxa : x ∈ out a := (Finset.mem_sdiff.mp (hA ▸ by simp : x ∈ out a \ {a, b, c})).1
  have hya : y ∈ out a := (Finset.mem_sdiff.mp (hA ▸ by simp : y ∈ out a \ {a, b, c})).1
  have hxb : x ∈ out b := (Finset.mem_sdiff.mp (hB ▸ by simp : x ∈ out b \ {a, b, c})).1
  have hyb : y ∈ out b := (Finset.mem_sdiff.mp (hB ▸ by simp : y ∈ out b \ {a, b, c})).1
  exact kill_pair out hirr hasym hmin hxy hxz hyz ⟨hxa, hxb, hxC⟩ ⟨hya, hyb, hyC⟩ hEx hEy

private lemma tri_step_all (out : ℤ → Finset ℤ)
    (hirr : ∀ u, u ∉ out u) (hasym : ∀ u w, w ∈ out u → u ∉ out w)
    (hconn : ∀ u w, Relation.ReflTransGen (fun i j => j ∈ out i) u w)
    (heq : ∀ u, (out u).card = (second out u).card)
    (hmin : ∀ u, 3 ≤ (out u).card)
    {a b c : ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab_out : b ∈ out a) (hbc_out : c ∈ out b) (hca_out : a ∈ out c)
    (hScard : (({a, b, c} : Finset ℤ).biUnion out \ {a, b, c}).card = 3) :
    let B : Finset ℤ := {a, b, c}
    let S : Finset ℤ := B.biUnion out \ B
    S ⊆ out a ∧ S ⊆ out b ∧ S ⊆ out c := by
  intro B S
  let A : Finset ℤ := out a \ B
  let B' : Finset ℤ := out b \ B
  let C : Finset ℤ := out c \ B
  have hAS : A ⊆ S := fun t ht =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a, by simp [B], (Finset.mem_sdiff.mp ht).1⟩, (Finset.mem_sdiff.mp ht).2⟩
  have hBS : B' ⊆ S := fun t ht =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨b, by simp [B], (Finset.mem_sdiff.mp ht).1⟩, (Finset.mem_sdiff.mp ht).2⟩
  have hCS : C ⊆ S := fun t ht =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨c, by simp [B], (Finset.mem_sdiff.mp ht).1⟩, (Finset.mem_sdiff.mp ht).2⟩
  have hA2 : 2 ≤ A.card := by
    have hoa := out_eq_insert_sdiff out hirr hasym hab_out hca_out
    have hbA : b ∉ A := by simp [A, B]
    have h1 := hmin a
    rw [hoa, card_insert_eq b A hbA] at h1; omega
  have hB2 : 2 ≤ B'.card := by
    have hob := out_eq_insert_sdiff out hirr hasym hbc_out hab_out
    have hBrot : ({b, c, a} : Finset ℤ) = B := by ext t; simp [B]; tauto
    rw [hBrot] at hob
    have hcB : c ∉ B' := by simp [B', B]
    have h1 := hmin b
    rw [hob, card_insert_eq c B' hcB] at h1; omega
  have hC2 : 2 ≤ C.card := by
    have hoc := out_eq_insert_sdiff out hirr hasym hca_out hbc_out
    have hBrot : ({c, a, b} : Finset ℤ) = B := by ext t; simp [B]; tauto
    rw [hBrot] at hoc
    have haC : a ∉ C := by simp [C, B]
    have h1 := hmin c
    rw [hoc, card_insert_eq a C haC] at h1; omega
  have hA3 : A.card ≤ 3 := (Finset.card_le_card hAS).trans hScard.le
  have hB3 : B'.card ≤ 3 := (Finset.card_le_card hBS).trans hScard.le
  have hC3 : C.card ≤ 3 := (Finset.card_le_card hCS).trans hScard.le
  have hU_S : A ∪ B' ∪ C = S := by
    ext t
    simp only [Finset.mem_union, A, B', C, S, B, Finset.mem_sdiff, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact ⟨⟨a, Or.inl rfl, h1⟩, h2⟩
      · exact ⟨⟨b, Or.inr (Or.inl rfl), h1⟩, h2⟩
      · exact ⟨⟨c, Or.inr (Or.inr rfl), h1⟩, h2⟩
    · rintro ⟨⟨u, rfl | rfl | rfl, h1⟩, h2⟩
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨h1, h2⟩
  -- Helper: if some cyclic shift has A.card = 2, derive False
  have hrefute : ∀ (a0 b0 c0 : ℤ), a0 ≠ b0 → a0 ≠ c0 → b0 ≠ c0 →
      b0 ∈ out a0 → c0 ∈ out b0 → a0 ∈ out c0 →
      ({a0, b0, c0} : Finset ℤ) = B →
      (out a0 \ B).card = 2 → False := by
    intro a0 b0 c0 hab0 hac0 hbc0 hab0_o hbc0_o hca0_o hB0 hA0c
    let A0 := out a0 \ B
    let B0 := out b0 \ B
    let C0 := out c0 \ B
    have hA0S : A0 ⊆ S := fun t ht =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a0, hB0 ▸ by simp, (Finset.mem_sdiff.mp ht).1⟩, (Finset.mem_sdiff.mp ht).2⟩
    have hB0S : B0 ⊆ S := fun t ht =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨b0, hB0 ▸ by simp, (Finset.mem_sdiff.mp ht).1⟩, (Finset.mem_sdiff.mp ht).2⟩
    have hC0S : C0 ⊆ S := fun t ht =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨c0, hB0 ▸ by simp, (Finset.mem_sdiff.mp ht).1⟩, (Finset.mem_sdiff.mp ht).2⟩
    have hB02 : 2 ≤ B0.card := by
      have hob := out_eq_insert_sdiff out hirr hasym hbc0_o hab0_o
      have hrot : ({b0, c0, a0} : Finset ℤ) = B := by rw [← hB0]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hrot] at hob
      have h1 := hmin b0
      rw [hob, card_insert_eq c0 B0 (by simp [B0, ← hB0])] at h1; omega
    have hC02 : 2 ≤ C0.card := by
      have hoc := out_eq_insert_sdiff out hirr hasym hca0_o hbc0_o
      have hrot : ({c0, a0, b0} : Finset ℤ) = B := by rw [← hB0]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hrot] at hoc
      have h1 := hmin c0
      rw [hoc, card_insert_eq a0 C0 (by simp [C0, ← hB0])] at h1; omega
    obtain ⟨x, y, hxy, hA0xy⟩ := Finset.card_eq_two.mp hA0c
    have hSA0 : (S \ A0).card = 1 := by
      have hu : A0 ∪ (S \ A0) = S := Finset.union_sdiff_of_subset hA0S
      have hc := Finset.card_union_of_disjoint (Finset.disjoint_sdiff (s := A0) (t := S))
      rw [hu, hScard, hA0c] at hc; omega
    obtain ⟨z, hSA0z⟩ := Finset.card_eq_one.mp hSA0
    have hzS : z ∈ S := (Finset.mem_sdiff.mp (hSA0z ▸ by simp : z ∈ S \ A0)).1
    have hznA0 : z ∉ A0 := (Finset.mem_sdiff.mp (hSA0z ▸ by simp : z ∈ S \ A0)).2
    have hxz : x ≠ z := fun h => hznA0 (by dsimp only [A0]; rw [hA0xy]; simp [h])
    have hyz : y ≠ z := fun h => hznA0 (by dsimp only [A0]; rw [hA0xy]; simp [h])
    have hSxyz : S = {x, y, z} := by
      have hu := Finset.union_sdiff_of_subset hA0S
      change A0 ∪ (S \ A0) = S at hu
      have hA0eq : A0 = {x, y} := hA0xy
      rw [hSA0z, hA0eq] at hu
      rw [← hu]; ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hdisj0 : Disjoint ({a0, b0, c0} : Finset ℤ) ({x, y, z} : Finset ℤ) := by
      rw [hB0, ← hSxyz]; exact Finset.disjoint_sdiff
    have hU0 : A0 ∪ B0 ∪ C0 = S := by
      ext t
      simp only [Finset.mem_union, A0, B0, C0, S, Finset.mem_sdiff, Finset.mem_biUnion]
      rw [← hB0]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
        · exact ⟨⟨a0, Or.inl rfl, h1⟩, h2⟩
        · exact ⟨⟨b0, Or.inr (Or.inl rfl), h1⟩, h2⟩
        · exact ⟨⟨c0, Or.inr (Or.inr rfl), h1⟩, h2⟩
      · rintro ⟨⟨u, rfl | rfl | rfl, h1⟩, h2⟩
        · exact Or.inl (Or.inl ⟨h1, h2⟩)
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr ⟨h1, h2⟩
    have hB0_cl := subset_three_classify hxy hxz hyz B0 (hSxyz ▸ hB0S) hB02
    have hC0_cl := subset_three_classify hxy hxz hyz C0 (hSxyz ▸ hC0S) hC02
    have hz_in : z ∈ B0 ∨ z ∈ C0 := by
      have h := hU0 ▸ hzS
      simp only [Finset.mem_union] at h
      rcases h with (h | h) | h
      · exact absurd h hznA0
      · exact Or.inl h
      · exact Or.inr h
    -- Helper to invoke kill_case25 when x,y ∈ A0 ∩ B0 ∩ C0 and B0 or C0 is {x,y,z}
    have hS0 : ({a0, b0, c0} : Finset ℤ).biUnion out \ {a0, b0, c0} = {x, y, z} := by
      rw [hB0]; exact hSxyz
    have hA0' : out a0 \ ({a0, b0, c0} : Finset ℤ) = {x, y} := by rw [hB0]; exact hA0xy
    have hrot1 : ({b0, c0, a0} : Finset ℤ) = B := by rw [set3_bca, hB0]
    have hrot2 : ({c0, a0, b0} : Finset ℤ) = B := by rw [set3_cab, hB0]
    have hS1 : ({b0, c0, a0} : Finset ℤ).biUnion out \ {b0, c0, a0} = {x, y, z} := by
      rw [hrot1]; exact hSxyz
    have hkill_xy : x ∈ B0 → y ∈ B0 → x ∈ C0 → y ∈ C0 →
        (B0 = {x, y, z} ∨ C0 = {x, y, z}) → False := by
      intro hxB hyB hxC hyC h3
      by_cases hB3' : B0 = {x, y, z}
      · exact kill_case25 out hirr hasym heq hmin hab0 hac0 hbc0 hxy hxz hyz hab0_o hbc0_o hca0_o
          hS0 hA0' (by rw [hB0]; exact hB3') (Finset.mem_sdiff.mp hxC).1 (Finset.mem_sdiff.mp hyC).1
      · have hC3' : C0 = {x, y, z} := by rcases h3 with h | h; exact absurd h hB3'; exact h
        have hBxy : B0 = {x, y} := by
          rcases hB0_cl with h | h | h | h
          · exact h
          · exfalso; have := Finset.ext_iff.mp h y; simp [hyB, hxy.symm, hyz] at this
          · exfalso; have := Finset.ext_iff.mp h x; simp [hxB, hxy, hxz] at this
          · exact absurd h hB3'
        exact kill_case25 out hirr hasym heq hmin hbc0 hab0.symm hac0.symm hxy hxz hyz hbc0_o hca0_o hab0_o
          hS1 (by rw [hrot1]; exact hBxy) (by rw [hrot1]; exact hC3')
          (Finset.mem_sdiff.mp (by rw [show A0 = {x, y} from hA0xy]; simp : x ∈ A0)).1
          (Finset.mem_sdiff.mp (by rw [show A0 = {x, y} from hA0xy]; simp : y ∈ A0)).1
    -- Dispatch all 16 combinations of (B0, C0)
    have hB0_eq' : ∀ s, B0 = s → out b0 \ ({a0, b0, c0} : Finset ℤ) = s := fun s h => by rw [hB0]; exact h
    have hC0_eq' : ∀ s, C0 = s → out c0 \ ({a0, b0, c0} : Finset ℤ) = s := fun s h => by rw [hB0]; exact h
    have hA0_r1 : out a0 \ ({b0, c0, a0} : Finset ℤ) = {x, y} := by rw [hrot1]; exact hA0xy
    have hB0_r1 : ∀ s, B0 = s → out b0 \ ({b0, c0, a0} : Finset ℤ) = s := fun s h => by rw [hrot1]; exact h
    have hC0_r1 : ∀ s, C0 = s → out c0 \ ({b0, c0, a0} : Finset ℤ) = s := fun s h => by rw [hrot1]; exact h
    have hA0_r2 : out a0 \ ({c0, a0, b0} : Finset ℤ) = {x, y} := by rw [hrot2]; exact hA0xy
    have hB0_r2 : ∀ s, B0 = s → out b0 \ ({c0, a0, b0} : Finset ℤ) = s := fun s h => by rw [hrot2]; exact h
    have hC0_r2 : ∀ s, C0 = s → out c0 \ ({c0, a0, b0} : Finset ℤ) = s := fun s h => by rw [hrot2]; exact h
    rcases hB0_cl with hB0_eq | hB0_eq | hB0_eq | hB0_eq <;>
    rcases hC0_cl with hC0_eq | hC0_eq | hC0_eq | hC0_eq
    · -- B0={x,y}, C0={x,y} -> impossible since z ∈ B0 ∪ C0
      rcases hz_in with h | h
      · rw [hB0_eq] at h; simp [hxz.symm, hyz.symm] at h
      · rw [hC0_eq] at h; simp [hxz.symm, hyz.symm] at h
    · -- B0={x,y}, C0={x,z} -> Case 1 with x ↔ y
      exact kill_case1 out hirr hasym hconn heq hmin hab0 hac0 hbc0 hxy.symm hyz hxz
        (by rw [← set3_bac x y z]; exact hdisj0) hab0_o hbc0_o hca0_o
        (hA0'.trans (set2_comm x y))
        ((hB0_eq' _ hB0_eq).trans (set2_comm x y))
        (hC0_eq' _ hC0_eq)
    · -- B0={x,y}, C0={y,z} -> Case 1
      exact kill_case1 out hirr hasym hconn heq hmin hab0 hac0 hbc0 hxy hxz hyz
        hdisj0 hab0_o hbc0_o hca0_o hA0' (hB0_eq' _ hB0_eq) (hC0_eq' _ hC0_eq)
    · -- B0={x,y}, C0={x,y,z} -> kill_pair
      exact hkill_xy (hB0_eq ▸ by simp) (hB0_eq ▸ by simp) (hC0_eq ▸ by simp) (hC0_eq ▸ by simp) (Or.inr hC0_eq)
    · -- B0={x,z}, C0={x,y} -> cyclic shift (c0,a0,b0) Case 1 with x ↔ y
      exact kill_case1 out hirr hasym hconn heq hmin hac0.symm hbc0.symm hab0 hxy.symm hyz hxz
        (by rw [hrot2, ← hB0, ← set3_bac x y z]; exact hdisj0) hca0_o hab0_o hbc0_o
        ((hC0_r2 _ hC0_eq).trans (set2_comm x y))
        (hA0_r2.trans (set2_comm x y))
        (hB0_r2 _ hB0_eq)
    · -- B0={x,z}, C0={x,z} -> cyclic shift (b0,c0,a0) Case 1 with (z,x,y)
      exact kill_case1 out hirr hasym hconn heq hmin hbc0 hab0.symm hac0.symm hxz.symm hyz.symm hxy
        (by rw [hrot1, ← hB0, set3_cab x y z]; exact hdisj0) hbc0_o hca0_o hab0_o
        ((hB0_r1 _ hB0_eq).trans (set2_comm x z))
        ((hC0_r1 _ hC0_eq).trans (set2_comm x z))
        hA0_r1
    · -- B0={x,z}, C0={y,z} -> Case 3 with x ↔ y
      exact kill_case3 out hirr hasym hconn heq hmin hab0 hac0 hbc0 hxy.symm hyz hxz
        (by rw [← set3_bac x y z]; exact hdisj0) hab0_o hbc0_o hca0_o
        (hA0'.trans (set2_comm x y))
        (hB0_eq' _ hB0_eq)
        (hC0_eq' _ hC0_eq)
    · -- B0={x,z}, C0={x,y,z} -> Case 4 with x ↔ y
      exact kill_case4 out hirr hasym heq hmin hab0 hac0 hbc0 hxy.symm hyz hxz
        (by rw [← set3_bac x y z]; exact hdisj0) hab0_o hbc0_o hca0_o
        (hA0'.trans (set2_comm x y))
        (hB0_eq' _ hB0_eq)
        ((hC0_eq' _ hC0_eq).trans (set3_bac x y z))
    · -- B0={y,z}, C0={x,y} -> cyclic shift (c0,a0,b0) Case 1
      exact kill_case1 out hirr hasym hconn heq hmin hac0.symm hbc0.symm hab0 hxy hxz hyz
        (by rw [hrot2, ← hB0]; exact hdisj0) hca0_o hab0_o hbc0_o
        (hC0_r2 _ hC0_eq) hA0_r2 (hB0_r2 _ hB0_eq)
    · -- B0={y,z}, C0={x,z} -> Case 3
      exact kill_case3 out hirr hasym hconn heq hmin hab0 hac0 hbc0 hxy hxz hyz
        hdisj0 hab0_o hbc0_o hca0_o hA0' (hB0_eq' _ hB0_eq) (hC0_eq' _ hC0_eq)
    · -- B0={y,z}, C0={y,z} -> cyclic shift (b0,c0,a0) Case 1 with (z,y,x)
      exact kill_case1 out hirr hasym hconn heq hmin hbc0 hab0.symm hac0.symm hyz.symm hxz.symm hxy.symm
        (by rw [hrot1, ← hB0, ← set3_cba x y z]; exact hdisj0) hbc0_o hca0_o hab0_o
        ((hB0_r1 _ hB0_eq).trans (set2_comm y z))
        ((hC0_r1 _ hC0_eq).trans (set2_comm y z))
        (hA0_r1.trans (set2_comm x y))
    · -- B0={y,z}, C0={x,y,z} -> Case 4
      exact kill_case4 out hirr hasym heq hmin hab0 hac0 hbc0 hxy hxz hyz
        hdisj0 hab0_o hbc0_o hca0_o hA0' (hB0_eq' _ hB0_eq) (hC0_eq' _ hC0_eq)
    · -- B0={x,y,z}, C0={x,y} -> kill_pair
      exact hkill_xy (hB0_eq ▸ by simp) (hB0_eq ▸ by simp) (hC0_eq ▸ by simp) (hC0_eq ▸ by simp) (Or.inl hB0_eq)
    · -- B0={x,y,z}, C0={x,z} -> cyclic shift (c0,a0,b0) Case 4 with (z,x,y)
      exact kill_case4 out hirr hasym heq hmin hac0.symm hbc0.symm hab0 hxz.symm hyz.symm hxy
        (by rw [hrot2, ← hB0, set3_cab x y z]; exact hdisj0) hca0_o hab0_o hbc0_o
        ((hC0_r2 _ hC0_eq).trans (set2_comm x z))
        hA0_r2
        ((hB0_r2 _ hB0_eq).trans (set3_cab x y z).symm)
    · -- B0={x,y,z}, C0={y,z} -> cyclic shift (c0,a0,b0) Case 4 with (z,y,x)
      exact kill_case4 out hirr hasym heq hmin hac0.symm hbc0.symm hab0 hyz.symm hxz.symm hxy.symm
        (by rw [hrot2, ← hB0, ← set3_cba x y z]; exact hdisj0) hca0_o hab0_o hbc0_o
        ((hC0_r2 _ hC0_eq).trans (set2_comm y z))
        (hA0_r2.trans (set2_comm x y))
        ((hB0_r2 _ hB0_eq).trans (set3_cba x y z))
    · -- B0={x,y,z}, C0={x,y,z} -> kill_pair
      exact hkill_xy (hB0_eq ▸ by simp) (hB0_eq ▸ by simp) (hC0_eq ▸ by simp) (hC0_eq ▸ by simp) (Or.inl hB0_eq)
  have hAc3 : A.card = 3 := by
    by_contra h
    exact hrefute a b c hab hac hbc hab_out hbc_out hca_out rfl (show A.card = 2 by omega)
  have hBc3 : B'.card = 3 := by
    by_contra h
    exact hrefute b c a hbc hab.symm hac.symm hbc_out hca_out hab_out (set3_bca a b c) (show B'.card = 2 by omega)
  have hCc3 : C.card = 3 := by
    by_contra h
    exact hrefute c a b hac.symm hbc.symm hab hca_out hab_out hbc_out (set3_cab a b c) (show C.card = 2 by omega)
  have hAS_eq : A = S := Finset.eq_of_subset_of_card_le hAS (by rw [hAc3]; exact hScard.le)
  have hBS_eq : B' = S := Finset.eq_of_subset_of_card_le hBS (by rw [hBc3]; exact hScard.le)
  have hCS_eq : C = S := Finset.eq_of_subset_of_card_le hCS (by rw [hCc3]; exact hScard.le)
  exact ⟨hAS_eq ▸ Finset.sdiff_subset, hBS_eq ▸ Finset.sdiff_subset, hCS_eq ▸ Finset.sdiff_subset⟩

private lemma no_card2_next_of_cycle (out : ℤ → Finset ℤ)
    (hirr : ∀ u, u ∉ out u) (hasym : ∀ u w, w ∈ out u → u ∉ out w)
    (heq : ∀ u, (out u).card = (second out u).card)
    (hmin : ∀ u, 3 ≤ (out u).card)
    {B : Finset ℤ} (hB : B.card = 3) (hcyc : ∀ w ∈ B, ∃ u ∈ B, u ∈ out w) :
    3 ≤ (B.biUnion out \ B).card := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl, hab_o, hbc_o, hca_o⟩ := card3_cycle out hirr hasym B hB hcyc
  let B0 : Finset ℤ := {a, b, c}
  let S : Finset ℤ := B0.biUnion out \ B0
  have hA2 : 2 ≤ (out a \ B0).card := by
    have hoa : out a = insert b (out a \ B0) := out_eq_insert_sdiff out hirr hasym hab_o hca_o
    have h1 := hmin a
    rw [hoa, card_insert_eq b _ (by simp [B0])] at h1; omega
  have hS_ge2 : 2 ≤ S.card :=
    hA2.trans (Finset.card_le_card (fun t ht =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a, by simp [B0], (Finset.mem_sdiff.mp ht).1⟩, (Finset.mem_sdiff.mp ht).2⟩))
  by_contra hlt
  change ¬ 3 ≤ S.card at hlt
  have hS2 : S.card = 2 := by omega
  obtain ⟨p, q, _hpq, hSpq⟩ := Finset.card_eq_two.mp hS2
  have hA_eq : out a \ B0 = S := Finset.eq_of_subset_of_card_le (fun t ht =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a, by simp [B0], (Finset.mem_sdiff.mp ht).1⟩, (Finset.mem_sdiff.mp ht).2⟩) (by rw [hS2]; exact hA2)
  have hB_eq : out b \ B0 = S := by
    have hob := out_eq_insert_sdiff out hirr hasym hbc_o hab_o
    have hrot : ({b, c, a} : Finset ℤ) = B0 := by ext t; simp [B0]; tauto
    rw [hrot] at hob
    have h1 := hmin b
    rw [hob, card_insert_eq c _ (by simp [B0])] at h1
    exact Finset.eq_of_subset_of_card_le (fun t ht =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨b, by simp [B0], (Finset.mem_sdiff.mp ht).1⟩, (Finset.mem_sdiff.mp ht).2⟩) (by rw [hS2]; omega)
  have hC_eq : out c \ B0 = S := by
    have hoc := out_eq_insert_sdiff out hirr hasym hca_o hbc_o
    have hrot : ({c, a, b} : Finset ℤ) = B0 := by ext t; simp [B0]; tauto
    rw [hrot] at hoc
    have h1 := hmin c
    rw [hoc, card_insert_eq a _ (by simp [B0])] at h1
    exact Finset.eq_of_subset_of_card_le (fun t ht =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨c, by simp [B0], (Finset.mem_sdiff.mp ht).1⟩, (Finset.mem_sdiff.mp ht).2⟩) (by rw [hS2]; omega)
  have hbud := cycle_budget out hirr hasym heq hab hac hbc hab_o hbc_o hca_o
  dsimp only at hbud
  change ((out b \ B0) \ (out a \ B0)).card + ((out a \ B0).biUnion (fun u => out u \ (B0 ∪ S))).card ≤ (out a \ B0).card at hbud
  rw [hA_eq, hB_eq, Finset.sdiff_self, Finset.card_empty, zero_add, hS2] at hbud
  -- Let E := (out p ∪ out q) \ (B0 ∪ S); |E| ≤ 2
  let E : Finset ℤ := S.biUnion (fun u => out u \ (B0 ∪ S))
  have hE2 : E.card ≤ 2 := hbud
  have hpa : p ∈ out a := (Finset.mem_sdiff.mp (hA_eq.symm ▸ hSpq.symm ▸ by simp : p ∈ out a \ B0)).1
  have hpb : p ∈ out b := (Finset.mem_sdiff.mp (hB_eq.symm ▸ hSpq.symm ▸ by simp : p ∈ out b \ B0)).1
  have hpc : p ∈ out c := (Finset.mem_sdiff.mp (hC_eq.symm ▸ hSpq.symm ▸ by simp : p ∈ out c \ B0)).1
  have hqa : q ∈ out a := (Finset.mem_sdiff.mp (hA_eq.symm ▸ hSpq.symm ▸ by simp : q ∈ out a \ B0)).1
  have hqb : q ∈ out b := (Finset.mem_sdiff.mp (hB_eq.symm ▸ hSpq.symm ▸ by simp : q ∈ out b \ B0)).1
  have hqc : q ∈ out c := (Finset.mem_sdiff.mp (hC_eq.symm ▸ hSpq.symm ▸ by simp : q ∈ out c \ B0)).1
  by_cases hpq_o : q ∈ out p
  · have hqp_no : p ∉ out q := hasym p q hpq_o
    have hsub : out q ⊆ E := by
      intro t ht
      have htnU : t ∉ B0 ∪ S := by
        simp only [Finset.mem_union, B0, hSpq, Finset.mem_insert, Finset.mem_singleton]
        rintro ((h | h | h) | (h | h))
        · exact hasym a q hqa (h ▸ ht)
        · exact hasym b q hqb (h ▸ ht)
        · exact hasym c q hqc (h ▸ ht)
        · exact hqp_no (h ▸ ht)
        · exact hirr q (h ▸ ht)
      exact Finset.mem_biUnion.mpr ⟨q, hSpq.symm ▸ by simp, Finset.mem_sdiff.mpr ⟨ht, htnU⟩⟩
    have := (hmin q).trans (Finset.card_le_card hsub)
    omega
  · have hsub : out p ⊆ E := by
      intro t ht
      have htnU : t ∉ B0 ∪ S := by
        simp only [Finset.mem_union, B0, hSpq, Finset.mem_insert, Finset.mem_singleton]
        rintro ((h | h | h) | (h | h))
        · exact hasym a p hpa (h ▸ ht)
        · exact hasym b p hpb (h ▸ ht)
        · exact hasym c p hpc (h ▸ ht)
        · exact hirr p (h ▸ ht)
        · exact hpq_o (h ▸ ht)
      exact Finset.mem_biUnion.mpr ⟨p, hSpq.symm ▸ by simp, Finset.mem_sdiff.mpr ⟨ht, htnU⟩⟩
    have := (hmin p).trans (Finset.card_le_card hsub)
    omega

private def GoodBlock (out : ℤ → Finset ℤ) (B : Finset ℤ) : Prop :=
  B.card = 3 ∧
  (B.biUnion out \ B).card = 3 ∧
  ((∃ w ∈ B, out w = B.biUnion out \ B) ∨ (∀ w ∈ B, ∃ u ∈ B, u ∈ out w))

private lemma goodBlock_step (out : ℤ → Finset ℤ)
    (hirr : ∀ u, u ∉ out u) (hasym : ∀ u w, w ∈ out u → u ∉ out w)
    (hconn : ∀ u w, Relation.ReflTransGen (fun i j => j ∈ out i) u w)
    (heq : ∀ u, (out u).card = (second out u).card)
    (hmin : ∀ u, 3 ≤ (out u).card)
    {B : Finset ℤ} (hG : GoodBlock out B) :
    let B' := B.biUnion out \ B
    GoodBlock out B' ∧ ∃ p ∈ B, B' ⊆ out p := by
  intro B'
  rcases hG with ⟨hBc, hB'c, hcase⟩
  rcases hcase with ⟨w, hwB, hw_eq⟩ | hcyc
  · have hT_card : (B'.biUnion out \ B').card = 3 := by
      have hsec : B'.biUnion out \ B' = second out w := by
        dsimp only [B']; rw [← hw_eq]; rfl
      rw [hsec, ← heq w, hw_eq, hB'c]
    refine ⟨⟨hB'c, hT_card, ?_⟩, ⟨w, hwB, hw_eq ▸ Finset.Subset.rfl⟩⟩
    by_cases hsink : ∃ s ∈ B', ∀ u ∈ B', u ∉ out s
    · left
      obtain ⟨s, hsB', hs⟩ := hsink
      refine ⟨s, hsB', ?_⟩
      have hsub : out s ⊆ B'.biUnion out \ B' := by
        intro t ht
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨s, hsB', ht⟩, fun htB' => hs t htB' ht⟩
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hT_card]; exact hmin s)
    · right
      push Not at hsink
      exact hsink
  · obtain ⟨a, b, c, hab, hac, hbc, hBeq, hab_o, hbc_o, hca_o⟩ := card3_cycle out hirr hasym B hBc hcyc
    have hB'c' : (({a, b, c} : Finset ℤ).biUnion out \ {a, b, c}).card = 3 := by
      rw [← hBeq]; exact hB'c
    have hall := tri_step_all out hirr hasym hconn heq hmin hab hac hbc hab_o hbc_o hca_o hB'c'
    dsimp only at hall
    rw [← hBeq] at hall
    -- Every vertex in B points to every vertex in B', so B' has no arcs back to B!
    let T : Finset ℤ := B'.biUnion out \ B'
    have hT_le : T.card ≤ 3 := by
      have hsub : insert c T ⊆ second out a := by
        intro t ht
        simp only [second, Finset.mem_sdiff, Finset.mem_biUnion]
        rcases Finset.mem_insert.mp ht with htc | htT
        · rw [htc]
          exact ⟨⟨b, hab_o, hbc_o⟩, hasym c a hca_o⟩
        · obtain ⟨h1, htnB'⟩ := Finset.mem_sdiff.mp htT
          obtain ⟨u, huB', htu⟩ := Finset.mem_biUnion.mp h1
          refine ⟨⟨u, hall.1 huB', htu⟩, ?_⟩
          intro hta
          by_cases htB : t ∈ B
          · rw [hBeq] at htB
            simp only [Finset.mem_insert, Finset.mem_singleton] at htB
            rcases htB with h | h | h
            · exact hasym a u (hall.1 huB') (h ▸ htu)
            · exact hasym b u (hall.2.1 huB') (h ▸ htu)
            · exact hasym c u (hall.2.2 huB') (h ▸ htu)
          · exact htnB' (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a, hBeq ▸ by simp, hta⟩, htB⟩)
      have hcT : c ∉ T := by
        intro hc
        obtain ⟨u, huB', hcu⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hc).1
        exact hasym c u (hall.2.2 huB') hcu
      have hoa_c : (out a).card = 4 := by
        have hoa := out_eq_insert_sdiff out hirr hasym hab_o hca_o
        rw [← hBeq] at hoa
        have hAeq : out a \ B = B' := by
          refine Finset.eq_of_subset_of_card_le (fun t ht =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a, hBeq ▸ by simp, (Finset.mem_sdiff.mp ht).1⟩, (Finset.mem_sdiff.mp ht).2⟩) ?_
          rw [hB'c]
          have hsubB' : B' ⊆ out a \ B := fun t ht =>
            Finset.mem_sdiff.mpr ⟨hall.1 ht, (Finset.mem_sdiff.mp ht).2⟩
          exact (by rw [← hB'c]; exact Finset.card_le_card hsubB')
        rw [hoa, hAeq, card_insert_eq b B' (fun hb => (Finset.mem_sdiff.mp hb).2 (hBeq ▸ by simp)), hB'c]
      have hle := Finset.card_le_card hsub
      rw [card_insert_eq c T hcT, ← heq a, hoa_c] at hle
      omega
    refine ⟨?_, ⟨a, hBeq ▸ by simp, hall.1⟩⟩
    by_cases hsink : ∃ s ∈ B', ∀ u ∈ B', u ∉ out s
    · obtain ⟨s, hsB', hs⟩ := hsink
      have hsub : out s ⊆ T := fun t ht =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨s, hsB', ht⟩, fun htB' => hs t htB' ht⟩
      have hT3 : T.card = 3 := by
        have := (hmin s).trans (Finset.card_le_card hsub); omega
      exact ⟨hB'c, hT3, Or.inl ⟨s, hsB', Finset.eq_of_subset_of_card_le hsub (by rw [hT3]; exact hmin s)⟩⟩
    · push Not at hsink
      have hT_ge : 3 ≤ T.card := no_card2_next_of_cycle out hirr hasym heq hmin hB'c hsink
      have hT3 : T.card = 3 := by omega
      exact ⟨hB'c, hT3, Or.inr hsink⟩

end Mse4941096H1

theorem OMA.solution : OMA.R_mse_4941096_R2.H1 := by
  open OMA.S_mse_4941096 OMA.R_mse_4941096_R2 Mse4941096H1 in
  intro out hG v hvmin hvcyc hvcard
  rcases hG with ⟨hirr, hasym, hconn, ⟨W, hW⟩, heq⟩
  have hmin : ∀ u, 3 ≤ (out u).card := fun u => hvcard ▸ hvmin u
  have hW0 : (0 : ℤ) ≤ (W : ℤ) := Int.natCast_nonneg W
  let step : Finset ℤ → Finset ℤ := fun B => B.biUnion out \ B
  let B : ℕ → Finset ℤ := fun n => step^[n] (out v)
  have hB0 : B 0 = out v := rfl
  have hBs : ∀ n, B (n + 1) = step (B n) := fun n => Function.iterate_succ_apply' step n (out v)
  have hGood : ∀ n, GoodBlock out (B n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hvcard, ?_, Or.inr hvcyc⟩
      have hsec : (out v).biUnion out \ out v = second out v := rfl
      rw [hB0, hsec, ← heq v, hvcard]
    | succ n ih =>
      rw [hBs n]
      exact (goodBlock_step out hirr hasym hconn heq hmin ih).1
  have hPar : ∀ n, ∃ p : ℤ, B n ⊆ out p ∧ (n = 0 → p = v) ∧ (∀ m, n = m + 1 → p ∈ B m) := by
    intro n
    cases n with
    | zero => exact ⟨v, Finset.Subset.rfl, fun _ => rfl, fun m hm => by omega⟩
    | succ m =>
      obtain ⟨p, hpB, hpSub⟩ := (goodBlock_step out hirr hasym hconn heq hmin (hGood m)).2
      exact ⟨p, by rw [hBs m]; exact hpSub, fun h => by omega, fun m' hm' => by
        have : m = m' := by omega
        subst this; exact hpB⟩
  have hne : ∀ n, (B n).Nonempty := fun n => Finset.card_pos.mp (by rw [(hGood n).1]; omega)
  let c : ℕ → ℤ := fun n => (B n).min' (hne n)
  have hcmem : ∀ n, c n ∈ B n := fun n => Finset.min'_mem (B n) (hne n)
  have hdiam : ∀ n, ∀ x ∈ B n, c n - 2 * (W : ℤ) ≤ x ∧ x ≤ c n + 2 * (W : ℤ) := by
    intro n x hx
    obtain ⟨p, hpSub, _, _⟩ := hPar n
    have hxW := hW p x (hpSub hx)
    have hcW := hW p (c n) (hpSub (hcmem n))
    constructor <;> linarith
  have hstep_c : ∀ n, c n - 3 * (W : ℤ) ≤ c (n + 1) ∧ c (n + 1) ≤ c n + 3 * (W : ℤ) := by
    intro n
    obtain ⟨p, hpSub, _, hpBm⟩ := hPar (n + 1)
    have hpBn : p ∈ B n := hpBm n rfl
    have h1 := hW p (c (n + 1)) (hpSub (hcmem (n + 1)))
    have h2 := hdiam n p hpBn
    constructor <;> linarith
  -- Strong connectivity: every z : ℤ is either v or in some B n
  have hall : ∀ z : ℤ, z = v ∨ ∃ n : ℕ, z ∈ B n := by
    intro z
    induction hconn v z with
    | refl => exact Or.inl rfl
    | @tail y z' _ hxz ih =>
      rcases ih with rfl | ⟨n, hn⟩
      · exact Or.inr ⟨0, hxz⟩
      · by_cases hmem : z' ∈ B n
        · exact Or.inr ⟨n, hmem⟩
        · refine Or.inr ⟨n + 1, ?_⟩
          rw [hBs n]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨y, hn, hxz⟩, hmem⟩
  have hcv : ∀ n : ℕ, v - (3 * (n : ℤ) + 1) * (W : ℤ) ≤ c n ∧ c n ≤ v + (3 * (n : ℤ) + 1) * (W : ℤ) := by
    intro n
    induction n with
    | zero =>
      have h0 := hW v (c 0) (hcmem 0)
      push_cast
      constructor <;> linarith
    | succ n ih =>
      have h1 := hstep_c n
      push_cast
      constructor <;> linarith
  by_cases hinj : Function.Injective B
  · -- B is injective: only finitely many n have c n ∈ [v - 3*W, v + 3*W]
    let win : Finset ℤ := Finset.Icc (v - 5 * (W : ℤ)) (v + 5 * (W : ℤ))
    have hfin_set : (B ⁻¹' (win.powerset : Set (Finset ℤ))).Finite :=
      Set.Finite.preimage (Set.injOn_of_injective hinj) win.powerset.finite_toSet
    have hsub_fin : {n : ℕ | v - 3 * (W : ℤ) ≤ c n ∧ c n ≤ v + 3 * (W : ℤ)} ⊆
        B ⁻¹' (win.powerset : Set (Finset ℤ)) := by
      intro n hn
      simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_powerset]
      intro x hx
      have hd := hdiam n x hx
      simp only [win, Finset.mem_Icc]
      constructor <;> linarith [hn.1, hn.2]
    have hfin : {n : ℕ | v - 3 * (W : ℤ) ≤ c n ∧ c n ≤ v + 3 * (W : ℤ)}.Finite :=
      hfin_set.subset hsub_fin
    obtain ⟨N, hN⟩ := hfin.bddAbove
    set N0 := N + 1
    have hout : ∀ n, N0 ≤ n → c n < v - 3 * (W : ℤ) ∨ v + 3 * (W : ℤ) < c n := by
      intro n hn
      by_contra hcon
      push Not at hcon
      have hle := hN (show n ∈ {n : ℕ | v - 3 * (W : ℤ) ≤ c n ∧ c n ≤ v + 3 * (W : ℤ)} from hcon)
      omega
    rcases hout N0 le_rfl with hl0 | hr0
    · have hl : ∀ n, N0 ≤ n → c n < v - 3 * (W : ℤ) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => exact hl0
        | succ n hn ih =>
          rcases hout (n + 1) (by omega) with h' | h'
          · exact h'
          · have := hstep_c n; linarith
      have hup : ∀ n, c n ≤ v + (3 * (N0 : ℤ) + 1) * (W : ℤ) := by
        intro n
        by_cases hn : N0 ≤ n
        · have := hl n hn; nlinarith
        · have h1 := (hcv n).2
          have h2 : (n : ℤ) ≤ (N0 : ℤ) := by exact_mod_cast (by omega : n ≤ N0)
          nlinarith
      rcases hall (v + (3 * (N0 : ℤ) + 1) * (W : ℤ) + 2 * (W : ℤ) + 1) with h' | ⟨n, hn⟩
      · nlinarith
      · have := hup n
        have := (hdiam n _ hn).2
        linarith
    · have hr : ∀ n, N0 ≤ n → v + 3 * (W : ℤ) < c n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => exact hr0
        | succ n hn ih =>
          rcases hout (n + 1) (by omega) with h' | h'
          · have := hstep_c n; linarith
          · exact h'
      have hlow : ∀ n, v - (3 * (N0 : ℤ) + 1) * (W : ℤ) ≤ c n := by
        intro n
        by_cases hn : N0 ≤ n
        · have := hr n hn; nlinarith
        · have h1 := (hcv n).1
          have h2 : (n : ℤ) ≤ (N0 : ℤ) := by exact_mod_cast (by omega : n ≤ N0)
          nlinarith
      rcases hall (v - (3 * (N0 : ℤ) + 1) * (W : ℤ) - 2 * (W : ℤ) - 1) with h' | ⟨n, hn⟩
      · nlinarith
      · have := hlow n
        have := (hdiam n _ hn).1
        linarith
  · -- B is not injective -> periodic -> bounded above!
    unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    obtain ⟨i, j, hij, hBij⟩ : ∃ i j : ℕ, i < j ∧ B i = B j := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨a, b, h, hab⟩
      · exact ⟨b, a, h, hab.symm⟩
    have hper : ∀ n, ∃ k, k < j ∧ B n = B k := by
      intro n
      induction n with
      | zero => exact ⟨0, by omega, rfl⟩
      | succ n ih =>
        obtain ⟨k, hk, hBk⟩ := ih
        by_cases hk1 : k + 1 < j
        · exact ⟨k + 1, hk1, by rw [hBs n, hBk, ← hBs k]⟩
        · have hkj : k + 1 = j := by omega
          refine ⟨i, hij, ?_⟩
          rw [hBs n, hBk, ← hBs k, hkj, hBij]
    have hup : ∀ n, c n ≤ v + (3 * (j : ℤ) + 1) * (W : ℤ) := by
      intro n
      obtain ⟨k, hk, hBk⟩ := hper n
      have hck : c n = c k := by simp only [c, hBk]
      rw [hck]
      have h1 := (hcv k).2
      have h2 : (k : ℤ) ≤ (j : ℤ) := by exact_mod_cast hk.le
      nlinarith
    rcases hall (v + (3 * (j : ℤ) + 1) * (W : ℤ) + 2 * (W : ℤ) + 1) with h' | ⟨n, hn⟩
    · nlinarith
    · have := hup n
      have := (hdiam n _ hn).2
      linarith
