import OMAStatements.S_arxiv_2210_11184

open scoped BigOperators Matrix
open OMA.S_arxiv_2210_11184

namespace Arxiv221011184

abbrev Triple (n : ℕ) := {T : Finset (Fin n) // T.card = 3}
abbrev Pair (n : ℕ) := {P : Finset (Fin n) // P.card = 2}

/-! ### Section 1: Basic combinatorics of J(n, 4) -/

lemma card_inter_eq_of_dist {n : ℕ} {x y : Vertex n} {d : ℕ} (hd : d ≤ 4) :
    johnsonDist x y = d ↔ (x.val ∩ y.val).card = 4 - d := by
  have hle : (x.val ∩ y.val).card ≤ 4 :=
    (Finset.card_le_card Finset.inter_subset_left).trans x.property.le
  unfold johnsonDist; omega

lemma johnsonDist_symm {n : ℕ} (x y : Vertex n) : johnsonDist x y = johnsonDist y x := by
  unfold johnsonDist; rw [Finset.inter_comm]

lemma johnsonDist_self {n : ℕ} (x : Vertex n) : johnsonDist x x = 0 := by
  unfold johnsonDist; simp [x.property]

lemma johnsonDist_eq_zero {n : ℕ} {x y : Vertex n} : johnsonDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    have h4 : (x.val ∩ y.val).card = 4 := (card_inter_eq_of_dist (by omega)).mp h
    have heq1 : x.val ∩ y.val = x.val :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [x.property, h4])
    have heq2 : x.val ∩ y.val = y.val :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [y.property, h4])
    exact Subtype.ext (heq1.symm.trans heq2)
  · rintro rfl; exact johnsonDist_self x

lemma johnsonDist_triangle {n : ℕ} (x y z : Vertex n) :
    johnsonDist x z ≤ johnsonDist x y + johnsonDist y z := by
  have h1 : x.val \ z.val ⊆ (x.val \ y.val) ∪ (y.val \ z.val) := by
    intro a ha; simp only [Finset.mem_sdiff, Finset.mem_union] at ha ⊢
    by_cases hy : a ∈ y.val
    · exact Or.inr ⟨hy, ha.2⟩
    · exact Or.inl ⟨ha.1, hy⟩
  have hcard : ∀ u v : Vertex n, (u.val \ v.val).card = johnsonDist u v := by
    intro u v
    have h := Finset.card_sdiff_add_card_inter u.val v.val
    rw [u.property] at h; unfold johnsonDist; omega
  rw [← hcard x z, ← hcard x y, ← hcard y z]
  exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)

lemma card_vertex (n : ℕ) : Fintype.card (Vertex n) = n.choose 4 := by
  classical
  have e : Vertex n ≃ {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard 4} :=
    { toFun := fun x => ⟨x.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.property⟩⟩
      invFun := fun x => ⟨x.val, (Finset.mem_powersetCard.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_sdiff_eq_dist {n : ℕ} (x y : Vertex n) :
    (x.val \ y.val).card = johnsonDist x y ∧ (y.val \ x.val).card = johnsonDist x y := by
  have h1 := Finset.card_sdiff_add_card_inter x.val y.val
  have h2 := Finset.card_sdiff_add_card_inter y.val x.val
  rw [Finset.inter_comm] at h2
  rw [x.property] at h1; rw [y.property] at h2
  unfold johnsonDist; omega

lemma insert_erase_card {n : ℕ} (x : Vertex n) {a b : Fin n} (ha : a ∈ x.val) (hb : b ∉ x.val) :
    (insert b (x.val.erase a)).card = 4 := by
  have hbn : b ∉ x.val.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hbn, Finset.card_erase_of_mem ha, x.property]

lemma dist_insert_erase {n : ℕ} (x : Vertex n) {a b : Fin n} (ha : a ∈ x.val) (hb : b ∉ x.val) :
    johnsonDist x ⟨insert b (x.val.erase a), insert_erase_card x ha hb⟩ = 1 := by
  have hba : b ≠ a := fun h => hb (h ▸ ha)
  have hint : x.val ∩ insert b (x.val.erase a) = x.val.erase a := by
    ext c; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hc, rfl | ⟨hca, _⟩⟩
      · exact (hb hc).elim
      · exact ⟨hca, hc⟩
    · rintro ⟨hca, hc⟩; exact ⟨hc, Or.inr ⟨hca, hc⟩⟩
  exact (card_inter_eq_of_dist (d := 1) (by omega)).mpr (by rw [hint, Finset.card_erase_of_mem ha, x.property])

lemma exists_insert_erase_of_dist_one {n : ℕ} {x y : Vertex n} (h : johnsonDist x y = 1) :
    ∃ a ∈ x.val, ∃ b ∉ x.val, y.val = insert b (x.val.erase a) := by
  have ⟨hs1, hs2⟩ := card_sdiff_eq_dist x y
  rw [h] at hs1 hs2
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hs1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hs2
  have ha_mem : a ∈ x.val \ y.val := ha ▸ Finset.mem_singleton_self a
  have hb_mem : b ∈ y.val \ x.val := hb ▸ Finset.mem_singleton_self b
  rw [Finset.mem_sdiff] at ha_mem hb_mem
  refine ⟨a, ha_mem.1, b, hb_mem.2, ?_⟩
  ext c; simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro hc
    by_cases hcx : c ∈ x.val
    · right; refine ⟨fun hca => ha_mem.2 (hca ▸ hc), hcx⟩
    · left
      have : c ∈ y.val \ x.val := Finset.mem_sdiff.mpr ⟨hc, hcx⟩
      rw [hb, Finset.mem_singleton] at this; exact this
  · rintro (rfl | ⟨hca, hcx⟩)
    · exact hb_mem.1
    · by_contra hcy
      have : c ∈ x.val \ y.val := Finset.mem_sdiff.mpr ⟨hcx, hcy⟩
      rw [ha, Finset.mem_singleton] at this; exact hca this

lemma sum_neighbors {n : ℕ} (x : Vertex n) (f : Vertex n → ℝ) :
    (∑ y : Vertex n, if johnsonDist x y = 1 then f y else 0) =
    ∑ p ∈ x.val ×ˢ (Finset.univ \ x.val),
      if h : p.1 ∈ x.val ∧ p.2 ∉ x.val then
        f ⟨insert p.2 (x.val.erase p.1), insert_erase_card x h.1 h.2⟩
      else 0 := by
  classical
  rw [← Finset.sum_filter]
  symm
  let g : Fin n × Fin n → Vertex n := fun p =>
    if h : p.1 ∈ x.val ∧ p.2 ∉ x.val then
      ⟨insert p.2 (x.val.erase p.1), insert_erase_card x h.1 h.2⟩ else x
  have hg_eq : ∀ p (h : p.1 ∈ x.val ∧ p.2 ∉ x.val),
      g p = ⟨insert p.2 (x.val.erase p.1), insert_erase_card x h.1 h.2⟩ := fun p h => by
    dsimp only [g]; exact dif_pos h
  refine Finset.sum_nbij g ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hg_eq p hp]
    exact dist_insert_erase x hp.1 hp.2
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp1 hp2
    rw [hg_eq p1 hp1, hg_eq p2 hp2] at heq
    have heq' : insert p1.2 (x.val.erase p1.1) = insert p2.2 (x.val.erase p2.1) := congrArg Subtype.val heq
    have h1 : p1.2 = p2.2 := by
      have hm : p1.2 ∈ insert p2.2 (x.val.erase p2.1) := heq' ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hm with h | h
      · exact h
      · exact (hp1.2 (Finset.mem_of_mem_erase h)).elim
    have h2 : p1.1 = p2.1 := by
      by_contra hne
      have hm : p2.1 ∈ insert p1.2 (x.val.erase p1.1) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hp2.1⟩)
      rw [heq'] at hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hp2.2 (h ▸ hp2.1)
      · exact (Finset.mem_erase.mp h).1 rfl
    exact Prod.ext h2 h1
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨a, ha, b, hb, hval⟩ := exists_insert_erase_of_dist_one hy
    refine ⟨(a, b), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and]; exact ⟨ha, hb⟩
    · rw [hg_eq (a, b) ⟨ha, hb⟩]; exact Subtype.ext hval.symm
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
    rw [hg_eq p hp]
    exact dif_pos hp

lemma deg_vertex {n : ℕ} (x : Vertex n) :
    (Finset.univ.filter fun y : Vertex n => johnsonDist x y = 1).card = 4 * (n - 4) := by
  classical
  have h := sum_neighbors x (fun _ => (1 : ℝ))
  have h1 : (∑ y : Vertex n, if johnsonDist x y = 1 then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun y : Vertex n => johnsonDist x y = 1).card : ℝ) := by
    rw [Finset.sum_boole]
  have h2 : (∑ p ∈ x.val ×ˢ (Finset.univ \ x.val),
      if h : p.1 ∈ x.val ∧ p.2 ∉ x.val then (1 : ℝ) else 0) =
      ((x.val ×ˢ (Finset.univ \ x.val)).card : ℝ) := by
    calc _ = ∑ _p ∈ x.val ×ˢ (Finset.univ \ x.val), (1 : ℝ) := by
            refine Finset.sum_congr rfl (fun p hp => ?_)
            simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
            rw [dif_pos hp]
      _ = ((x.val ×ˢ (Finset.univ \ x.val)).card : ℝ) := by simp
  have hc : (x.val ×ˢ (Finset.univ \ x.val)).card = 4 * (n - 4) := by
    rw [Finset.card_product, x.property, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, x.property]
  have heq : ((Finset.univ.filter fun y : Vertex n => johnsonDist x y = 1).card : ℝ) =
      ((4 * (n - 4) : ℕ) : ℝ) := by
    rw [← h1, h, h2, hc]
  exact_mod_cast heq

lemma exists_common_neighbor_of_dist_two {n : ℕ} {x y : Vertex n} (h : johnsonDist x y = 2) :
    ∃ z : Vertex n, johnsonDist x z = 1 ∧ johnsonDist z y = 1 := by
  have ⟨hs1, hs2⟩ := card_sdiff_eq_dist x y
  rw [h] at hs1 hs2
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (x.val \ y.val).card)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (y.val \ x.val).card)
  rw [Finset.mem_sdiff] at ha hb
  refine ⟨⟨insert b (x.val.erase a), insert_erase_card x ha.1 hb.2⟩,
    dist_insert_erase x ha.1 hb.2, ?_⟩
  apply (card_inter_eq_of_dist (d := 1) (by omega)).mpr
  have hint : insert b (x.val.erase a) ∩ y.val = insert b (x.val ∩ y.val) := by
    ext c; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨_, hcx⟩, hcy⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hcx, hcy⟩
    · rintro (rfl | ⟨hcx, hcy⟩)
      · exact ⟨Or.inl rfl, hb.1⟩
      · exact ⟨Or.inr ⟨fun hca => ha.2 (hca ▸ hcy), hcx⟩, hcy⟩
  rw [hint, Finset.card_insert_of_notMem (fun hm => hb.2 (Finset.mem_inter.mp hm).1)]
  have h2 := (card_inter_eq_of_dist (d := 2) (by omega)).mp h
  omega

/-- Common neighbors of `x` and `y` in `J(n, 4)`. -/
lemma card_common_neighbors {n : ℕ} (hn : 8 ≤ n) (x y : Vertex n) :
    ((Finset.univ.filter fun z : Vertex n => johnsonDist x z = 1 ∧ johnsonDist z y = 1).card : ℝ) =
    if johnsonDist x y = 0 then ((4 * (n - 4) : ℕ) : ℝ)
    else if johnsonDist x y = 1 then ((n - 2 : ℕ) : ℝ)
    else if johnsonDist x y = 2 then 4
    else 0 := by
  classical
  have hsum := sum_neighbors x (fun z => if johnsonDist z y = 1 then (1 : ℝ) else 0)
  have hlhs : (∑ z : Vertex n, if johnsonDist x z = 1 then
      (if johnsonDist z y = 1 then (1 : ℝ) else 0) else 0) =
      ((Finset.univ.filter fun z : Vertex n => johnsonDist x z = 1 ∧ johnsonDist z y = 1).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    split_ifs <;> simp_all
  rw [← hlhs, hsum]
  have hstep : ∀ p ∈ x.val ×ˢ (Finset.univ \ x.val),
      (if h : p.1 ∈ x.val ∧ p.2 ∉ x.val then
        (if johnsonDist ⟨insert p.2 (x.val.erase p.1), insert_erase_card x h.1 h.2⟩ y = 1 then (1 : ℝ) else 0)
      else 0) =
      if (x.val ∩ y.val).card + (if p.2 ∈ y.val then 1 else 0) - (if p.1 ∈ y.val then 1 else 0) = 3
      then 1 else 0 := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
    rw [dif_pos hp]
    have hcard_inter : (insert p.2 (x.val.erase p.1) ∩ y.val).card =
        (x.val ∩ y.val).card + (if p.2 ∈ y.val then 1 else 0) - (if p.1 ∈ y.val then 1 else 0) := by
      have h1 : (x.val.erase p.1) ∩ y.val = (x.val ∩ y.val).erase p.1 := by
        ext c; simp [and_assoc, and_left_comm]
      have h2 : p.2 ∉ (x.val.erase p.1) ∩ y.val := fun hm => hp.2 (Finset.mem_of_mem_erase (Finset.mem_inter.mp hm).1)
      by_cases hp2y : p.2 ∈ y.val
      · have hint : insert p.2 (x.val.erase p.1) ∩ y.val = insert p.2 ((x.val ∩ y.val).erase p.1) := by
          rw [← h1]; ext c; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | h, hcy⟩; exact Or.inl rfl; exact Or.inr ⟨h, hcy⟩
          · rintro (rfl | ⟨h, hcy⟩); exact ⟨Or.inl rfl, hp2y⟩; exact ⟨Or.inr h, hcy⟩
        rw [hint, Finset.card_insert_of_notMem (by rw [← h1]; exact h2), if_pos hp2y]
        by_cases hp1y : p.1 ∈ y.val
        · rw [if_pos hp1y, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hp.1, hp1y⟩)]
          have hpos : 0 < (x.val ∩ y.val).card := Finset.card_pos.mpr ⟨p.1, Finset.mem_inter.mpr ⟨hp.1, hp1y⟩⟩
          omega
        · rw [if_neg hp1y, Finset.erase_eq_of_notMem (fun hm => hp1y (Finset.mem_inter.mp hm).2)]; omega
      · have hint : insert p.2 (x.val.erase p.1) ∩ y.val = (x.val ∩ y.val).erase p.1 := by
          rw [← h1]; ext c; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | h, hcy⟩; exact (hp2y hcy).elim; exact ⟨h, hcy⟩
          · rintro ⟨h, hcy⟩; exact ⟨Or.inr h, hcy⟩
        rw [hint, if_neg hp2y]
        by_cases hp1y : p.1 ∈ y.val
        · rw [if_pos hp1y, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hp.1, hp1y⟩)]; omega
        · rw [if_neg hp1y, Finset.erase_eq_of_notMem (fun hm => hp1y (Finset.mem_inter.mp hm).2)]; omega
    have hd1 := card_inter_eq_of_dist (x := ⟨insert p.2 (x.val.erase p.1), insert_erase_card x hp.1 hp.2⟩) (y := y) (d := 1) (by omega)
    simp only [hd1, hcard_inter]
  rw [Finset.sum_congr rfl hstep, Finset.sum_product]
  have hxy_le : (x.val ∩ y.val).card ≤ 4 :=
    (Finset.card_le_card Finset.inter_subset_left).trans x.property.le
  have hsdx : (x.val \ y.val).card = 4 - (x.val ∩ y.val).card := by
    have := Finset.card_sdiff_add_card_inter x.val y.val; rw [x.property] at this; omega
  have hsdy : (y.val \ x.val).card = 4 - (x.val ∩ y.val).card := by
    have := Finset.card_sdiff_add_card_inter y.val x.val; rw [Finset.inter_comm, y.property] at this; omega
  have hcomp_in : ((Finset.univ \ x.val).filter (· ∈ y.val)).card = 4 - (x.val ∩ y.val).card := by
    have : (Finset.univ \ x.val).filter (· ∈ y.val) = y.val \ x.val := by
      ext c; simp [and_comm]
    rw [this, hsdy]
  have hcomp_out : ((Finset.univ \ x.val).filter (· ∉ y.val)).card = n - 8 + (x.val ∩ y.val).card := by
    have htot : (Finset.univ \ x.val).card = n - 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, x.property]
    have hsp := Finset.card_filter_add_card_filter_not (s := Finset.univ \ x.val) (p := (· ∈ y.val))
    rw [htot, hcomp_in] at hsp
    have hle_n : 4 + (4 - (x.val ∩ y.val).card) ≤ n := by
      have hu : (x.val ∪ y.val).card ≤ n := by
        calc (x.val ∪ y.val).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := Fintype.card_fin n
      have := Finset.card_union_add_card_inter x.val y.val
      rw [x.property, y.property] at this; omega
    omega
  have hx_in : (x.val.filter (· ∈ y.val)).card = (x.val ∩ y.val).card := by
    rw [Finset.filter_mem_eq_inter]
  have hx_out : (x.val.filter (· ∉ y.val)).card = 4 - (x.val ∩ y.val).card := by
    have : x.val.filter (· ∉ y.val) = x.val \ y.val := by ext c; simp
    rw [this, hsdx]
  -- Evaluate by cases on (x.val ∩ y.val).card ∈ {0, 1, 2, 3, 4}
  have hsplit : ∀ P : Fin n → Fin n → Prop, [DecidableRel P] →
      (∑ a ∈ x.val, ∑ b ∈ Finset.univ \ x.val, if P a b then (1 : ℝ) else 0) =
      (∑ a ∈ x.val.filter (· ∈ y.val), ∑ b ∈ (Finset.univ \ x.val).filter (· ∈ y.val), if P a b then (1 : ℝ) else 0) +
      (∑ a ∈ x.val.filter (· ∈ y.val), ∑ b ∈ (Finset.univ \ x.val).filter (· ∉ y.val), if P a b then (1 : ℝ) else 0) +
      (∑ a ∈ x.val.filter (· ∉ y.val), ∑ b ∈ (Finset.univ \ x.val).filter (· ∈ y.val), if P a b then (1 : ℝ) else 0) +
      (∑ a ∈ x.val.filter (· ∉ y.val), ∑ b ∈ (Finset.univ \ x.val).filter (· ∉ y.val), if P a b then (1 : ℝ) else 0) := by
    intro P _
    rw [← Finset.sum_filter_add_sum_filter_not x.val (· ∈ y.val)]
    simp_rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ \ x.val) (· ∈ y.val)]
    simp only [Finset.sum_add_distrib]; ring
  rw [hsplit]
  have h1 : ∀ c, (∑ a ∈ x.val.filter (· ∈ y.val), ∑ b ∈ (Finset.univ \ x.val).filter (· ∈ y.val),
      if c + (if b ∈ y.val then 1 else 0) - (if a ∈ y.val then 1 else 0) = 3 then (1 : ℝ) else 0) =
      if c = 3 then ((x.val ∩ y.val).card : ℝ) * ((4 - (x.val ∩ y.val).card : ℕ) : ℝ) else 0 := by
    intro c
    have : ∀ a ∈ x.val.filter (· ∈ y.val), ∀ b ∈ (Finset.univ \ x.val).filter (· ∈ y.val),
        (if c + (if b ∈ y.val then 1 else 0) - (if a ∈ y.val then 1 else 0) = 3 then (1 : ℝ) else 0) =
        if c = 3 then 1 else 0 := by
      intro a ha b hb; simp only [Finset.mem_filter] at ha hb
      simp [ha.2, hb.2]
    calc _ = ∑ a ∈ x.val.filter (· ∈ y.val), ∑ b ∈ (Finset.univ \ x.val).filter (· ∈ y.val),
          if c = 3 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => this a ha b hb))
      _ = _ := by
          split_ifs <;> simp [hx_in, hcomp_in]
  have h2 : ∀ c, (∑ a ∈ x.val.filter (· ∈ y.val), ∑ b ∈ (Finset.univ \ x.val).filter (· ∉ y.val),
      if c + (if b ∈ y.val then 1 else 0) - (if a ∈ y.val then 1 else 0) = 3 then (1 : ℝ) else 0) =
      if c = 4 then ((x.val ∩ y.val).card : ℝ) * ((n - 8 + (x.val ∩ y.val).card : ℕ) : ℝ) else 0 := by
    intro c
    have : ∀ a ∈ x.val.filter (· ∈ y.val), ∀ b ∈ (Finset.univ \ x.val).filter (· ∉ y.val),
        (if c + (if b ∈ y.val then 1 else 0) - (if a ∈ y.val then 1 else 0) = 3 then (1 : ℝ) else 0) =
        if c = 4 then 1 else 0 := by
      intro a ha b hb; simp only [Finset.mem_filter] at ha hb
      simp only [if_neg hb.2, if_pos ha.2, add_zero]
      by_cases hc : c = 4 <;> simp [hc] <;> omega
    calc _ = ∑ a ∈ x.val.filter (· ∈ y.val), ∑ b ∈ (Finset.univ \ x.val).filter (· ∉ y.val),
          if c = 4 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => this a ha b hb))
      _ = _ := by
          split_ifs <;> simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, hx_in, hcomp_out, Finset.sum_const_zero]
  have h3 : ∀ c, (∑ a ∈ x.val.filter (· ∉ y.val), ∑ b ∈ (Finset.univ \ x.val).filter (· ∈ y.val),
      if c + (if b ∈ y.val then 1 else 0) - (if a ∈ y.val then 1 else 0) = 3 then (1 : ℝ) else 0) =
      if c = 2 then ((4 - (x.val ∩ y.val).card : ℕ) : ℝ) * ((4 - (x.val ∩ y.val).card : ℕ) : ℝ) else 0 := by
    intro c
    have : ∀ a ∈ x.val.filter (· ∉ y.val), ∀ b ∈ (Finset.univ \ x.val).filter (· ∈ y.val),
        (if c + (if b ∈ y.val then 1 else 0) - (if a ∈ y.val then 1 else 0) = 3 then (1 : ℝ) else 0) =
        if c = 2 then 1 else 0 := by
      intro a ha b hb; simp only [Finset.mem_filter] at ha hb
      simp only [if_pos hb.2, if_neg ha.2, Nat.sub_zero]
      by_cases hc : c = 2 <;> simp [hc] <;> omega
    calc _ = ∑ a ∈ x.val.filter (· ∉ y.val), ∑ b ∈ (Finset.univ \ x.val).filter (· ∈ y.val),
          if c = 2 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => this a ha b hb))
      _ = _ := by
          split_ifs <;> simp [hx_out, hcomp_in]
  have h4 : ∀ c, (∑ a ∈ x.val.filter (· ∉ y.val), ∑ b ∈ (Finset.univ \ x.val).filter (· ∉ y.val),
      if c + (if b ∈ y.val then 1 else 0) - (if a ∈ y.val then 1 else 0) = 3 then (1 : ℝ) else 0) =
      if c = 3 then ((4 - (x.val ∩ y.val).card : ℕ) : ℝ) * ((n - 8 + (x.val ∩ y.val).card : ℕ) : ℝ) else 0 := by
    intro c
    have : ∀ a ∈ x.val.filter (· ∉ y.val), ∀ b ∈ (Finset.univ \ x.val).filter (· ∉ y.val),
        (if c + (if b ∈ y.val then 1 else 0) - (if a ∈ y.val then 1 else 0) = 3 then (1 : ℝ) else 0) =
        if c = 3 then 1 else 0 := by
      intro a ha b hb; simp only [Finset.mem_filter] at ha hb
      simp [ha.2, hb.2]
    calc _ = ∑ a ∈ x.val.filter (· ∉ y.val), ∑ b ∈ (Finset.univ \ x.val).filter (· ∉ y.val),
          if c = 3 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => this a ha b hb))
      _ = _ := by
          split_ifs <;> simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, hx_out, hcomp_out, Finset.sum_const_zero]
  rw [h1, h2, h3, h4]
  have hn_ge : 4 ≤ n := by
    calc 4 = x.val.card := x.property.symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := Fintype.card_fin n
  unfold johnsonDist
  interval_cases hc : (x.val ∩ y.val).card
  · simp
  · simp
  · simp; norm_num
  · have hn5 : 5 ≤ n := by
      have hu : (x.val ∪ y.val).card ≤ n := by
        calc (x.val ∪ y.val).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := Fintype.card_fin n
      have := Finset.card_union_add_card_inter x.val y.val
      rw [x.property, y.property, hc] at this; omega
    have hcast : ((n - 8 + 3 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) - 3 := by
      have : n - 8 + 3 + 3 = n - 2 := by omega
      have h' : ((n - 8 + 3 : ℕ) : ℝ) + 3 = ((n - 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, zero_add, add_zero, Nat.cast_ofNat,
      Nat.cast_one, one_mul, mul_one, hcast]
    ring
  · simp only [Nat.sub_self, ↓reduceIte, zero_add, add_zero, Nat.cast_ofNat]
    have : n - 8 + 4 = n - 4 := by omega
    rw [this]; push_cast; ring

/-! ### Section 2: Adjacency operator, U3/D3, U2_3/D2_3, and spectral lower bound -/

noncomputable def Aop {n : ℕ} (f : Vertex n → ℝ) (x : Vertex n) : ℝ :=
  ∑ y : Vertex n, if johnsonDist x y = 1 then f y else 0

lemma Aop_add {n : ℕ} (f g : Vertex n → ℝ) (x : Vertex n) :
    Aop (fun y => f y + g y) x = Aop f x + Aop g x := by
  unfold Aop; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)

lemma Aop_smul {n : ℕ} (c : ℝ) (f : Vertex n → ℝ) (x : Vertex n) :
    Aop (fun y => c * f y) x = c * Aop f x := by
  unfold Aop; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)

lemma Aop_selfAdj {n : ℕ} (f g : Vertex n → ℝ) :
    ∑ x : Vertex n, f x * Aop g x = ∑ x : Vertex n, Aop f x * g x := by
  unfold Aop
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
  rw [johnsonDist_symm y x]
  split_ifs <;> ring

lemma Aop_sq_eq {n : ℕ} (hn : 8 ≤ n) (f : Vertex n → ℝ) (x : Vertex n) :
    Aop (Aop f) x =
      (4 * ((n : ℝ) - 4)) * f x + ((n : ℝ) - 2) * Aop f x +
        4 * ∑ y : Vertex n, if johnsonDist x y = 2 then f y else 0 := by
  classical
  have h0 : Aop (Aop f) x =
      ∑ y : Vertex n, f y * ((Finset.univ.filter fun z : Vertex n => johnsonDist x z = 1 ∧ johnsonDist z y = 1).card : ℝ) := by
    unfold Aop
    calc ∑ z : Vertex n, (if johnsonDist x z = 1 then ∑ y : Vertex n, if johnsonDist z y = 1 then f y else 0 else 0)
        = ∑ z : Vertex n, ∑ y : Vertex n, if johnsonDist x z = 1 ∧ johnsonDist z y = 1 then f y else 0 := by
            refine Finset.sum_congr rfl (fun z _ => ?_)
            by_cases h1 : johnsonDist x z = 1
            · simp [h1]
            · simp [h1]
      _ = ∑ y : Vertex n, ∑ z : Vertex n, if johnsonDist x z = 1 ∧ johnsonDist z y = 1 then f y else 0 :=
            Finset.sum_comm
      _ = ∑ y : Vertex n, f y * ((Finset.univ.filter fun z : Vertex n => johnsonDist x z = 1 ∧ johnsonDist z y = 1).card : ℝ) := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h0]
  have hcast1 : ((4 * (n - 4) : ℕ) : ℝ) = 4 * ((n : ℝ) - 4) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; norm_num
  have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hrw : ∀ y : Vertex n,
      f y * ((Finset.univ.filter fun z : Vertex n => johnsonDist x z = 1 ∧ johnsonDist z y = 1).card : ℝ) =
      (if y = x then (4 * ((n : ℝ) - 4)) * f y else 0) +
      (if johnsonDist x y = 1 then ((n : ℝ) - 2) * f y else 0) +
      (if johnsonDist x y = 2 then 4 * f y else 0) := by
    intro y
    rw [card_common_neighbors hn x y, hcast1, hcast2]
    by_cases h0 : johnsonDist x y = 0
    · have hyx : y = x := (johnsonDist_eq_zero.mp h0).symm
      have h1 : johnsonDist x y ≠ 1 := by omega
      have h2 : johnsonDist x y ≠ 2 := by omega
      rw [if_pos h0, if_pos hyx, if_neg h1, if_neg h2]; ring
    · have hyx : y ≠ x := fun h => h0 (johnsonDist_eq_zero.mpr h.symm)
      by_cases h1 : johnsonDist x y = 1
      · simp [h0, h1, hyx]; ring
      · by_cases h2 : johnsonDist x y = 2
        · simp [h0, h1, h2, hyx]; ring
        · simp [h0, h1, h2, hyx]
  simp_rw [hrw, Finset.sum_add_distrib]
  have s0 : (∑ y : Vertex n, if y = x then 4 * ((n : ℝ) - 4) * f y else 0) = 4 * ((n : ℝ) - 4) * f x := by simp
  have s1 : (∑ y : Vertex n, if johnsonDist x y = 1 then ((n : ℝ) - 2) * f y else 0) = ((n : ℝ) - 2) * Aop f x := by
    unfold Aop; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)
  have s2 : (∑ y : Vertex n, if johnsonDist x y = 2 then 4 * f y else 0) =
      4 * ∑ y : Vertex n, if johnsonDist x y = 2 then f y else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)
  rw [s0, s1, s2]

noncomputable def U3 {n : ℕ} (ψ : Triple n → ℝ) (x : Vertex n) : ℝ :=
  ∑ T : Triple n, if T.val ⊆ x.val then ψ T else 0

noncomputable def D3 {n : ℕ} (f : Vertex n → ℝ) (T : Triple n) : ℝ :=
  ∑ x : Vertex n, if T.val ⊆ x.val then f x else 0

noncomputable def U23 {n : ℕ} (φ : Pair n → ℝ) (T : Triple n) : ℝ :=
  ∑ P : Pair n, if P.val ⊆ T.val then φ P else 0

noncomputable def D23 {n : ℕ} (ψ : Triple n → ℝ) (P : Pair n) : ℝ :=
  ∑ T : Triple n, if P.val ⊆ T.val then ψ T else 0

lemma U3_D3_adj {n : ℕ} (f : Vertex n → ℝ) (ψ : Triple n → ℝ) :
    ∑ x : Vertex n, f x * U3 ψ x = ∑ T : Triple n, D3 f T * ψ T := by
  unfold U3 D3
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl (fun x _ => by split_ifs <;> ring))

lemma U23_D23_adj {n : ℕ} (ψ : Triple n → ℝ) (φ : Pair n → ℝ) :
    ∑ T : Triple n, ψ T * U23 φ T = ∑ P : Pair n, D23 ψ P * φ P := by
  unfold U23 D23
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl (fun T _ => by split_ifs <;> ring))

lemma U3_D3_eq {n : ℕ} (f : Vertex n → ℝ) (x : Vertex n) :
    U3 (D3 f) x = Aop f x + 4 * f x := by
  classical
  have h1 : U3 (D3 f) x =
      ∑ y : Vertex n, f y * ((Finset.univ.filter fun T : Triple n => T.val ⊆ x.val ∧ T.val ⊆ y.val).card : ℝ) := by
    unfold U3 D3
    calc ∑ T : Triple n, (if T.val ⊆ x.val then ∑ y : Vertex n, if T.val ⊆ y.val then f y else 0 else 0)
        = ∑ T : Triple n, ∑ y : Vertex n, if T.val ⊆ x.val ∧ T.val ⊆ y.val then f y else 0 := by
            refine Finset.sum_congr rfl (fun T _ => by by_cases h : T.val ⊆ x.val <;> simp [h])
      _ = ∑ y : Vertex n, ∑ T : Triple n, if T.val ⊆ x.val ∧ T.val ⊆ y.val then f y else 0 := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h1]
  have hcard : ∀ y : Vertex n,
      (Finset.univ.filter fun T : Triple n => T.val ⊆ x.val ∧ T.val ⊆ y.val).card =
      (x.val ∩ y.val).card.choose 3 := by
    intro y
    have e : {T : Triple n // T ∈ Finset.univ.filter fun T : Triple n => T.val ⊆ x.val ∧ T.val ⊆ y.val} ≃
        {s : Finset (Fin n) // s ∈ (x.val ∩ y.val).powersetCard 3} :=
      { toFun := fun ⟨T, hT⟩ =>
          ⟨T.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_inter (Finset.mem_filter.mp hT).2.1
            (Finset.mem_filter.mp hT).2.2, T.property⟩⟩
        invFun := fun ⟨s, hs⟩ =>
          ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_powersetCard.mp hs).1.trans Finset.inter_subset_left,
            (Finset.mem_powersetCard.mp hs).1.trans Finset.inter_subset_right⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have := Fintype.card_congr e
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard] at this
    exact this
  have hterm : ∀ y : Vertex n,
      f y * ((Finset.univ.filter fun T : Triple n => T.val ⊆ x.val ∧ T.val ⊆ y.val).card : ℝ) =
      (if johnsonDist x y = 1 then f y else 0) + (if y = x then 4 * f y else 0) := by
    intro y
    rw [hcard y]
    have hle : (x.val ∩ y.val).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_left).trans x.property.le
    interval_cases hc : (x.val ∩ y.val).card
    · have h0 : johnsonDist x y ≠ 1 := by unfold johnsonDist; omega
      have hx : y ≠ x := fun h => by subst y; simp [x.property] at hc
      simp [h0, hx]
    · have h0 : johnsonDist x y ≠ 1 := by unfold johnsonDist; omega
      have hx : y ≠ x := fun h => by subst y; simp [x.property] at hc
      rw [show Nat.choose 1 3 = 0 from rfl]; simp [h0, hx]
    · have h0 : johnsonDist x y ≠ 1 := by unfold johnsonDist; omega
      have hx : y ≠ x := fun h => by subst y; simp [x.property] at hc
      rw [show Nat.choose 2 3 = 0 from rfl]; simp [h0, hx]
    · have h1 : johnsonDist x y = 1 := by unfold johnsonDist; omega
      have hx : y ≠ x := fun h => by subst y; simp [x.property] at hc
      simp [h1, hx]
    · have h0 : johnsonDist x y = 0 := by unfold johnsonDist; omega
      have h1 : johnsonDist x y ≠ 1 := by omega
      have hx : y = x := (johnsonDist_eq_zero.mp h0).symm
      rw [if_neg h1, if_pos hx]; norm_num; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  simp [Aop]

lemma D3_U3_eq {n : ℕ} (hn : 6 ≤ n) (ψ : Triple n → ℝ) (T : Triple n) :
    D3 (U3 ψ) T = ((n : ℝ) - 6) * ψ T + U23 (D23 ψ) T := by
  classical
  have hDU : D3 (U3 ψ) T =
      ∑ T' : Triple n, ψ T' * ((Finset.univ.filter fun x : Vertex n => T.val ⊆ x.val ∧ T'.val ⊆ x.val).card : ℝ) := by
    unfold D3 U3
    calc ∑ x : Vertex n, (if T.val ⊆ x.val then ∑ T' : Triple n, if T'.val ⊆ x.val then ψ T' else 0 else 0)
        = ∑ x : Vertex n, ∑ T' : Triple n, if T.val ⊆ x.val ∧ T'.val ⊆ x.val then ψ T' else 0 :=
            Finset.sum_congr rfl (fun x _ => by by_cases h : T.val ⊆ x.val <;> simp [h])
      _ = ∑ T' : Triple n, ∑ x : Vertex n, if T.val ⊆ x.val ∧ T'.val ⊆ x.val then ψ T' else 0 := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl (fun T' _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hUD : U23 (D23 ψ) T =
      ∑ T' : Triple n, ψ T' * ((Finset.univ.filter fun P : Pair n => P.val ⊆ T.val ∧ P.val ⊆ T'.val).card : ℝ) := by
    unfold U23 D23
    calc ∑ P : Pair n, (if P.val ⊆ T.val then ∑ T' : Triple n, if P.val ⊆ T'.val then ψ T' else 0 else 0)
        = ∑ P : Pair n, ∑ T' : Triple n, if P.val ⊆ T.val ∧ P.val ⊆ T'.val then ψ T' else 0 :=
            Finset.sum_congr rfl (fun P _ => by by_cases h : P.val ⊆ T.val <;> simp [h])
      _ = ∑ T' : Triple n, ∑ P : Pair n, if P.val ⊆ T.val ∧ P.val ⊆ T'.val then ψ T' else 0 := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl (fun T' _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hDU, hUD]
  have hcardP : ∀ T' : Triple n,
      (Finset.univ.filter fun P : Pair n => P.val ⊆ T.val ∧ P.val ⊆ T'.val).card =
      (T.val ∩ T'.val).card.choose 2 := by
    intro T'
    have e : {P : Pair n // P ∈ Finset.univ.filter fun P : Pair n => P.val ⊆ T.val ∧ P.val ⊆ T'.val} ≃
        {s : Finset (Fin n) // s ∈ (T.val ∩ T'.val).powersetCard 2} :=
      { toFun := fun ⟨P, hP⟩ =>
          ⟨P.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_inter (Finset.mem_filter.mp hP).2.1
            (Finset.mem_filter.mp hP).2.2, P.property⟩⟩
        invFun := fun ⟨s, hs⟩ =>
          ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_powersetCard.mp hs).1.trans Finset.inter_subset_left,
            (Finset.mem_powersetCard.mp hs).1.trans Finset.inter_subset_right⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have := Fintype.card_congr e
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard] at this
    exact this
  have hcardX : ∀ T' : Triple n,
      (Finset.univ.filter fun x : Vertex n => T.val ⊆ x.val ∧ T'.val ⊆ x.val).card =
      if T' = T then n - 3 else if (T.val ∩ T'.val).card = 2 then 1 else 0 := by
    intro T'
    have hu := Finset.card_union_add_card_inter T.val T'.val
    rw [T.property, T'.property] at hu
    by_cases hEq : T' = T
    · subst T'; rw [if_pos rfl]
      have e : {x : Vertex n // x ∈ Finset.univ.filter fun x : Vertex n => T.val ⊆ x.val ∧ T.val ⊆ x.val} ≃
          {a : Fin n // a ∈ (Finset.univ \ T.val)} :=
        { toFun := fun ⟨x, hx⟩ => by
            have hsub : T.val ⊆ x.val := (Finset.mem_filter.mp hx).2.1
            have h1 : (x.val \ T.val).card = 1 := by
              rw [Finset.card_sdiff_of_subset hsub, x.property, T.property]
            exact ⟨(Finset.card_eq_one.mp h1).choose, by
              set u := (Finset.card_eq_one.mp h1).choose
              have hc : x.val \ T.val = {u} := (Finset.card_eq_one.mp h1).choose_spec
              have hm : u ∈ x.val \ T.val := hc.symm ▸ Finset.mem_singleton_self u
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hm).2⟩⟩
          invFun := fun ⟨a, ha⟩ =>
            ⟨⟨insert a T.val, by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp ha).2, T.property]⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_insert _ _, Finset.subset_insert _ _⟩⟩
          left_inv := fun ⟨x, hx⟩ => by
            have hsub : T.val ⊆ x.val := (Finset.mem_filter.mp hx).2.1
            have h1 : (x.val \ T.val).card = 1 := by
              rw [Finset.card_sdiff_of_subset hsub, x.property, T.property]
            set u := (Finset.card_eq_one.mp h1).choose
            have hc : x.val \ T.val = {u} := (Finset.card_eq_one.mp h1).choose_spec
            apply Subtype.ext; apply Subtype.ext; ext c
            simp only [Finset.mem_insert]
            constructor
            · rintro (rfl | hct)
              · have hm : u ∈ x.val \ T.val := hc.symm ▸ Finset.mem_singleton_self u
                exact (Finset.mem_sdiff.mp hm).1
              · exact hsub hct
            · intro hcx
              by_cases hct : c ∈ T.val
              · exact Or.inr hct
              · left
                have hm : c ∈ x.val \ T.val := Finset.mem_sdiff.mpr ⟨hcx, hct⟩
                rw [hc, Finset.mem_singleton] at hm; exact hm
          right_inv := fun ⟨a, ha⟩ => by
            have haT : a ∉ T.val := (Finset.mem_sdiff.mp ha).2
            have hsd : insert a T.val \ T.val = {a} := by
              ext c; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | h, hnt⟩; rfl; exact (hnt h).elim
              · rintro rfl; exact ⟨Or.inl rfl, haT⟩
            apply Subtype.ext
            have h1 : (insert a T.val \ T.val).card = 1 := by rw [hsd]; simp
            set u := (Finset.card_eq_one.mp h1).choose
            have hc : insert a T.val \ T.val = {u} := (Finset.card_eq_one.mp h1).choose_spec
            have hm : u ∈ insert a T.val \ T.val := hc.symm ▸ Finset.mem_singleton_self u
            rw [hsd, Finset.mem_singleton] at hm; exact hm }
      have := Fintype.card_congr e
      rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, T.property] at this
      exact this
    · rw [if_neg hEq]
      have hne3 : (T.val ∩ T'.val).card ≠ 3 := by
        intro h3
        have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [T.property, h3])
        have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [T'.property, h3])
        exact hEq (Subtype.ext (h2.symm.trans h1))
      by_cases h2 : (T.val ∩ T'.val).card = 2
      · rw [if_pos h2]
        have hu4 : (T.val ∪ T'.val).card = 4 := by omega
        let x0 : Vertex n := ⟨T.val ∪ T'.val, hu4⟩
        refine Finset.card_eq_one.mpr ⟨x0, ?_⟩
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2'⟩
          have hsub : T.val ∪ T'.val ⊆ x.val := Finset.union_subset h1 h2'
          exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [x.property, hu4])).symm
        · rintro rfl; exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
      · rw [if_neg h2]
        have hlt2 : (T.val ∩ T'.val).card ≤ 1 := by
          have := (Finset.card_le_card (Finset.inter_subset_left (s₁ := T.val) (s₂ := T'.val))).trans T.property.le; omega
        have hu5 : 5 ≤ (T.val ∪ T'.val).card := by omega
        have hemp : (Finset.univ.filter fun x : Vertex n => T.val ⊆ x.val ∧ T'.val ⊆ x.val) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x _ ⟨h1, h2'⟩
          have := Finset.card_le_card (Finset.union_subset h1 h2')
          rw [x.property] at this; omega
        rw [hemp, Finset.card_empty]
  have hdiff : ∀ T' : Triple n,
      ψ T' * ((Finset.univ.filter fun x : Vertex n => T.val ⊆ x.val ∧ T'.val ⊆ x.val).card : ℝ) =
      (if T' = T then ((n : ℝ) - 6) * ψ T' else 0) +
      ψ T' * ((Finset.univ.filter fun P : Pair n => P.val ⊆ T.val ∧ P.val ⊆ T'.val).card : ℝ) := by
    intro T'
    rw [hcardX T', hcardP T']
    by_cases hEq : T' = T
    · subst T'
      have hi : (T.val ∩ T.val).card = 3 := by simp [T.property]
      rw [if_pos rfl, if_pos rfl, hi, Nat.cast_sub (by omega)]
      norm_num; ring
    · rw [if_neg hEq, if_neg hEq, zero_add]
      have hle3 : (T.val ∩ T'.val).card ≤ 2 := by
        have hle := (Finset.card_le_card (Finset.inter_subset_left (s₁ := T.val) (s₂ := T'.val))).trans T.property.le
        have hne3 : (T.val ∩ T'.val).card ≠ 3 := by
          intro h3
          have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [T.property, h3])
          have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [T'.property, h3])
          exact hEq (Subtype.ext (h2.symm.trans h1))
        omega
      interval_cases (T.val ∩ T'.val).card <;> simp
  simp_rw [hdiff, Finset.sum_add_distrib]
  simp

lemma norm_D3_ge_of_mem_range_U3 {n : ℕ} (hn : 6 ≤ n) (ψ : Triple n → ℝ) :
    ((n : ℝ) - 6) * (∑ x : Vertex n, (U3 ψ x) ^ 2) ≤ ∑ T : Triple n, (D3 (U3 ψ) T) ^ 2 := by
  have hnorm_U : ∑ x : Vertex n, (U3 ψ x) ^ 2 = ∑ T : Triple n, D3 (U3 ψ) T * ψ T := by
    calc ∑ x : Vertex n, (U3 ψ x) ^ 2
        = ∑ x : Vertex n, U3 ψ x * U3 ψ x := Finset.sum_congr rfl (fun _ _ => sq _)
      _ = ∑ T : Triple n, D3 (U3 ψ) T * ψ T := U3_D3_adj (U3 ψ) ψ
  rw [hnorm_U]
  have hB : ∑ T : Triple n, ψ T * U23 (D23 ψ) T = ∑ P : Pair n, (D23 ψ P) ^ 2 := by
    rw [U23_D23_adj]; exact Finset.sum_congr rfl (fun _ _ => (sq _).symm)
  have hdiff :
      (∑ T : Triple n, (D3 (U3 ψ) T) ^ 2) - ((n : ℝ) - 6) * (∑ T : Triple n, D3 (U3 ψ) T * ψ T) =
      ((n : ℝ) - 6) * (∑ P : Pair n, (D23 ψ P) ^ 2) + ∑ T : Triple n, (U23 (D23 ψ) T) ^ 2 := by
    rw [← hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [D3_U3_eq hn ψ T]; ring
  have hn6 : (0 : ℝ) ≤ (n : ℝ) - 6 := by
    have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnn1 : 0 ≤ ∑ P : Pair n, (D23 ψ P) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hnn2 : 0 ≤ ∑ T : Triple n, (U23 (D23 ψ) T) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith [mul_nonneg hn6 hnn1]

/-! ### Section 3: Quotient matrix properties, point-balance, and finite elimination n = 8, 9, 10 -/

lemma Aop_indicator_point {n : ℕ} (hn : 4 ≤ n) (u : Fin n) (x : Vertex n) :
    Aop (fun y : Vertex n => (n : ℝ) * (if u ∈ y.val then 1 else 0) - 4) x =
      (3 * (n : ℝ) - 16) * ((n : ℝ) * (if u ∈ x.val then 1 else 0) - 4) := by
  classical
  unfold Aop
  rw [sum_neighbors]
  have htot : (x.val ×ˢ (Finset.univ \ x.val)).card = 4 * (n - 4) := by
    rw [Finset.card_product, x.property, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, x.property]
  have hcast : ((4 * (n - 4) : ℕ) : ℝ) = 4 * ((n : ℝ) - 4) := by
    rw [Nat.cast_mul, Nat.cast_sub hn]; norm_num
  have hstep : ∀ p ∈ x.val ×ˢ (Finset.univ \ x.val),
      (if h : p.1 ∈ x.val ∧ p.2 ∉ x.val then
        (n : ℝ) * (if u ∈ insert p.2 (x.val.erase p.1) then 1 else 0) - 4 else 0) =
      (n : ℝ) * (if u = p.2 ∨ (u ≠ p.1 ∧ u ∈ x.val) then 1 else 0) - 4 := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
    rw [dif_pos hp]; simp [Finset.mem_insert, Finset.mem_erase]
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, htot, hcast]
  by_cases hux : u ∈ x.val
  · rw [if_pos hux]
    have hcnt : (∑ p ∈ x.val ×ˢ (Finset.univ \ x.val),
        if u = p.2 ∨ (u ≠ p.1 ∧ u ∈ x.val) then (1 : ℝ) else 0) = 3 * ((n : ℝ) - 4) := by
      rw [Finset.sum_product]
      have : ∀ a ∈ x.val, ∀ b ∈ Finset.univ \ x.val,
          (if u = b ∨ (u ≠ a ∧ u ∈ x.val) then (1 : ℝ) else 0) = if a ≠ u then 1 else 0 := by
        intro a _ b hb
        have hub : u ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ hux)
        simp [hub, hux, ne_comm]
      calc _ = ∑ a ∈ x.val, ∑ b ∈ Finset.univ \ x.val, if a ≠ u then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => this a ha b hb))
        _ = (x.val.erase u).card * ((Finset.univ \ x.val).card : ℝ) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              rw [← Finset.mul_sum, Finset.sum_boole, mul_comm]
              have hcard_e : (Finset.filter (fun a => a ≠ u) x.val).card = (x.val.erase u).card := by
                congr 1; ext a; simp [Finset.mem_erase, and_comm]
              rw [hcard_e]
        _ = 3 * ((n : ℝ) - 4) := by
              rw [Finset.card_erase_of_mem hux, x.property,
                Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, x.property,
                Nat.cast_sub hn]; norm_num
    rw [hcnt]; ring
  · rw [if_neg hux]
    have hcnt : (∑ p ∈ x.val ×ˢ (Finset.univ \ x.val),
        if u = p.2 ∨ (u ≠ p.1 ∧ u ∈ x.val) then (1 : ℝ) else 0) = 4 := by
      rw [Finset.sum_product]
      have hu_mem : u ∈ (Finset.univ : Finset (Fin n)) \ x.val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hux⟩
      have : ∀ a ∈ x.val, ∀ b ∈ Finset.univ \ x.val,
          (if u = b ∨ (u ≠ a ∧ u ∈ x.val) then (1 : ℝ) else 0) = if b = u then 1 else 0 := by
        intro a _ b _; simp [hux, eq_comm]
      calc _ = ∑ a ∈ x.val, ∑ b ∈ Finset.univ \ x.val, if b = u then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => this a ha b hb))
        _ = ∑ _a ∈ x.val, (1 : ℝ) := Finset.sum_congr rfl (fun _ _ => by simp [hu_mem])
        _ = 4 := by rw [Finset.sum_const, nsmul_eq_mul, x.property]; norm_num
    rw [hcnt]; ring

lemma mulVec_eq_zero_of_charpoly_ne_zero {M : Matrix (Fin 3) (Fin 3) ℤ} {lam : ℝ}
    (hlam : (M.charpoly.map (Int.castRingHom ℝ)).eval lam ≠ 0)
    {z : Fin 3 → ℝ} (hz : M.map (Int.cast : ℤ → ℝ) *ᵥ z = lam • z) : z = 0 := by
  have hdet : (Matrix.scalar (Fin 3) lam - M.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    have hcp : (M.map (Int.cast : ℤ → ℝ)).charpoly = M.charpoly.map (Int.castRingHom ℝ) := by
      simpa using (Matrix.charpoly_map M (Int.castRingHom ℝ))
    have hev : (M.map (Int.cast : ℤ → ℝ)).charpoly.eval lam =
        (Matrix.scalar (Fin 3) lam - M.map (Int.cast : ℤ → ℝ)).det := by
      rw [Matrix.eval_charpoly]
    rw [← hev, hcp]; exact hlam
  have h0 : (Matrix.scalar (Fin 3) lam - M.map (Int.cast : ℤ → ℝ)) *ᵥ z = 0 := by
    ext i
    have hi := congr_fun hz i
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, Matrix.scalar_apply,
      Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hu : IsUnit (Matrix.scalar (Fin 3) lam - M.map (Int.cast : ℤ → ℝ)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨U, hU⟩ := hu
  have h1 : (U⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ((U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ z) = 0 := by
    rw [hU, h0, Matrix.mulVec_zero]
  simpa [Matrix.mulVec_mulVec] using h1

lemma mulVec_Aop_layer {n : ℕ} {layer : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hQ : HasQuotient layer M) (v : Fin 3 → ℝ) (x : Vertex n) :
    Aop (fun y => v (layer y)) x = (M.map (Int.cast : ℤ → ℝ) *ᵥ v) (layer x) := by
  classical
  unfold Aop
  calc ∑ y : Vertex n, (if johnsonDist x y = 1 then v (layer y) else 0)
      = ∑ j : Fin 3, ∑ y : Vertex n, if johnsonDist x y = 1 ∧ layer y = j then v j else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          by_cases hd : johnsonDist x y = 1
          · simp [hd]
          · simp [hd]
    _ = ∑ j : Fin 3, ((Finset.univ.filter fun y : Vertex n => johnsonDist x y = 1 ∧ layer y = j).card : ℝ) * v j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = (M.map (Int.cast : ℤ → ℝ) *ᵥ v) (layer x) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hMj := hQ x j
          have hcast : ((M (layer x) j : ℤ) : ℝ) =
              ((Finset.univ.filter fun y : Vertex n => johnsonDist x y = 1 ∧ layer y = j).card : ℝ) := by
            rw [hMj]; norm_cast
          rw [hcast]

lemma layer_sum_Aop {n : ℕ} {layer : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hQ : HasQuotient layer M) (g : Vertex n → ℝ) (i : Fin 3) :
    (∑ x : Vertex n, if layer x = i then Aop g x else 0) =
    ((M.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ (fun j => ∑ y : Vertex n, if layer y = j then g y else 0)) i := by
  classical
  have h1 : (∑ x : Vertex n, if layer x = i then Aop g x else 0) =
      ∑ y : Vertex n, g y * ((M (layer y) i : ℤ) : ℝ) := by
    have hadj := Aop_selfAdj (fun x => if layer x = i then (1 : ℝ) else 0) g
    have hlhs : ∑ x : Vertex n, (if layer x = i then (1 : ℝ) else 0) * Aop g x =
        ∑ x : Vertex n, if layer x = i then Aop g x else 0 :=
      Finset.sum_congr rfl (fun x _ => by split_ifs <;> ring)
    rw [← hlhs, hadj]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hMy := hQ y i
    have hcast : ((M (layer y) i : ℤ) : ℝ) =
        ((Finset.univ.filter fun x : Vertex n => johnsonDist y x = 1 ∧ layer x = i).card : ℝ) := by
      rw [hMy]; norm_cast
    rw [hcast, mul_comm]
    congr 1
    unfold Aop
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp_all)
  rw [h1]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]
  calc ∑ y : Vertex n, g y * ((M (layer y) i : ℤ) : ℝ)
      = ∑ j : Fin 3, ∑ y : Vertex n, if layer y = j then g y * ((M j i : ℤ) : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => by simp)
    _ = ∑ j : Fin 3, ((M j i : ℤ) : ℝ) * ∑ y : Vertex n, if layer y = j then g y else 0 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)

lemma mulVec_transpose_eq_zero_of_charpoly_ne_zero {M : Matrix (Fin 3) (Fin 3) ℤ} {lam : ℝ}
    (hlam : (M.charpoly.map (Int.castRingHom ℝ)).eval lam ≠ 0)
    {z : Fin 3 → ℝ} (hz : (M.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z = lam • z) : z = 0 := by
  have hcp : (Mᵀ).charpoly = M.charpoly := Matrix.charpoly_transpose M
  have hmap : (Mᵀ).map (Int.cast : ℤ → ℝ) = (M.map (Int.cast : ℤ → ℝ))ᵀ := by
    ext i j; simp
  exact mulVec_eq_zero_of_charpoly_ne_zero (M := Mᵀ) (by rw [hcp]; exact hlam) (by rw [hmap]; exact hz)

/-- Point-balance for every layer: `n * |{x ∈ L_i | u ∈ x}| = 4 * |L_i|`. -/
lemma layer_point_balance {n : ℕ} (hn : 8 ≤ n) {layer : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hQ : HasQuotient layer M)
    (hcp : M.charpoly =
      (Polynomial.X - Polynomial.C (theta n 0)) *
      (Polynomial.X - Polynomial.C (theta n 2)) *
      (Polynomial.X - Polynomial.C (theta n 3)))
    (u : Fin n) (i : Fin 3) :
    (n : ℝ) * ((Finset.univ.filter fun x : Vertex n => layer x = i ∧ u ∈ x.val).card : ℝ) =
      4 * ((Finset.univ.filter fun x : Vertex n => layer x = i).card : ℝ) := by
  classical
  let g : Vertex n → ℝ := fun x => (n : ℝ) * (if u ∈ x.val then 1 else 0) - 4
  let z : Fin 3 → ℝ := fun j => ∑ y : Vertex n, if layer y = j then g y else 0
  have hz : (M.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z = (3 * (n : ℝ) - 16) • z := by
    ext j
    rw [← layer_sum_Aop hQ g j]
    simp only [Pi.smul_apply, smul_eq_mul, z, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs
    · exact Aop_indicator_point (by omega) u x
    · ring
  have hne : (M.charpoly.map (Int.castRingHom ℝ)).eval (3 * (n : ℝ) - 16) ≠ 0 := by
    rw [hcp]
    have hth0 : ((theta n 0 : ℤ) : ℝ) = 4 * (n : ℝ) - 16 := by unfold theta; push_cast; ring
    have hth2 : ((theta n 2 : ℤ) : ℝ) = 2 * (n : ℝ) - 14 := by unfold theta; push_cast; ring
    have hth3 : ((theta n 3 : ℤ) : ℝ) = (n : ℝ) - 10 := by unfold theta; push_cast; ring
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    simp only [RingHom.coe_coe, eq_intCast, hth0, hth2, hth3]
    have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 3 * (n : ℝ) - 16 - (4 * (n : ℝ) - 16) ≠ 0 := by linarith
    have h2 : 3 * (n : ℝ) - 16 - (2 * (n : ℝ) - 14) ≠ 0 := by linarith
    have h3 : 3 * (n : ℝ) - 16 - ((n : ℝ) - 10) ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hz0 := congr_fun (mulVec_transpose_eq_zero_of_charpoly_ne_zero hne hz) i
  simp only [z, g, Pi.zero_apply] at hz0
  have hrew : (∑ y : Vertex n, if layer y = i then (n : ℝ) * (if u ∈ y.val then 1 else 0) - 4 else 0) =
      (n : ℝ) * ((Finset.univ.filter fun x : Vertex n => layer x = i ∧ u ∈ x.val).card : ℝ) -
      4 * ((Finset.univ.filter fun x : Vertex n => layer x = i).card : ℝ) := by
    have hsplit : ∀ y : Vertex n,
        (if layer y = i then (n : ℝ) * (if u ∈ y.val then 1 else 0) - 4 else 0) =
        (n : ℝ) * (if layer y = i ∧ u ∈ y.val then 1 else 0) - 4 * (if layer y = i then 1 else 0) := by
      intro y; split_ifs <;> simp_all
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  linarith

lemma layer_const_through_point_sum {n : ℕ} (hn : 8 ≤ n) {layer : Vertex n → Fin 3}
    {M : Matrix (Fin 3) (Fin 3) ℤ} (hQ : HasQuotient layer M)
    (hcp : M.charpoly =
      (Polynomial.X - Polynomial.C (theta n 0)) *
      (Polynomial.X - Polynomial.C (theta n 2)) *
      (Polynomial.X - Polynomial.C (theta n 3)))
    (v : Fin 3 → ℝ) (u : Fin n) :
    (n : ℝ) * (∑ x : Vertex n, if u ∈ x.val then v (layer x) else 0) =
      4 * (∑ x : Vertex n, v (layer x)) := by
  classical
  calc (n : ℝ) * (∑ x : Vertex n, if u ∈ x.val then v (layer x) else 0)
      = ∑ i : Fin 3, v i * ((n : ℝ) * ((Finset.univ.filter fun x : Vertex n => layer x = i ∧ u ∈ x.val).card : ℝ)) := by
          rw [Finset.mul_sum]
          have h1 : ∀ x : Vertex n,
              (n : ℝ) * (if u ∈ x.val then v (layer x) else 0) =
              ∑ i : Fin 3, if layer x = i ∧ u ∈ x.val then v i * (n : ℝ) else 0 := by
            intro x
            by_cases hu : u ∈ x.val
            · simp [hu, mul_comm]
            · simp [hu]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    _ = ∑ i : Fin 3, v i * (4 * ((Finset.univ.filter fun x : Vertex n => layer x = i).card : ℝ)) := by
          refine Finset.sum_congr rfl (fun i _ => by rw [layer_point_balance hn hQ hcp u i])
    _ = 4 * (∑ x : Vertex n, v (layer x)) := by
          rw [Finset.mul_sum]
          have h2 : ∀ x : Vertex n,
              4 * v (layer x) = ∑ i : Fin 3, if layer x = i then v i * 4 else 0 := by
            intro x; simp [mul_comm]
          simp_rw [h2]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring

/-- Extract tridiagonal quotient parameters and prove `n ≥ 11` via finite check for `n = 8, 9, 10`. -/
def feasibleSmall (n : ℕ) : Bool :=
  let V := n.choose 4
  let maxB := 4 * (n - 4)
  let trSum := 5 * n - 8
  let tot := (2 * n - 2) * (3 * n - 6)
  (List.range maxB).any fun b0' =>
    let b0 : ℕ := b0' + 1
    (List.range maxB).any fun c1' =>
      let c1 : ℕ := c1' + 1
      if b0 + c1 < trSum && b0 * (trSum - b0 - c1) < tot then
        let rem := tot - b0 * (trSum - b0 - c1)
        if rem % c1 == 0 then
          let c2 := rem / c1
          if 1 ≤ c2 && c2 ≤ maxB && b0 + c1 + c2 < trSum then
            let b1 := trSum - b0 - c1 - c2
            let num0 := c1 * c2
            let num1 := b0 * c2
            let num2 := b0 * b1
            c1 + b1 ≤ maxB &&
            (V * num0) % tot == 0 && (V * num1) % tot == 0 && (V * num2) % tot == 0 &&
            (4 * (V * num0 / tot)) % n == 0 &&
            (4 * (V * num1 / tot)) % n == 0 &&
            (4 * (V * num2 / tot)) % n == 0
          else false
        else false
      else false

lemma not_feasibleSmall_8_9_10 :
    feasibleSmall 8 = false ∧ feasibleSmall 9 = false ∧ feasibleSmall 10 = false := by
  decide

lemma charpoly_fin3_coeffs (M : Matrix (Fin 3) (Fin 3) ℤ) (h02 : M 0 2 = 0) (h20 : M 2 0 = 0)
    (r0 r2 r3 : ℤ)
    (hcp : M.charpoly =
      (Polynomial.X - Polynomial.C r0) *
      (Polynomial.X - Polynomial.C r2) *
      (Polynomial.X - Polynomial.C r3)) :
    M 0 0 + M 1 1 + M 2 2 = r0 + r2 + r3 ∧
    M 0 0 * M 1 1 - M 0 1 * M 1 0 + M 0 0 * M 2 2 + M 1 1 * M 2 2 - M 1 2 * M 2 1 =
      r0 * r2 + r0 * r3 + r2 * r3 ∧
    M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) - M 0 1 * (M 1 0 * M 2 2) = r0 * r2 * r3 := by
  have hev : ∀ x : ℤ,
      (x - M 0 0) * ((x - M 1 1) * (x - M 2 2) - M 1 2 * M 2 1) -
        M 0 1 * (M 1 0 * (x - M 2 2)) =
      (x - r0) * (x - r2) * (x - r3) := by
    intro x
    have h1 := congr_arg (Polynomial.eval x) hcp
    rw [Matrix.eval_charpoly] at h1
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
    rw [Matrix.det_fin_three] at h1
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, zero_sub, h02, h20] at h1
    linarith
  have h0 := hev 0
  have h1 := hev 1
  have hm1 := hev (-1)
  have h2 := hev 2
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma eleven_le_of_code {n : ℕ} {C : Finset (Vertex n)} {layer : Vertex n → Fin 3}
    {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hn : 8 ≤ n) (hP : IsDistancePartition C layer) (hQ : HasQuotient layer M)
    (hcp : M.charpoly =
      (Polynomial.X - Polynomial.C (theta n 0)) *
      (Polynomial.X - Polynomial.C (theta n 2)) *
      (Polynomial.X - Polynomial.C (theta n 3))) : 11 ≤ n := by
  classical
  -- Layer sizes and basic tridiagonal properties
  let L : Fin 3 → ℕ := fun i => (Finset.univ.filter fun x : Vertex n => layer x = i).card
  have hLpos : ∀ i : Fin 3, 0 < L i := fun i => by
    obtain ⟨x, hx⟩ := hP.1 i
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hMnn : ∀ i j : Fin 3, 0 ≤ M i j := fun i j => by
    obtain ⟨x, hx⟩ := hP.1 i
    have := hQ x j; rw [hx] at this; rw [this]; exact Nat.cast_nonneg _
  have hrow : ∀ i : Fin 3, M i 0 + M i 1 + M i 2 = (4 * (n - 4) : ℕ) := fun i => by
    obtain ⟨x, hx⟩ := hP.1 i
    have h0 := hQ x 0; have h1 := hQ x 1; have h2 := hQ x 2
    rw [hx] at h0 h1 h2
    have hsum : (Finset.univ.filter fun y : Vertex n => johnsonDist x y = 1 ∧ layer y = 0).card +
        (Finset.univ.filter fun y : Vertex n => johnsonDist x y = 1 ∧ layer y = 1).card +
        (Finset.univ.filter fun y : Vertex n => johnsonDist x y = 1 ∧ layer y = 2).card =
        (Finset.univ.filter fun y : Vertex n => johnsonDist x y = 1).card := by
      have hpart : ∀ j : Fin 3, (Finset.univ.filter fun y : Vertex n => johnsonDist x y = 1 ∧ layer y = j).card =
          ∑ y : Vertex n, if johnsonDist x y = 1 ∧ layer y = j then 1 else 0 := fun j => by
        rw [Finset.card_filter]
      rw [hpart 0, hpart 1, hpart 2, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have : layer y = 0 ∨ layer y = 1 ∨ layer y = 2 := by generalize layer y = ly; fin_cases ly <;> simp
      rcases this with hy | hy | hy <;> by_cases hd : johnsonDist x y = 1 <;> simp [hy, hd]
    rw [deg_vertex x] at hsum
    rw [h0, h1, h2]; exact_mod_cast hsum
  have hM02 : M 0 2 = 0 := by
    obtain ⟨x, hx⟩ := hP.1 0
    have h := hQ x 2; rw [hx] at h; rw [h]; norm_cast
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ ⟨hd, hy⟩
    obtain ⟨c, hc, hdc⟩ := (hP.2 x).1
    rw [hx] at hdc
    have hxc : x = c := johnsonDist_eq_zero.mp hdc
    have hle := (hP.2 y).2 c hc
    rw [hy, ← hxc, johnsonDist_symm y x, hd] at hle; omega
  have hM20 : M 2 0 = 0 := by
    obtain ⟨x, hx⟩ := hP.1 2
    have h := hQ x 0; rw [hx] at h; rw [h]; norm_cast
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ ⟨hd, hy⟩
    obtain ⟨c, hc, hdc⟩ := (hP.2 y).1
    rw [hy] at hdc
    have hyc : y = c := johnsonDist_eq_zero.mp hdc
    have hle := (hP.2 x).2 c hc
    rw [hx, ← hyc, hd] at hle; omega
  have hbal : ∀ i j : Fin 3, (L i : ℤ) * M i j = (L j : ℤ) * M j i := fun i j => by
    have h1 : (L i : ℤ) * M i j =
        ∑ x : Vertex n, if layer x = i then
          ((Finset.univ.filter fun y : Vertex n => johnsonDist x y = 1 ∧ layer y = j).card : ℤ) else 0 := by
      calc (L i : ℤ) * M i j = ∑ _x ∈ Finset.univ.filter (fun x : Vertex n => layer x = i), M i j := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ x : Vertex n, if layer x = i then M i j else 0 := by rw [Finset.sum_filter]
        _ = _ := Finset.sum_congr rfl (fun x _ => by
          by_cases h : layer x = i
          · rw [if_pos h, if_pos h, ← h, hQ x j]
          · simp [h])
    have h2 : (L j : ℤ) * M j i =
        ∑ y : Vertex n, if layer y = j then
          ((Finset.univ.filter fun x : Vertex n => johnsonDist y x = 1 ∧ layer x = i).card : ℤ) else 0 := by
      calc (L j : ℤ) * M j i = ∑ _y ∈ Finset.univ.filter (fun y : Vertex n => layer y = j), M j i := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ y : Vertex n, if layer y = j then M j i else 0 := by rw [Finset.sum_filter]
        _ = _ := Finset.sum_congr rfl (fun y _ => by
          by_cases h : layer y = j
          · rw [if_pos h, if_pos h, ← h, hQ y i]
          · simp [h])
    rw [h1, h2]
    have hexp : ∀ a b : Fin 3,
        (∑ x : Vertex n, if layer x = a then
          ((Finset.univ.filter fun y : Vertex n => johnsonDist x y = 1 ∧ layer y = b).card : ℤ) else 0) =
        ∑ x : Vertex n, ∑ y : Vertex n, if layer x = a ∧ johnsonDist x y = 1 ∧ layer y = b then (1 : ℤ) else 0 := by
      intro a b
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : layer x = a
      · rw [if_pos hx, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl (fun y _ => by simp [hx])
      · simp [hx]
    rw [hexp i j, hexp j i, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
    rw [johnsonDist_symm x y]
    have hiff : (layer x = i ∧ johnsonDist y x = 1 ∧ layer y = j) ↔
        (layer y = j ∧ johnsonDist y x = 1 ∧ layer x = i) := by tauto
    by_cases h : layer x = i ∧ johnsonDist y x = 1 ∧ layer y = j
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  have hM10 : 1 ≤ M 1 0 := by
    obtain ⟨x, hx⟩ := hP.1 1
    obtain ⟨c, hc, hdc⟩ := (hP.2 x).1
    rw [hx] at hdc
    have hlc : layer c = 0 := by
      have h0 := (hP.2 c).2 c hc
      rw [johnsonDist_self] at h0
      exact Fin.ext (by omega)
    have h := hQ x 0; rw [hx] at h; rw [h]
    have hpos : 0 < (Finset.univ.filter fun y : Vertex n => johnsonDist x y = 1 ∧ layer y = 0).card :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdc, hlc⟩⟩
    exact_mod_cast hpos
  have hM01 : 1 ≤ M 0 1 := by
    have hb := hbal 0 1
    have hL0 : (0 : ℤ) < L 0 := by exact_mod_cast hLpos 0
    have hL1 : (0 : ℤ) < L 1 := by exact_mod_cast hLpos 1
    nlinarith
  have hM21 : 1 ≤ M 2 1 := by
    obtain ⟨x, hx⟩ := hP.1 2
    obtain ⟨c, hc, hdc⟩ := (hP.2 x).1
    rw [hx] at hdc
    obtain ⟨z, hxz, hzc⟩ := exists_common_neighbor_of_dist_two hdc
    have hlz : layer z = 1 := by
      have hle1 : (layer z).val ≤ 1 := by
        have := (hP.2 z).2 c hc; rw [hzc] at this; exact this
      have hne0 : (layer z).val ≠ 0 := by
        intro hz0
        obtain ⟨c', hc', hzc'⟩ := (hP.2 z).1
        rw [hz0] at hzc'
        have hzeq : z = c' := johnsonDist_eq_zero.mp hzc'
        have hxle := (hP.2 x).2 c' hc'
        rw [hx, ← hzeq, hxz] at hxle; omega
      exact Fin.ext (by omega)
    have h := hQ x 1; rw [hx] at h; rw [h]
    have hpos : 0 < (Finset.univ.filter fun y : Vertex n => johnsonDist x y = 1 ∧ layer y = 1).card :=
      Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz, hlz⟩⟩
    exact_mod_cast hpos
  have hM12 : 1 ≤ M 1 2 := by
    have hb := hbal 1 2
    have hL1 : (0 : ℤ) < L 1 := by exact_mod_cast hLpos 1
    have hL2 : (0 : ℤ) < L 2 := by exact_mod_cast hLpos 2
    nlinarith
  -- If n < 11, then n ∈ {8, 9, 10}, so feasibleSmall n = true, contradicting not_feasibleSmall_8_9_10!
  by_contra hlt
  push Not at hlt
  have hsumL : L 0 + L 1 + L 2 = n.choose 4 := by
    have htot : L 0 + L 1 + L 2 = Fintype.card (Vertex n) := by
      have h1 : ∀ i : Fin 3, L i = ∑ x : Vertex n, if layer x = i then 1 else 0 := fun i => by
        dsimp only [L]; rw [Finset.card_filter]
      rw [h1 0, h1 1, h1 2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Fintype.card_eq_sum_ones]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      generalize layer x = lx; fin_cases lx <;> simp
    rw [htot, card_vertex]
  have hdivL : ∀ i : Fin 3, n ∣ 4 * L i := fun i => by
    have h0 : 0 < n := by omega
    have hbal_p := layer_point_balance hn hQ hcp ⟨0, h0⟩ i
    have hnat : n * (Finset.univ.filter fun x : Vertex n => layer x = i ∧ (⟨0, h0⟩ : Fin n) ∈ x.val).card = 4 * L i := by
      exact_mod_cast hbal_p
    exact ⟨_, hnat.symm⟩
  -- Extract natural parameters b0, c1, b1, c2
  set b0 : ℕ := (M 0 1).toNat
  set c1 : ℕ := (M 1 0).toNat
  set b1 : ℕ := (M 1 2).toNat
  set c2 : ℕ := (M 2 1).toNat
  have hb0_eq : (b0 : ℤ) = M 0 1 := Int.toNat_of_nonneg (hMnn 0 1)
  have hc1_eq : (c1 : ℤ) = M 1 0 := Int.toNat_of_nonneg (hMnn 1 0)
  have hb1_eq : (b1 : ℤ) = M 1 2 := Int.toNat_of_nonneg (hMnn 1 2)
  have hc2_eq : (c2 : ℤ) = M 2 1 := Int.toNat_of_nonneg (hMnn 2 1)
  have hmaxB : b0 ≤ 4 * (n - 4) ∧ c1 ≤ 4 * (n - 4) ∧ b1 ≤ 4 * (n - 4) ∧ c1 + b1 ≤ 4 * (n - 4) ∧ c2 ≤ 4 * (n - 4) := by
    have r0 := hrow 0; have r1 := hrow 1; have r2 := hrow 2
    have := hMnn 0 0; have := hMnn 1 1; have := hMnn 2 2
    omega
  have ⟨htr, hp, hdet⟩ := charpoly_fin3_coeffs M hM02 hM20 (theta n 0) (theta n 2) (theta n 3) hcp
  have hth0 : theta n 0 = (4 * (n - 4) : ℕ) := by
    unfold theta; rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hth2 : theta n 2 = 2 * (n : ℤ) - 14 := by unfold theta; push_cast; ring
  have hth3 : theta n 3 = (n : ℤ) - 10 := by unfold theta; push_cast; ring
  have hLrel :
      let num0 := c1 * c2
      let num1 := b0 * c2
      let num2 := b0 * b1
      let tot := num0 + num1 + num2
      n.choose 4 * num0 = tot * L 0 ∧ n.choose 4 * num1 = tot * L 1 ∧ n.choose 4 * num2 = tot * L 2 := by
    have hb01 : L 0 * b0 = L 1 * c1 := by
      have := hbal 0 1; rw [← hb0_eq, ← hc1_eq] at this; exact_mod_cast this
    have hb12 : L 1 * b1 = L 2 * c2 := by
      have := hbal 1 2; rw [← hb1_eq, ← hc2_eq] at this; exact_mod_cast this
    dsimp only
    have e0 : (L 0 + L 1 + L 2) * (c1 * c2) = (c1 * c2 + b0 * c2 + b0 * b1) * L 0 := by
      calc (L 0 + L 1 + L 2) * (c1 * c2)
          = L 0 * (c1 * c2) + (L 1 * c1) * c2 + (L 2 * c2) * c1 := by ring
        _ = L 0 * (c1 * c2) + (L 0 * b0) * c2 + (L 1 * b1) * c1 := by rw [← hb01, ← hb12]
        _ = L 0 * (c1 * c2) + L 0 * (b0 * c2) + (L 1 * c1) * b1 := by ring
        _ = L 0 * (c1 * c2) + L 0 * (b0 * c2) + (L 0 * b0) * b1 := by rw [← hb01]
        _ = (c1 * c2 + b0 * c2 + b0 * b1) * L 0 := by ring
    have e1 : (L 0 + L 1 + L 2) * (b0 * c2) = (c1 * c2 + b0 * c2 + b0 * b1) * L 1 := by
      calc (L 0 + L 1 + L 2) * (b0 * c2)
          = (L 0 * b0) * c2 + L 1 * (b0 * c2) + (L 2 * c2) * b0 := by ring
        _ = (L 1 * c1) * c2 + L 1 * (b0 * c2) + (L 1 * b1) * b0 := by rw [hb01, ← hb12]
        _ = (c1 * c2 + b0 * c2 + b0 * b1) * L 1 := by ring
    have e2 : (L 0 + L 1 + L 2) * (b0 * b1) = (c1 * c2 + b0 * c2 + b0 * b1) * L 2 := by
      calc (L 0 + L 1 + L 2) * (b0 * b1)
          = (L 0 * b0) * b1 + (L 1 * b1) * b0 + L 2 * (b0 * b1) := by ring
        _ = (L 1 * c1) * b1 + (L 2 * c2) * b0 + L 2 * (b0 * b1) := by rw [hb01, hb12]
        _ = (L 1 * b1) * c1 + L 2 * (b0 * c2) + L 2 * (b0 * b1) := by ring
        _ = (L 2 * c2) * c1 + L 2 * (b0 * c2) + L 2 * (b0 * b1) := by rw [hb12]
        _ = (c1 * c2 + b0 * c2 + b0 * b1) * L 2 := by ring
    rw [← hsumL]; exact ⟨e0, e1, e2⟩
  have htr_nat : b0 + c1 + b1 + c2 = 5 * n - 8 := by
    have r0 := hrow 0; have r1 := hrow 1; have r2 := hrow 2
    have hcast4 : ((4 * (n - 4) : ℕ) : ℤ) = 4 * (n : ℤ) - 16 := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hth0, hth2, hth3, hcast4] at htr
    rw [hcast4] at r0 r1 r2
    have htr_z : (b0 : ℤ) + c1 + b1 + c2 = 5 * (n : ℤ) - 8 := by
      linarith [r0, r1, r2, hM02, hM20, hb0_eq, hc1_eq, hb1_eq, hc2_eq, htr]
    omega
  have htot_eq : c1 * c2 + b0 * c2 + b0 * b1 = (2 * n - 2) * (3 * n - 6) := by
    have r0 := hrow 0; have r1 := hrow 1; have r2 := hrow 2
    rw [hth0, hth2, hth3] at htr hp
    have ha0 : M 0 0 = ((4 * (n - 4) : ℕ) : ℤ) - (b0 : ℤ) := by linarith [r0, hM02, hb0_eq]
    have ha1 : M 1 1 = ((4 * (n - 4) : ℕ) : ℤ) - (c1 : ℤ) - (b1 : ℤ) := by linarith [r1, hc1_eq, hb1_eq]
    have ha2 : M 2 2 = ((4 * (n - 4) : ℕ) : ℤ) - (c2 : ℤ) := by linarith [r2, hM20, hc2_eq]
    have htot_z : (c1 : ℤ) * c2 + b0 * c2 + b0 * b1 = (2 * (n : ℤ) - 2) * (3 * (n : ℤ) - 6) := by
      have hcast4 : ((4 * (n - 4) : ℕ) : ℤ) = 4 * (n : ℤ) - 16 := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
      rw [ha0, ha1, ha2, hcast4] at htr
      rw [ha0, ha1, ha2, ← hb0_eq, ← hc1_eq, ← hb1_eq, ← hc2_eq, hcast4] at hp
      linear_combination hp - 2 * (4 * (n : ℤ) - 16) * htr
    have h1 : ((2 * n - 2 : ℕ) : ℤ) = 2 * (n : ℤ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2 : ((3 * n - 6 : ℕ) : ℤ) = 3 * (n : ℤ) - 6 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    zify; rw [h1, h2]; exact htot_z
  have hfeas : feasibleSmall n = true := by
    unfold feasibleSmall
    simp only [List.any_eq_true, List.mem_range]
    refine ⟨b0 - 1, by omega, c1 - 1, by omega, ?_⟩
    have hb0p : b0 - 1 + 1 = b0 := by omega
    have hc1p : c1 - 1 + 1 = c1 := by omega
    simp only [hb0p, hc1p]
    have hc1_pos : 0 < c1 := by omega
    have hc2_pos : 0 < c2 := by omega
    have hb1_pos : 0 < b1 := by omega
    have hrem : (2 * n - 2) * (3 * n - 6) - b0 * (5 * n - 8 - b0 - c1) = c1 * c2 := by
      have hs : 5 * n - 8 - b0 - c1 = b1 + c2 := by omega
      have hd : b0 * (b1 + c2) = b0 * b1 + b0 * c2 := Nat.mul_add b0 b1 c2
      rw [hs, hd, ← htot_eq]; omega
    have hlt1 : b0 + c1 < 5 * n - 8 := by omega
    have hlt2 : b0 * (5 * n - 8 - b0 - c1) < (2 * n - 2) * (3 * n - 6) := by
      have hs : 5 * n - 8 - b0 - c1 = b1 + c2 := by omega
      have hd : b0 * (b1 + c2) = b0 * b1 + b0 * c2 := Nat.mul_add b0 b1 c2
      have hpos : 0 < c1 * c2 := Nat.mul_pos hc1_pos hc2_pos
      rw [hs, hd, ← htot_eq]; omega
    have hc1_cond : (decide (b0 + c1 < 5 * n - 8) && decide (b0 * (5 * n - 8 - b0 - c1) < (2 * n - 2) * (3 * n - 6))) = true := by
      simp [hlt1, hlt2]
    rw [if_pos hc1_cond, hrem]
    have hmod_c1 : (c1 * c2 % c1 == 0) = true := by simp [Nat.mul_mod_right]
    rw [if_pos hmod_c1, Nat.mul_div_cancel_left c2 hc1_pos]
    have hc2_cond : (decide (1 ≤ c2) && decide (c2 ≤ 4 * (n - 4)) && decide (b0 + c1 + c2 < 5 * n - 8)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hc2_pos, hmaxB.2.2.2.2⟩, by omega⟩
    rw [if_pos hc2_cond]
    have hb1_eq' : 5 * n - 8 - b0 - c1 - c2 = b1 := by omega
    rw [hb1_eq']
    have htot_pos : 0 < (2 * n - 2) * (3 * n - 6) := by
      rw [← htot_eq]; exact Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos hc1_pos hc2_pos) _) _
    have hq0 : n.choose 4 * (c1 * c2) / ((2 * n - 2) * (3 * n - 6)) = L 0 := by
      rw [← htot_eq, hLrel.1, Nat.mul_div_cancel_left _ (by rw [htot_eq]; exact htot_pos)]
    have hq1 : n.choose 4 * (b0 * c2) / ((2 * n - 2) * (3 * n - 6)) = L 1 := by
      rw [← htot_eq, hLrel.2.1, Nat.mul_div_cancel_left _ (by rw [htot_eq]; exact htot_pos)]
    have hq2 : n.choose 4 * (b0 * b1) / ((2 * n - 2) * (3 * n - 6)) = L 2 := by
      rw [← htot_eq, hLrel.2.2, Nat.mul_div_cancel_left _ (by rw [htot_eq]; exact htot_pos)]
    have hm0 : n.choose 4 * (c1 * c2) % ((2 * n - 2) * (3 * n - 6)) = 0 := by
      rw [← htot_eq, hLrel.1, Nat.mul_mod_right]
    have hm1 : n.choose 4 * (b0 * c2) % ((2 * n - 2) * (3 * n - 6)) = 0 := by
      rw [← htot_eq, hLrel.2.1, Nat.mul_mod_right]
    have hm2 : n.choose 4 * (b0 * b1) % ((2 * n - 2) * (3 * n - 6)) = 0 := by
      rw [← htot_eq, hLrel.2.2, Nat.mul_mod_right]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hq0, hq1, hq2, hm0, hm1, hm2]
    exact ⟨⟨⟨⟨⟨⟨hmaxB.2.2.2.1, trivial⟩, trivial⟩, trivial⟩, Nat.mod_eq_zero_of_dvd (hdivL 0)⟩,
      Nat.mod_eq_zero_of_dvd (hdivL 1)⟩, Nat.mod_eq_zero_of_dvd (hdivL 2)⟩
  have h8910 : n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases h8910 with rfl | rfl | rfl
  · exact absurd hfeas (by rw [not_feasibleSmall_8_9_10.1]; decide)
  · exact absurd hfeas (by rw [not_feasibleSmall_8_9_10.2.1]; decide)
  · exact absurd hfeas (by rw [not_feasibleSmall_8_9_10.2.2]; decide)

/-! ### Section 4: Harmonic pair-weight representation of θ₂-eigenfunctions -/

lemma exists_nonzero_eigenvector {M : Matrix (Fin 3) (Fin 3) ℤ} {lam : ℝ}
    (hroot : (M.charpoly.map (Int.castRingHom ℝ)).eval lam = 0) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ M.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.scalar (Fin 3) lam - M.map (Int.cast : ℤ → ℝ)
  have hdet : A.det = 0 := by
    have hcp : (M.map (Int.cast : ℤ → ℝ)).charpoly = M.charpoly.map (Int.castRingHom ℝ) := by
      simpa using (Matrix.charpoly_map M (Int.castRingHom ℝ))
    have hev : (M.map (Int.cast : ℤ → ℝ)).charpoly.eval lam = A.det := Matrix.eval_charpoly _ _
    rw [← hev, hcp, hroot]
  obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv0, ?_⟩
  ext i
  have hi := congr_fun hAv i
  simp only [A, Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, Matrix.scalar_apply,
    Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linarith

lemma U2_D2_eq_of_eig_theta2 {n : ℕ} (hn : 8 ≤ n) {f : Vertex n → ℝ}
    (hf : ∀ x : Vertex n, Aop f x = (2 * (n : ℝ) - 14) * f x) (x : Vertex n) :
    (1 / 2 : ℝ) * ∑ i ∈ x.val, ∑ j ∈ x.val,
      (if i = j then (0 : ℝ) else ∑ y : Vertex n, if i ∈ y.val ∧ j ∈ y.val then f y else 0) =
    (((n : ℝ) - 4) * ((n : ℝ) - 5) / 2) * f x := by
  classical
  have hsum : (∑ i ∈ x.val, ∑ j ∈ x.val,
      if i = j then (0 : ℝ) else ∑ y : Vertex n, if i ∈ y.val ∧ j ∈ y.val then f y else 0) =
      ∑ y : Vertex n, f y * (((x.val ∩ y.val).card : ℝ) * (((x.val ∩ y.val).card : ℝ) - 1)) := by
    have h1 : ∀ i ∈ x.val, ∀ j ∈ x.val,
        (if i = j then (0 : ℝ) else ∑ y : Vertex n, if i ∈ y.val ∧ j ∈ y.val then f y else 0) =
        ∑ y : Vertex n, if i ≠ j ∧ i ∈ y.val ∧ j ∈ y.val then f y else 0 := by
      intro i _ j _
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]
    calc _ = ∑ i ∈ x.val, ∑ j ∈ x.val, ∑ y : Vertex n, if i ≠ j ∧ i ∈ y.val ∧ j ∈ y.val then f y else 0 :=
            Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => h1 i hi j hj))
      _ = ∑ i ∈ x.val, ∑ y : Vertex n, ∑ j ∈ x.val, if i ≠ j ∧ i ∈ y.val ∧ j ∈ y.val then f y else 0 :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ y : Vertex n, ∑ i ∈ x.val, ∑ j ∈ x.val, if i ≠ j ∧ i ∈ y.val ∧ j ∈ y.val then f y else 0 :=
            Finset.sum_comm
      _ = ∑ y : Vertex n, f y * (((x.val ∩ y.val).card : ℝ) * (((x.val ∩ y.val).card : ℝ) - 1)) := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            have h2 : (∑ i ∈ x.val, ∑ j ∈ x.val, if i ≠ j ∧ i ∈ y.val ∧ j ∈ y.val then f y else 0) =
                f y * (∑ i ∈ x.val ∩ y.val, ∑ j ∈ x.val ∩ y.val, if i ≠ j then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
              calc _ = ∑ i ∈ x.val, if i ∈ y.val then
                      (∑ j ∈ x.val, if j ∈ y.val then (if i ≠ j then f y else 0) else 0) else 0 := by
                    refine Finset.sum_congr rfl (fun i _ => ?_)
                    by_cases hiy : i ∈ y.val
                    · rw [if_pos hiy]; refine Finset.sum_congr rfl (fun j _ => by by_cases hjy : j ∈ y.val <;> simp [hiy, hjy])
                    · simp [hiy]
                _ = ∑ i ∈ x.val ∩ y.val, ∑ j ∈ x.val ∩ y.val, if i ≠ j then f y else 0 := by
                    rw [← Finset.sum_filter]
                    have hfi : x.val.filter (· ∈ y.val) = x.val ∩ y.val := by ext c; simp
                    rw [hfi]
                    refine Finset.sum_congr rfl (fun i _ => ?_)
                    rw [← Finset.sum_filter, hfi]
                _ = _ := by
                    refine Finset.sum_congr rfl (fun i _ => ?_)
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
            rw [h2]; congr 1
            have h3 : ∀ i ∈ x.val ∩ y.val, (∑ j ∈ x.val ∩ y.val, if i ≠ j then (1 : ℝ) else 0) =
                ((x.val ∩ y.val).card : ℝ) - 1 := by
              intro i hi
              have hne : (∑ j ∈ x.val ∩ y.val, if i ≠ j then (1 : ℝ) else 0) =
                  ∑ _j ∈ (x.val ∩ y.val).erase i, (1 : ℝ) := by
                rw [← Finset.sum_filter]
                congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_erase, ne_comm]; tauto
              rw [hne, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hi]
              have hpos : 1 ≤ (x.val ∩ y.val).card := Finset.card_pos.mpr ⟨i, hi⟩
              rw [Nat.cast_sub hpos, Nat.cast_one]
            calc ∑ i ∈ x.val ∩ y.val, ∑ j ∈ x.val ∩ y.val, (if i ≠ j then (1 : ℝ) else 0)
                = ∑ _i ∈ x.val ∩ y.val, (((x.val ∩ y.val).card : ℝ) - 1) := Finset.sum_congr rfl h3
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hsplit : ∀ y : Vertex n,
      f y * (((x.val ∩ y.val).card : ℝ) * (((x.val ∩ y.val).card : ℝ) - 1)) =
      (if y = x then 12 * f y else 0) +
      (if johnsonDist x y = 1 then 6 * f y else 0) +
      (if johnsonDist x y = 2 then 2 * f y else 0) := by
    intro y
    have hle : (x.val ∩ y.val).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_left).trans x.property.le
    interval_cases hc : (x.val ∩ y.val).card
    · have h1 : johnsonDist x y ≠ 1 := by unfold johnsonDist; omega
      have h2 : johnsonDist x y ≠ 2 := by unfold johnsonDist; omega
      have hx : y ≠ x := fun h => by subst y; simp [x.property] at hc
      simp [h1, h2, hx]
    · have h1 : johnsonDist x y ≠ 1 := by unfold johnsonDist; omega
      have h2 : johnsonDist x y ≠ 2 := by unfold johnsonDist; omega
      have hx : y ≠ x := fun h => by subst y; simp [x.property] at hc
      simp [h1, h2, hx]
    · have h1 : johnsonDist x y ≠ 1 := by unfold johnsonDist; omega
      have h2 : johnsonDist x y = 2 := by unfold johnsonDist; omega
      have hx : y ≠ x := fun h => by subst y; simp [x.property] at hc
      simp [h1, h2, hx]; ring
    · have h1 : johnsonDist x y = 1 := by unfold johnsonDist; omega
      have h2 : johnsonDist x y ≠ 2 := by unfold johnsonDist; omega
      have hx : y ≠ x := fun h => by subst y; simp [x.property] at hc
      simp [h1, h2, hx]; ring
    · have h0 : johnsonDist x y = 0 := by unfold johnsonDist; omega
      have h1 : johnsonDist x y ≠ 1 := by omega
      have h2 : johnsonDist x y ≠ 2 := by omega
      have hx : y = x := (johnsonDist_eq_zero.mp h0).symm
      rw [if_pos hx, if_neg h1, if_neg h2]; norm_num; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have s0 : (∑ y : Vertex n, if y = x then 12 * f y else 0) = 12 * f x := by simp
  have s1 : (∑ y : Vertex n, if johnsonDist x y = 1 then 6 * f y else 0) = 6 * Aop f x := by
    unfold Aop; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)
  have s2 : (∑ y : Vertex n, if johnsonDist x y = 2 then 2 * f y else 0) =
      2 * ∑ y : Vertex n, if johnsonDist x y = 2 then f y else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)
  rw [s0, s1, s2]
  have hsq := Aop_sq_eq hn f x
  have hA2 : Aop (Aop f) x = (2 * (n : ℝ) - 14) ^ 2 * f x := by
    have : Aop (Aop f) x = Aop (fun y => (2 * (n : ℝ) - 14) * f y) x := by
      change ∑ y : Vertex n, (if johnsonDist x y = 1 then Aop f y else 0) = _
      refine Finset.sum_congr rfl (fun y _ => by rw [hf y])
    rw [this, Aop_smul, hf x]; ring
  rw [hA2, hf x] at hsq
  have hS2 : (∑ y : Vertex n, if johnsonDist x y = 2 then f y else 0) =
      ((2 * (n : ℝ) - 14) ^ 2 - 4 * ((n : ℝ) - 4) - ((n : ℝ) - 2) * (2 * (n : ℝ) - 14)) / 4 * f x := by
    linarith
  rw [hS2, hf x]; ring

/-! ### Section 5: Ordered-sum identities for harmonic matrix W -/

lemma sum_four_distinct_eq_24_vertex {n : ℕ} (F : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hperm : ∀ (x : Vertex n) (a b c d : Fin n),
      ({a, b, c, d} : Finset (Fin n)) = x.val → F a b c d = F a b c d)
    (g : Vertex n → ℝ)
    (hg : ∀ x : Vertex n,
      24 * g x = ∑ i ∈ x.val, ∑ j ∈ x.val, ∑ k ∈ x.val, ∑ l ∈ x.val,
        if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then F i j k l else 0) :
    24 * (∑ x : Vertex n, g x) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then F i j k l else 0 := by
  classical
  rw [Finset.mul_sum]
  simp_rw [hg]
  have hswap : ∀ x : Vertex n,
      (∑ i ∈ x.val, ∑ j ∈ x.val, ∑ k ∈ x.val, ∑ l ∈ x.val,
        if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then F i j k l else 0) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if ({i, j, k, l} : Finset (Fin n)) = x.val ∧
          (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) then F i j k l else 0 := by
    intro x
    have hsub : ∀ i j k l : Fin n,
        (i ∈ x.val ∧ j ∈ x.val ∧ k ∈ x.val ∧ l ∈ x.val ∧
          (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l)) ↔
        (({i, j, k, l} : Finset (Fin n)) = x.val ∧
          (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l)) := by
      intro i j k l
      constructor
      · rintro ⟨hi, hj, hk, hl, hdist⟩
        refine ⟨?_, hdist⟩
        have hsub' : ({i, j, k, l} : Finset (Fin n)) ⊆ x.val := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> assumption
        have hc4 : ({i, j, k, l} : Finset (Fin n)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.1, hdist.2.2.1]),
            Finset.card_insert_of_notMem (by simp [hdist.2.2.2.1, hdist.2.2.2.2.1]),
            Finset.card_insert_of_notMem (by simp [hdist.2.2.2.2.2]), Finset.card_singleton]
        exact Finset.eq_of_subset_of_card_le hsub' (by rw [x.property, hc4])
      · rintro ⟨heq, hdist⟩
        refine ⟨?_, ?_, ?_, ?_, hdist⟩ <;> rw [← heq] <;> simp
    trans ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if i ∈ x.val ∧ j ∈ x.val ∧ k ∈ x.val ∧ l ∈ x.val ∧
          (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) then F i j k l else 0
    · have hfu : Finset.univ.filter (· ∈ x.val) = x.val := by ext u; simp
      have hclean : ∀ (s : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P] (h : Fin n → ℝ),
          (∑ u ∈ s, if P u then h u else 0) = ∑ u ∈ s.filter P, h u := fun s P _ h =>
        (Finset.sum_filter P h).symm
      calc _ = ∑ i ∈ Finset.univ, if i ∈ x.val then
              ∑ j ∈ Finset.univ, if j ∈ x.val then
              ∑ k ∈ Finset.univ, if k ∈ x.val then
              ∑ l ∈ Finset.univ, if l ∈ x.val then
                (if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then F i j k l else 0) else 0 else 0 else 0 else 0 := by
              simp_rw [hclean, hfu]
        _ = _ := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              by_cases hi : i ∈ x.val
              · rw [if_pos hi]; refine Finset.sum_congr rfl (fun j _ => ?_)
                by_cases hj : j ∈ x.val
                · rw [if_pos hj]; refine Finset.sum_congr rfl (fun k _ => ?_)
                  by_cases hk : k ∈ x.val
                  · rw [if_pos hk]; refine Finset.sum_congr rfl (fun l _ => ?_)
                    by_cases hl : l ∈ x.val <;> simp [hi, hj, hk, hl]
                  · simp [hk]
                · simp [hj]
              · simp [hi]
    · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by
          by_cases h : i ∈ x.val ∧ j ∈ x.val ∧ k ∈ x.val ∧ l ∈ x.val ∧
            (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l)
          · rw [if_pos h, if_pos ((hsub i j k l).mp h)]
          · rw [if_neg h, if_neg (fun h' => h ((hsub i j k l).mpr h'))]))))
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases hdist : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
  · have hc4 : ({i, j, k, l} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.1, hdist.2.2.1]),
        Finset.card_insert_of_notMem (by simp [hdist.2.2.2.1, hdist.2.2.2.2.1]),
        Finset.card_insert_of_notMem (by simp [hdist.2.2.2.2.2]), Finset.card_singleton]
    have huniq : (∑ x : Vertex n, if ({i, j, k, l} : Finset (Fin n)) = x.val ∧
        (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) then F i j k l else 0) = F i j k l := by
      rw [Finset.sum_eq_single ⟨{i, j, k, l}, hc4⟩]
      · simp [hdist]
      · intro x _ hne; rw [if_neg]; rintro ⟨heq, _⟩; exact hne (Subtype.ext heq.symm)
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [huniq, if_pos hdist]
  · simp [hdist]

lemma sum_three_distinct_eq_6_triple {n : ℕ} (F : Fin n → Fin n → Fin n → ℝ)
    (g : Triple n → ℝ)
    (hg : ∀ T : Triple n,
      6 * g T = ∑ i ∈ T.val, ∑ j ∈ T.val, ∑ k ∈ T.val,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then F i j k else 0) :
    6 * (∑ T : Triple n, g T) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then F i j k else 0 := by
  classical
  rw [Finset.mul_sum]; simp_rw [hg]
  have hswap : ∀ T : Triple n,
      (∑ i ∈ T.val, ∑ j ∈ T.val, ∑ k ∈ T.val, if i ≠ j ∧ i ≠ k ∧ j ≠ k then F i j k else 0) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if ({i, j, k} : Finset (Fin n)) = T.val ∧ (i ≠ j ∧ i ≠ k ∧ j ≠ k) then F i j k else 0 := by
    intro T
    have hsub : ∀ i j k : Fin n,
        (i ∈ T.val ∧ j ∈ T.val ∧ k ∈ T.val ∧ (i ≠ j ∧ i ≠ k ∧ j ≠ k)) ↔
        (({i, j, k} : Finset (Fin n)) = T.val ∧ (i ≠ j ∧ i ≠ k ∧ j ≠ k)) := by
      intro i j k; constructor
      · rintro ⟨hi, hj, hk, hdist⟩
        refine ⟨?_, hdist⟩
        have hsub' : ({i, j, k} : Finset (Fin n)) ⊆ T.val := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        have hc3 : ({i, j, k} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.1]),
            Finset.card_insert_of_notMem (by simp [hdist.2.2]), Finset.card_singleton]
        exact Finset.eq_of_subset_of_card_le hsub' (by rw [T.property, hc3])
      · rintro ⟨heq, hdist⟩; refine ⟨?_, ?_, ?_, hdist⟩ <;> rw [← heq] <;> simp
    trans ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i ∈ T.val ∧ j ∈ T.val ∧ k ∈ T.val ∧ (i ≠ j ∧ i ≠ k ∧ j ≠ k) then F i j k else 0
    · have hfu : Finset.univ.filter (· ∈ T.val) = T.val := by ext u; simp
      have hclean : ∀ (s : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P] (h : Fin n → ℝ),
          (∑ u ∈ s, if P u then h u else 0) = ∑ u ∈ s.filter P, h u := fun s P _ h =>
        (Finset.sum_filter P h).symm
      calc _ = ∑ i ∈ Finset.univ, if i ∈ T.val then
              ∑ j ∈ Finset.univ, if j ∈ T.val then
              ∑ k ∈ Finset.univ, if k ∈ T.val then
                (if i ≠ j ∧ i ≠ k ∧ j ≠ k then F i j k else 0) else 0 else 0 else 0 := by
              simp_rw [hclean, hfu]
        _ = _ := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              by_cases hi : i ∈ T.val
              · rw [if_pos hi]; refine Finset.sum_congr rfl (fun j _ => ?_)
                by_cases hj : j ∈ T.val
                · rw [if_pos hj]; refine Finset.sum_congr rfl (fun k _ => ?_)
                  by_cases hk : k ∈ T.val <;> simp [hi, hj, hk]
                · simp [hj]
              · simp [hi]
    · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => by
          by_cases h : i ∈ T.val ∧ j ∈ T.val ∧ k ∈ T.val ∧ (i ≠ j ∧ i ≠ k ∧ j ≠ k)
          · rw [if_pos h, if_pos ((hsub i j k).mp h)]
          · rw [if_neg h, if_neg (fun h' => h ((hsub i j k).mpr h'))])))
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hdist : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · have hc3 : ({i, j, k} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.1]),
        Finset.card_insert_of_notMem (by simp [hdist.2.2]), Finset.card_singleton]
    have huniq : (∑ T : Triple n, if ({i, j, k} : Finset (Fin n)) = T.val ∧
        (i ≠ j ∧ i ≠ k ∧ j ≠ k) then F i j k else 0) = F i j k := by
      rw [Finset.sum_eq_single ⟨{i, j, k}, hc3⟩]
      · simp [hdist]
      · intro T _ hne; rw [if_neg]; rintro ⟨heq, _⟩; exact hne (Subtype.ext heq.symm)
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [huniq, if_pos hdist]
  · simp [hdist]

lemma sum_three_distinct_through_point {n : ℕ} (u : Fin n) (F : Fin n → Fin n → Fin n → ℝ)
    (g : Vertex n → ℝ)
    (hg : ∀ x : Vertex n, u ∈ x.val →
      6 * g x = ∑ j ∈ x.val.erase u, ∑ k ∈ x.val.erase u, ∑ l ∈ x.val.erase u,
        if j ≠ k ∧ j ≠ l ∧ k ≠ l then F j k l else 0) :
    6 * (∑ x : Vertex n, if u ∈ x.val then g x else 0) =
      ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if j ≠ u ∧ k ≠ u ∧ l ≠ u ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then F j k l else 0 := by
  classical
  rw [Finset.mul_sum]
  have hswap : ∀ x : Vertex n,
      (if u ∈ x.val then 6 * g x else 0) =
      ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if ({u, j, k, l} : Finset (Fin n)) = x.val ∧
          (j ≠ u ∧ k ≠ u ∧ l ≠ u ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) then F j k l else 0 := by
    intro x
    by_cases hux : u ∈ x.val
    · rw [if_pos hux, hg x hux]
      have hsub : ∀ j k l : Fin n,
          (j ∈ x.val.erase u ∧ k ∈ x.val.erase u ∧ l ∈ x.val.erase u ∧ (j ≠ k ∧ j ≠ l ∧ k ≠ l)) ↔
          (({u, j, k, l} : Finset (Fin n)) = x.val ∧
            (j ≠ u ∧ k ≠ u ∧ l ≠ u ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l)) := by
        intro j k l; constructor
        · rintro ⟨hj, hk, hl, hdist⟩
          rw [Finset.mem_erase] at hj hk hl
          refine ⟨?_, hj.1, hk.1, hl.1, hdist⟩
          have hsub' : ({u, j, k, l} : Finset (Fin n)) ⊆ x.val := by
            intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl | rfl; exact hux; exact hj.2; exact hk.2; exact hl.2
          have hc4 : ({u, j, k, l} : Finset (Fin n)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hj.1.symm, hk.1.symm, hl.1.symm]),
              Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.1]),
              Finset.card_insert_of_notMem (by simp [hdist.2.2]), Finset.card_singleton]
          exact Finset.eq_of_subset_of_card_le hsub' (by rw [x.property, hc4])
        · rintro ⟨heq, hju, hku, hlu, hdist⟩
          refine ⟨?_, ?_, ?_, hdist⟩ <;> rw [Finset.mem_erase, ← heq] <;> simp [hju, hku, hlu]
      trans ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          if j ∈ x.val.erase u ∧ k ∈ x.val.erase u ∧ l ∈ x.val.erase u ∧ (j ≠ k ∧ j ≠ l ∧ k ≠ l)
          then F j k l else 0
      · have hfu : Finset.univ.filter (· ∈ x.val.erase u) = x.val.erase u := by ext a; simp
        have hclean : ∀ (s : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P] (h : Fin n → ℝ),
            (∑ a ∈ s, if P a then h a else 0) = ∑ a ∈ s.filter P, h a := fun s P _ h =>
          (Finset.sum_filter P h).symm
        calc _ = ∑ j ∈ Finset.univ, if j ∈ x.val.erase u then
                ∑ k ∈ Finset.univ, if k ∈ x.val.erase u then
                ∑ l ∈ Finset.univ, if l ∈ x.val.erase u then
                  (if j ≠ k ∧ j ≠ l ∧ k ≠ l then F j k l else 0) else 0 else 0 else 0 := by
                simp_rw [hclean, hfu]
          _ = _ := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                by_cases hj : j ∈ x.val.erase u
                · rw [if_pos hj]; refine Finset.sum_congr rfl (fun k _ => ?_)
                  by_cases hk : k ∈ x.val.erase u
                  · rw [if_pos hk]; refine Finset.sum_congr rfl (fun l _ => ?_)
                    by_cases hl : l ∈ x.val.erase u <;> simp [hj, hk, hl]
                  · simp [hk]
                · simp [hj]
      · refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
          Finset.sum_congr rfl (fun l _ => by
            by_cases h : j ∈ x.val.erase u ∧ k ∈ x.val.erase u ∧ l ∈ x.val.erase u ∧ (j ≠ k ∧ j ≠ l ∧ k ≠ l)
            · rw [if_pos h, if_pos ((hsub j k l).mp h)]
            · rw [if_neg h, if_neg (fun h' => h ((hsub j k l).mpr h'))])))
    · rw [if_neg hux]
      symm
      refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun l _ => ?_)))
      rw [if_neg]; rintro ⟨heq, _⟩; exact hux (heq ▸ by simp)
  have hmul : ∀ x : Vertex n, 6 * (if u ∈ x.val then g x else 0) = if u ∈ x.val then 6 * g x else 0 :=
    fun x => by split_ifs <;> ring
  simp_rw [hmul, hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases hdist : j ≠ u ∧ k ≠ u ∧ l ≠ u ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
  · have hc4 : ({u, j, k, l} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hdist.1.symm, hdist.2.1.symm, hdist.2.2.1.symm]),
        Finset.card_insert_of_notMem (by simp [hdist.2.2.2.1, hdist.2.2.2.2.1]),
        Finset.card_insert_of_notMem (by simp [hdist.2.2.2.2.2]), Finset.card_singleton]
    have huniq : (∑ x : Vertex n, if ({u, j, k, l} : Finset (Fin n)) = x.val ∧
        (j ≠ u ∧ k ≠ u ∧ l ≠ u ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) then F j k l else 0) = F j k l := by
      rw [Finset.sum_eq_single ⟨{u, j, k, l}, hc4⟩]
      · simp [hdist]
      · intro x _ hne; rw [if_neg]; rintro ⟨heq, _⟩; exact hne (Subtype.ext heq.symm)
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [huniq, if_pos hdist]
  · simp [hdist]

/-- Exact formula for `6 * ∑_{x ∋ u} f(x)^2` when `f(x) = (1/2) ∑_{i,j ∈ x} W i j`. -/
lemma through_point_sq_sum {n : ℕ} (hn : 4 ≤ n) (W : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0)
    (hrow : ∀ i, ∑ j : Fin n, W i j = 0) (u : Fin n) :
    let f : Vertex n → ℝ := fun x => (1 / 2 : ℝ) * ∑ i ∈ x.val, ∑ j ∈ x.val, W i j
    let R : Fin n → ℝ := fun i => ∑ j : Fin n, (W i j) ^ 2
    let T0 : ℝ := ∑ i : Fin n, R i
    6 * (∑ x : Vertex n, if u ∈ x.val then (f x) ^ 2 else 0) =
      3 * ((n : ℝ) - 5) * ((n : ℝ) - 8) * R u + 3 * ((n : ℝ) - 5) * T0 := by
  classical
  intro f R T0
  have hf_val : ∀ x : Vertex n, u ∈ x.val →
      6 * (f x) ^ 2 = ∑ j ∈ x.val.erase u, ∑ k ∈ x.val.erase u, ∑ l ∈ x.val.erase u,
        if j ≠ k ∧ j ≠ l ∧ k ≠ l then (W u j + W u k + W u l + W j k + W j l + W k l) ^ 2 else 0 := by
    intro x hux
    have hc3 : (x.val.erase u).card = 3 := by rw [Finset.card_erase_of_mem hux, x.property]
    obtain ⟨a, b, c, hab, hac, hbc, heq⟩ := Finset.card_eq_three.mp hc3
    have hxu : x.val = {u, a, b, c} := by
      rw [← Finset.insert_erase hux, heq]
    have hau : a ≠ u := fun h => by
      have : a ∈ x.val.erase u := heq ▸ by simp
      exact (Finset.mem_erase.mp this).1 h
    have hbu : b ≠ u := fun h => by
      have : b ∈ x.val.erase u := heq ▸ by simp
      exact (Finset.mem_erase.mp this).1 h
    have hcu : c ≠ u := fun h => by
      have : c ∈ x.val.erase u := heq ▸ by simp
      exact (Finset.mem_erase.mp this).1 h
    have hfx : f x = W u a + W u b + W u c + W a b + W a c + W b c := by
      dsimp only [f]; rw [hxu]
      simp only [Finset.sum_insert (show u ∉ ({a, b, c} : Finset (Fin n)) by simp [hau.symm, hbu.symm, hcu.symm]),
        Finset.sum_insert (show a ∉ ({b, c} : Finset (Fin n)) by simp [hab, hac]),
        Finset.sum_insert (show b ∉ ({c} : Finset (Fin n)) by simp [hbc]),
        Finset.sum_singleton, hdiag, hsym a u, hsym b u, hsym c u, hsym b a, hsym c a, hsym c b]
      ring
    rw [hfx, heq]
    simp only [Finset.sum_insert (show a ∉ ({b, c} : Finset (Fin n)) by simp [hab, hac]),
      Finset.sum_insert (show b ∉ ({c} : Finset (Fin n)) by simp [hbc]),
      Finset.sum_singleton, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte,
      hab, hac, hbc, hab.symm, hac.symm, hbc.symm, not_false_eq_true, and_self,
      hsym b a, hsym c a, hsym c b]
    ring
  rw [sum_three_distinct_through_point u
    (fun j k l => (W u j + W u k + W u l + W j k + W j l + W k l) ^ 2) (fun x => (f x) ^ 2) hf_val]
  -- Simplify ordered distinct sums over (j, k, l) distinct and ≠ u
  have hrow_ne : ∀ a : Fin n, ∑ b : Fin n, (if b ≠ a then W a b else 0) = 0 := fun a => by
    trans ∑ b : Fin n, W a b
    · refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases h : b = a
      · subst h; simp [hdiag]
      · simp [h]
    · exact hrow a
  have hsum_pair_W : ∀ a b : Fin n, a ≠ b →
      ∑ k : Fin n, (if k ≠ a ∧ k ≠ b then W a k else 0) = -W a b := fun a b hab => by
    have := hrow a
    have hsp : (∑ k : Fin n, W a k) = W a a + W a b + ∑ k : Fin n, (if k ≠ a ∧ k ≠ b then W a k else 0) := by
      have h1 : ∀ k : Fin n, W a k = (if k = a then W a k else 0) + (if k = b then W a k else 0) +
          (if k ≠ a ∧ k ≠ b then W a k else 0) := fun k => by
        by_cases hka : k = a
        · subst hka; simp [hab]
        · by_cases hkb : k = b
          · subst hkb; simp [hka]
          · simp [hka, hkb]
      calc ∑ k : Fin n, W a k = ∑ k : Fin n, ((if k = a then W a k else 0) + (if k = b then W a k else 0) +
            (if k ≠ a ∧ k ≠ b then W a k else 0)) := Finset.sum_congr rfl (fun k _ => h1 k)
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hdiag] at hsp; linarith
  have hcard_ne2 : ∀ a b : Fin n, a ≠ b → (∑ k : Fin n, if k ≠ a ∧ k ≠ b then (1 : ℝ) else 0) = (n : ℝ) - 2 := by
    intro a b hab
    have h1 : (∑ k : Fin n, if k ≠ a ∧ k ≠ b then (1 : ℝ) else 0) =
        ((Finset.univ.erase a |>.erase b).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext k; simp [Finset.mem_erase, and_comm]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num; ring
  have hcard_ne3 : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      (∑ l : Fin n, if l ≠ a ∧ l ≠ b ∧ l ≠ c then (1 : ℝ) else 0) = (n : ℝ) - 3 := by
    intro a b c hab hac hbc
    have h1 : (∑ l : Fin n, if l ≠ a ∧ l ≠ b ∧ l ≠ c then (1 : ℝ) else 0) =
        (((Finset.univ.erase a).erase b).erase c |>.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext l; simp [Finset.mem_erase, and_assoc, and_left_comm, and_comm]
    rw [h1,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num; ring
  have hsum_ne3_W : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      ∑ l : Fin n, (if l ≠ a ∧ l ≠ b ∧ l ≠ c then W a l else 0) = -W a b - W a c := by
    intro a b c hab hac hbc
    have := hrow a
    have hsp : (∑ l : Fin n, W a l) = W a a + W a b + W a c +
        ∑ l : Fin n, (if l ≠ a ∧ l ≠ b ∧ l ≠ c then W a l else 0) := by
      have h1 : ∀ l : Fin n, W a l = (if l = a then W a l else 0) + (if l = b then W a l else 0) +
          (if l = c then W a l else 0) + (if l ≠ a ∧ l ≠ b ∧ l ≠ c then W a l else 0) := fun l => by
        by_cases hla : l = a
        · subst hla; simp [hab, hac]
        · by_cases hlb : l = b
          · subst hlb; simp [hla, hbc]
          · by_cases hlc : l = c
            · subst hlc; simp [hla, hlb]
            · simp [hla, hlb, hlc]
      calc ∑ l : Fin n, W a l = ∑ l : Fin n, ((if l = a then W a l else 0) + (if l = b then W a l else 0) +
            (if l = c then W a l else 0) + (if l ≠ a ∧ l ≠ b ∧ l ≠ c then W a l else 0)) :=
            Finset.sum_congr rfl (fun l _ => h1 l)
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hdiag] at hsp; linarith
  -- Define shorthand for the 6 distinct-triple sums
  let P (j k l : Fin n) : Prop := j ≠ u ∧ k ≠ u ∧ l ≠ u ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
  have hsym_jkl : ∀ (F : Fin n → Fin n → Fin n → ℝ),
      (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if P j k l then F j k l else 0) =
      ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if P j k l then F k j l else 0 := fun F => by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun l _ => by
        have hp : P j k l ↔ P k j l := by simp only [P, ne_comm]; tauto
        by_cases h : P j k l
        · rw [if_pos h, if_pos (hp.mp h)]
        · rw [if_neg h, if_neg (fun h' => h (hp.mpr h'))])))
  have hsym_kl : ∀ (F : Fin n → Fin n → Fin n → ℝ),
      (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if P j k l then F j k l else 0) =
      ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if P j k l then F j l k else 0 := fun F => by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => by
      have hp : P j k l ↔ P j l k := by simp only [P, ne_comm]; tauto
      by_cases h : P j k l
      · rw [if_pos h, if_pos (hp.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hp.mpr h'))]))
  -- 6 canonical basic sums
  have hB1 : (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if P j k l then (W u j) ^ 2 else 0) =
      ((n : ℝ) - 2) * ((n : ℝ) - 3) * R u := by
    calc _ = ∑ j : Fin n, if j ≠ u then (W u j) ^ 2 *
            (∑ k : Fin n, if k ≠ u ∧ k ≠ j then
              (∑ l : Fin n, if l ≠ u ∧ l ≠ j ∧ l ≠ k then (1 : ℝ) else 0) else 0) else 0 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            by_cases hju : j ≠ u
            · rw [if_pos hju, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              by_cases hku : k ≠ u ∧ k ≠ j
              · rw [if_pos hku, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun l _ => by
                  have : P j k l ↔ l ≠ u ∧ l ≠ j ∧ l ≠ k := by simp only [P, hju, hku.1, hku.2.symm]; tauto
                  by_cases hl : P j k l
                  · rw [if_pos hl, if_pos (this.mp hl)]; ring
                  · rw [if_neg hl, if_neg (fun h => hl (this.mpr h))]; ring)
              · rw [if_neg hku, mul_zero]
                refine Finset.sum_eq_zero (fun l _ => by
                  rw [if_neg]; intro hp; exact hku ⟨hp.2.1, hp.2.2.2.1.symm⟩)
            · rw [if_neg hju]
              refine Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun l _ => by
                rw [if_neg]; intro hp; exact hju hp.1))
      _ = ∑ j : Fin n, if j ≠ u then (W u j) ^ 2 * (((n : ℝ) - 2) * ((n : ℝ) - 3)) else 0 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            by_cases hju : j ≠ u
            · rw [if_pos hju, if_pos hju]; congr 1
              calc ∑ k : Fin n, (if k ≠ u ∧ k ≠ j then ∑ l : Fin n, (if l ≠ u ∧ l ≠ j ∧ l ≠ k then (1 : ℝ) else 0) else 0)
                  = ∑ k : Fin n, if k ≠ u ∧ k ≠ j then ((n : ℝ) - 3) else 0 := by
                      refine Finset.sum_congr rfl (fun k _ => ?_)
                      by_cases hk : k ≠ u ∧ k ≠ j
                      · rw [if_pos hk, if_pos hk, hcard_ne3 u j k hju.symm hk.1.symm hk.2.symm]
                      · simp [hk]
                _ = ((n : ℝ) - 3) * ∑ k : Fin n, if k ≠ u ∧ k ≠ j then (1 : ℝ) else 0 := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by split_ifs <;> ring)
                _ = ((n : ℝ) - 2) * ((n : ℝ) - 3) := by rw [hcard_ne2 u j hju.symm]; ring
            · simp [hju]
      _ = ((n : ℝ) - 2) * ((n : ℝ) - 3) * R u := by
            dsimp only [R]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by by_cases h : j = u <;> simp [h, hdiag]; ring)
  have hB2 : (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if P j k l then W u j * W u k else 0) =
      -((n : ℝ) - 3) * R u := by
    calc _ = ∑ j : Fin n, if j ≠ u then W u j *
            (∑ k : Fin n, if k ≠ u ∧ k ≠ j then W u k *
              (∑ l : Fin n, if l ≠ u ∧ l ≠ j ∧ l ≠ k then (1 : ℝ) else 0) else 0) else 0 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            by_cases hju : j ≠ u
            · rw [if_pos hju, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              by_cases hk : k ≠ u ∧ k ≠ j
              · rw [if_pos hk, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun l _ => by
                  have : P j k l ↔ l ≠ u ∧ l ≠ j ∧ l ≠ k := by simp only [P, hju, hk.1, hk.2.symm]; tauto
                  by_cases hl : P j k l
                  · rw [if_pos hl, if_pos (this.mp hl)]; ring
                  · rw [if_neg hl, if_neg (fun h => hl (this.mpr h))]; ring)
              · rw [if_neg hk, mul_zero]
                refine Finset.sum_eq_zero (fun l _ => by rw [if_neg]; intro hp; exact hk ⟨hp.2.1, hp.2.2.2.1.symm⟩)
            · rw [if_neg hju]
              refine Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun l _ => by rw [if_neg]; intro hp; exact hju hp.1))
      _ = ∑ j : Fin n, if j ≠ u then W u j * (((n : ℝ) - 3) * (-W u j)) else 0 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            by_cases hju : j ≠ u
            · rw [if_pos hju, if_pos hju]; congr 1
              calc ∑ k : Fin n, (if k ≠ u ∧ k ≠ j then W u k *
                      ∑ l : Fin n, (if l ≠ u ∧ l ≠ j ∧ l ≠ k then (1 : ℝ) else 0) else 0)
                  = ∑ k : Fin n, if k ≠ u ∧ k ≠ j then W u k * ((n : ℝ) - 3) else 0 := by
                      refine Finset.sum_congr rfl (fun k _ => ?_)
                      by_cases hk : k ≠ u ∧ k ≠ j
                      · rw [if_pos hk, if_pos hk, hcard_ne3 u j k hju.symm hk.1.symm hk.2.symm]
                      · simp [hk]
                _ = ((n : ℝ) - 3) * ∑ k : Fin n, if k ≠ u ∧ k ≠ j then W u k else 0 := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by split_ifs <;> ring)
                _ = ((n : ℝ) - 3) * (-W u j) := by rw [hsum_pair_W u j hju.symm]
            · simp [hju]
      _ = -((n : ℝ) - 3) * R u := by
            dsimp only [R]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by by_cases h : j = u <;> simp [h, hdiag]; ring)
  have hB3 : (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if P j k l then W u j * W j k else 0) =
      -((n : ℝ) - 3) * R u := by
    calc _ = ∑ j : Fin n, if j ≠ u then W u j *
            (∑ k : Fin n, if k ≠ u ∧ k ≠ j then W j k *
              (∑ l : Fin n, if l ≠ u ∧ l ≠ j ∧ l ≠ k then (1 : ℝ) else 0) else 0) else 0 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            by_cases hju : j ≠ u
            · rw [if_pos hju, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              by_cases hk : k ≠ u ∧ k ≠ j
              · rw [if_pos hk, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun l _ => by
                  have : P j k l ↔ l ≠ u ∧ l ≠ j ∧ l ≠ k := by simp only [P, hju, hk.1, hk.2.symm]; tauto
                  by_cases hl : P j k l
                  · rw [if_pos hl, if_pos (this.mp hl)]; ring
                  · rw [if_neg hl, if_neg (fun h => hl (this.mpr h))]; ring)
              · rw [if_neg hk, mul_zero]
                refine Finset.sum_eq_zero (fun l _ => by rw [if_neg]; intro hp; exact hk ⟨hp.2.1, hp.2.2.2.1.symm⟩)
            · rw [if_neg hju]
              refine Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun l _ => by rw [if_neg]; intro hp; exact hju hp.1))
      _ = ∑ j : Fin n, if j ≠ u then W u j * (((n : ℝ) - 3) * (-W j u)) else 0 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            by_cases hju : j ≠ u
            · rw [if_pos hju, if_pos hju]; congr 1
              calc ∑ k : Fin n, (if k ≠ u ∧ k ≠ j then W j k *
                      ∑ l : Fin n, (if l ≠ u ∧ l ≠ j ∧ l ≠ k then (1 : ℝ) else 0) else 0)
                  = ∑ k : Fin n, if k ≠ j ∧ k ≠ u then W j k * ((n : ℝ) - 3) else 0 := by
                      refine Finset.sum_congr rfl (fun k _ => ?_)
                      by_cases hk : k ≠ u ∧ k ≠ j
                      · rw [if_pos hk, if_pos ⟨hk.2, hk.1⟩, hcard_ne3 u j k hju.symm hk.1.symm hk.2.symm]
                      · rw [if_neg hk, if_neg (fun h => hk ⟨h.2, h.1⟩)]
                _ = ((n : ℝ) - 3) * ∑ k : Fin n, if k ≠ j ∧ k ≠ u then W j k else 0 := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by split_ifs <;> ring)
                _ = ((n : ℝ) - 3) * (-W j u) := by rw [hsum_pair_W j u hju]
            · simp [hju]
      _ = -((n : ℝ) - 3) * R u := by
            dsimp only [R]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by by_cases h : j = u <;> simp [h, hdiag, hsym j u]; ring)
  have hB4 : (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if P j k l then W u j * W k l else 0) = 2 * R u := by
    calc _ = ∑ j : Fin n, if j ≠ u then W u j *
            (∑ k : Fin n, if k ≠ u ∧ k ≠ j then
              (∑ l : Fin n, if l ≠ k ∧ l ≠ u ∧ l ≠ j then W k l else 0) else 0) else 0 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            by_cases hju : j ≠ u
            · rw [if_pos hju, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              by_cases hk : k ≠ u ∧ k ≠ j
              · rw [if_pos hk, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun l _ => by
                  have : P j k l ↔ l ≠ k ∧ l ≠ u ∧ l ≠ j := by simp only [P, hju, hk.1, hk.2.symm]; tauto
                  by_cases hl : P j k l
                  · rw [if_pos hl, if_pos (this.mp hl)]
                  · rw [if_neg hl, if_neg (fun h => hl (this.mpr h)), mul_zero])
              · rw [if_neg hk, mul_zero]
                refine Finset.sum_eq_zero (fun l _ => by rw [if_neg]; intro hp; exact hk ⟨hp.2.1, hp.2.2.2.1.symm⟩)
            · rw [if_neg hju]
              refine Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun l _ => by rw [if_neg]; intro hp; exact hju hp.1))
      _ = ∑ j : Fin n, if j ≠ u then W u j * (2 * W u j) else 0 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            by_cases hju : j ≠ u
            · rw [if_pos hju, if_pos hju]; congr 1
              calc ∑ k : Fin n, (if k ≠ u ∧ k ≠ j then
                      ∑ l : Fin n, (if l ≠ k ∧ l ≠ u ∧ l ≠ j then W k l else 0) else 0)
                  = ∑ k : Fin n, if k ≠ u ∧ k ≠ j then (-W u k - W j k) else 0 := by
                      refine Finset.sum_congr rfl (fun k _ => ?_)
                      by_cases hk : k ≠ u ∧ k ≠ j
                      · rw [if_pos hk, if_pos hk, hsum_ne3_W k u j hk.1 hk.2 hju.symm, hsym k u, hsym k j]
                      · simp [hk]
                _ = -(∑ k : Fin n, if k ≠ u ∧ k ≠ j then W u k else 0) -
                    (∑ k : Fin n, if k ≠ j ∧ k ≠ u then W j k else 0) := by
                      have hsplit : ∀ k : Fin n, (if k ≠ u ∧ k ≠ j then (-W u k - W j k) else 0) =
                          -(if k ≠ u ∧ k ≠ j then W u k else 0) - (if k ≠ j ∧ k ≠ u then W j k else 0) := fun k => by
                        by_cases hk : k ≠ u ∧ k ≠ j
                        · rw [if_pos hk, if_pos hk, if_pos ⟨hk.2, hk.1⟩]
                        · rw [if_neg hk, if_neg hk, if_neg (fun h => hk ⟨h.2, h.1⟩)]; ring
                      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
                _ = 2 * W u j := by
                      rw [hsum_pair_W u j hju.symm, hsum_pair_W j u hju, hsym j u]; ring
            · simp [hju]
      _ = 2 * R u := by
            dsimp only [R]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by by_cases h : j = u <;> simp [h, hdiag]; ring)
  have hB5 : (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if P j k l then (W j k) ^ 2 else 0) =
      ((n : ℝ) - 3) * (T0 - 2 * R u) := by
    calc _ = ∑ j : Fin n, if j ≠ u then ∑ k : Fin n, if k ≠ u ∧ k ≠ j then
            (W j k) ^ 2 * ((n : ℝ) - 3) else 0 else 0 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            by_cases hju : j ≠ u
            · rw [if_pos hju]; refine Finset.sum_congr rfl (fun k _ => ?_)
              by_cases hk : k ≠ u ∧ k ≠ j
              · rw [if_pos hk, ← hcard_ne3 u j k hju.symm hk.1.symm hk.2.symm, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun l _ => by
                  have : P j k l ↔ l ≠ u ∧ l ≠ j ∧ l ≠ k := by simp only [P, hju, hk.1, hk.2.symm]; tauto
                  by_cases hl : P j k l
                  · rw [if_pos hl, if_pos (this.mp hl)]; ring
                  · rw [if_neg hl, if_neg (fun h => hl (this.mpr h))]; ring)
              · rw [if_neg hk]; refine Finset.sum_eq_zero (fun l _ => by rw [if_neg]; intro hp; exact hk ⟨hp.2.1, hp.2.2.2.1.symm⟩)
            · rw [if_neg hju]; refine Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun l _ => by rw [if_neg]; intro hp; exact hju hp.1))
      _ = ((n : ℝ) - 3) * ∑ j : Fin n, ∑ k : Fin n, if j ≠ u ∧ k ≠ u then (W j k) ^ 2 else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.mul_sum]
            by_cases hju : j ≠ u
            · rw [if_pos hju]; refine Finset.sum_congr rfl (fun k _ => ?_)
              by_cases hku : k ≠ u
              · by_cases hkj : k = j
                · subst hkj; simp [hju, hdiag]
                · simp [hju, hku, hkj]; ring
              · simp [hju, hku]
            · rw [if_neg hju]; symm; exact Finset.sum_eq_zero (fun k _ => by simp [hju])
      _ = ((n : ℝ) - 3) * (T0 - 2 * R u) := by
            congr 1
            have hT0 : T0 = (∑ j : Fin n, ∑ k : Fin n, if j ≠ u ∧ k ≠ u then (W j k) ^ 2 else 0) + 2 * R u := by
              dsimp only [T0, R]
              have h1 : ∀ j k : Fin n, (W j k) ^ 2 = (if j ≠ u ∧ k ≠ u then (W j k) ^ 2 else 0) +
                  (if j = u then (W u k) ^ 2 else 0) + (if k = u then (W j u) ^ 2 else 0) := fun j k => by
                by_cases hju : j = u
                · subst j; by_cases hku : k = u; { subst k; simp [hdiag] }; { simp [hku] }
                · by_cases hku : k = u <;> simp [hju, hku]
              calc ∑ j : Fin n, ∑ k : Fin n, (W j k) ^ 2
                  = ∑ j : Fin n, ∑ k : Fin n, ((if j ≠ u ∧ k ≠ u then (W j k) ^ 2 else 0) +
                      (if j = u then (W u k) ^ 2 else 0) + (if k = u then (W j u) ^ 2 else 0)) :=
                      Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => h1 j k))
                _ = (∑ j : Fin n, ∑ k : Fin n, if j ≠ u ∧ k ≠ u then (W j k) ^ 2 else 0) +
                    (∑ k : Fin n, (W u k) ^ 2) + (∑ j : Fin n, (W j u) ^ 2) := by
                      simp only [Finset.sum_add_distrib]
                      congr 1
                      · congr 1; rw [Finset.sum_comm]; simp
                      · simp
                _ = _ := by
                      have hsymR : ∑ j : Fin n, (W j u) ^ 2 = ∑ k : Fin n, (W u k) ^ 2 :=
                        Finset.sum_congr rfl (fun j _ => by rw [hsym j u])
                      rw [hsymR]; ring
            linarith
  have hB6 : (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if P j k l then W j k * W j l else 0) =
      -T0 + 3 * R u := by
    calc _ = ∑ j : Fin n, if j ≠ u then ∑ k : Fin n, if k ≠ u ∧ k ≠ j then
            W j k * (∑ l : Fin n, if l ≠ j ∧ l ≠ u ∧ l ≠ k then W j l else 0) else 0 else 0 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            by_cases hju : j ≠ u
            · rw [if_pos hju]; refine Finset.sum_congr rfl (fun k _ => ?_)
              by_cases hk : k ≠ u ∧ k ≠ j
              · rw [if_pos hk, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun l _ => by
                  have : P j k l ↔ l ≠ j ∧ l ≠ u ∧ l ≠ k := by simp only [P, hju, hk.1, hk.2.symm]; tauto
                  by_cases hl : P j k l
                  · rw [if_pos hl, if_pos (this.mp hl)]
                  · rw [if_neg hl, if_neg (fun h => hl (this.mpr h)), mul_zero])
              · rw [if_neg hk]; refine Finset.sum_eq_zero (fun l _ => by rw [if_neg]; intro hp; exact hk ⟨hp.2.1, hp.2.2.2.1.symm⟩)
            · rw [if_neg hju]; refine Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun l _ => by rw [if_neg]; intro hp; exact hju hp.1))
      _ = ∑ j : Fin n, if j ≠ u then ∑ k : Fin n, if k ≠ j ∧ k ≠ u then W j k * (-W j u - W j k) else 0 else 0 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            by_cases hju : j ≠ u
            · rw [if_pos hju, if_pos hju]; refine Finset.sum_congr rfl (fun k _ => ?_)
              by_cases hk : k ≠ u ∧ k ≠ j
              · rw [if_pos hk, if_pos ⟨hk.2, hk.1⟩, hsum_ne3_W j u k hju hk.2.symm hk.1.symm]
              · rw [if_neg hk, if_neg (fun h => hk ⟨h.2, h.1⟩)]
            · simp [hju]
      _ = ∑ j : Fin n, if j ≠ u then (W j u) ^ 2 - (R j - (W j u) ^ 2) else 0 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            by_cases hju : j ≠ u
            · rw [if_pos hju, if_pos hju]
              have hsp : ∀ k : Fin n, (if k ≠ j ∧ k ≠ u then W j k * (-W j u - W j k) else 0) =
                  -W j u * (if k ≠ j ∧ k ≠ u then W j k else 0) - (if k ≠ j ∧ k ≠ u then (W j k) ^ 2 else 0) := fun k => by
                split_ifs <;> ring
              simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_pair_W j u hju]
              have hRj : (∑ k : Fin n, if k ≠ j ∧ k ≠ u then (W j k) ^ 2 else 0) = R j - (W j u) ^ 2 := by
                dsimp only [R]
                have h1 : ∀ k : Fin n, (W j k) ^ 2 = (if k ≠ j ∧ k ≠ u then (W j k) ^ 2 else 0) +
                    (if k = u then (W j u) ^ 2 else 0) := fun k => by
                  by_cases hkj : k = j
                  · subst hkj; simp [hju, hdiag]
                  · by_cases hku : k = u <;> simp [hkj, hku]
                have h2 : ∑ k : Fin n, (W j k) ^ 2 =
                    (∑ k : Fin n, if k ≠ j ∧ k ≠ u then (W j k) ^ 2 else 0) + (W j u) ^ 2 := by
                  calc ∑ k : Fin n, (W j k) ^ 2
                      = ∑ k : Fin n, ((if k ≠ j ∧ k ≠ u then (W j k) ^ 2 else 0) +
                          (if k = u then (W j u) ^ 2 else 0)) := Finset.sum_congr rfl (fun k _ => h1 k)
                    _ = _ := by rw [Finset.sum_add_distrib]; simp
                linarith
              rw [hRj]; ring
            · simp [hju]
      _ = -T0 + 3 * R u := by
            have hT0 : ∑ j : Fin n, (if j ≠ u then R j else 0) = T0 - R u := by
              dsimp only [T0]
              have h1 : ∀ j : Fin n, R j = (if j ≠ u then R j else 0) + (if j = u then R u else 0) := fun j => by
                by_cases h : j = u <;> simp [h]
              have h2 : ∑ j : Fin n, R j = (∑ j : Fin n, if j ≠ u then R j else 0) + R u := by
                calc ∑ j : Fin n, R j = ∑ j : Fin n, ((if j ≠ u then R j else 0) + (if j = u then R u else 0)) :=
                      Finset.sum_congr rfl (fun j _ => h1 j)
                  _ = _ := by rw [Finset.sum_add_distrib]; simp
              linarith
            have hRu : ∑ j : Fin n, (if j ≠ u then (W j u) ^ 2 else 0) = R u := by
              dsimp only [R]; refine Finset.sum_congr rfl (fun j _ => by by_cases h : j = u <;> simp [h, hdiag, hsym j u])
            have hsp : ∀ j : Fin n, (if j ≠ u then (W j u) ^ 2 - (R j - (W j u) ^ 2) else 0) =
                2 * (if j ≠ u then (W j u) ^ 2 else 0) - (if j ≠ u then R j else 0) := fun j => by
              split_ifs <;> ring
            simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum, hRu, hT0]; ring
  -- Expand `(W u j + W u k + W u l + W j k + W j l + W k l) ^ 2` by symmetry of (j, k, l)
  have hexp : ∀ j k l : Fin n,
      (W u j + W u k + W u l + W j k + W j l + W k l) ^ 2 =
      ((W u j) ^ 2 + (W u k) ^ 2 + (W u l) ^ 2) +
      2 * (W u j * W u k + W u j * W u l + W u k * W u l) +
      2 * (W u j * W j k + W u j * W j l + W u k * W k j + W u k * W k l + W u l * W l j + W u l * W l k) +
      2 * (W u j * W k l + W u k * W j l + W u l * W j k) +
      ((W j k) ^ 2 + (W j l) ^ 2 + (W k l) ^ 2) +
      2 * (W j k * W j l + W k j * W k l + W l j * W l k) := fun j k l => by
    rw [hsym k j, hsym l j, hsym l k]; ring
  -- Helper for permuting (j, k, l)
  have hS : ∀ (F : Fin n → Fin n → Fin n → ℝ),
      (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if P j k l then F j k l else 0) =
      ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if P j k l then F j k l else 0 := fun _ => rfl
  let S3 (F : Fin n → Fin n → Fin n → ℝ) : ℝ :=
    ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if P j k l then F j k l else 0
  have hS_add : ∀ F G, S3 (fun j k l => F j k l + G j k l) = S3 F + S3 G := fun F G => by
    dsimp only [S3]
    simp_rw [show ∀ j k l, (if P j k l then F j k l + G j k l else 0) =
      (if P j k l then F j k l else 0) + (if P j k l then G j k l else 0) from fun j k l => by split_ifs <;> ring,
      Finset.sum_add_distrib]
  have hS_mul : ∀ (c : ℝ) F, S3 (fun j k l => c * F j k l) = c * S3 F := fun c F => by
    dsimp only [S3]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by split_ifs <;> ring)))
  have hp12 : ∀ F, S3 (fun j k l => F k j l) = S3 F := fun F => (hsym_jkl F).symm
  have hp23 : ∀ F, S3 (fun j k l => F j l k) = S3 F := fun F => (hsym_kl F).symm
  have hp13 : ∀ F, S3 (fun j k l => F l k j) = S3 F := fun F => by
    calc S3 (fun j k l => F l k j) = S3 (fun j k l => F l j k) := hp12 (fun j k l => F l j k)
      _ = S3 (fun j k l => F k j l) := hp23 (fun j k l => F k j l)
      _ = S3 F := hp12 F
  change S3 (fun j k l => (W u j + W u k + W u l + W j k + W j l + W k l) ^ 2) = _
  have hEq : S3 (fun j k l => (W u j + W u k + W u l + W j k + W j l + W k l) ^ 2) =
      3 * S3 (fun j k l => (W u j) ^ 2) +
      6 * S3 (fun j k l => W u j * W u k) +
      12 * S3 (fun j k l => W u j * W j k) +
      6 * S3 (fun j k l => W u j * W k l) +
      3 * S3 (fun j k l => (W j k) ^ 2) +
      6 * S3 (fun j k l => W j k * W j l) := by
    have hcongr : ∀ F G, (∀ j k l, F j k l = G j k l) → S3 F = S3 G := fun F G h => by
      dsimp only [S3]; exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
        Finset.sum_congr rfl (fun l _ => by rw [h j k l])))
    rw [hcongr _ _ hexp]
    repeat (first | rw [hS_add] | rw [hS_mul])
    have e1 : S3 (fun j k l => (W u k) ^ 2) = S3 (fun j k l => (W u j) ^ 2) := hp12 (fun j k l => (W u j) ^ 2)
    have e2 : S3 (fun j k l => (W u l) ^ 2) = S3 (fun j k l => (W u j) ^ 2) := hp13 (fun j k l => (W u j) ^ 2)
    have e3 : S3 (fun j k l => W u j * W u l) = S3 (fun j k l => W u j * W u k) := hp23 (fun j k l => W u j * W u k)
    have e4 : S3 (fun j k l => W u k * W u l) = S3 (fun j k l => W u j * W u k) := by
      calc S3 (fun j k l => W u k * W u l) = S3 (fun j k l => W u j * W u l) := hp12 (fun j k l => W u j * W u l)
        _ = S3 (fun j k l => W u j * W u k) := e3
    have e5 : S3 (fun j k l => W u j * W j l) = S3 (fun j k l => W u j * W j k) := hp23 (fun j k l => W u j * W j k)
    have e6 : S3 (fun j k l => W u k * W k j) = S3 (fun j k l => W u j * W j k) := hp12 (fun j k l => W u j * W j k)
    have e7 : S3 (fun j k l => W u k * W k l) = S3 (fun j k l => W u j * W j k) := by
      calc S3 (fun j k l => W u k * W k l) = S3 (fun j k l => W u j * W j l) := hp12 (fun j k l => W u j * W j l)
        _ = S3 (fun j k l => W u j * W j k) := e5
    have e8 : S3 (fun j k l => W u l * W l j) = S3 (fun j k l => W u j * W j k) := by
      calc S3 (fun j k l => W u l * W l j) = S3 (fun j k l => W u k * W k j) := hp23 (fun j k l => W u k * W k j)
        _ = S3 (fun j k l => W u j * W j k) := e6
    have e9 : S3 (fun j k l => W u l * W l k) = S3 (fun j k l => W u j * W j k) := hp13 (fun j k l => W u j * W j k)
    have e10 : S3 (fun j k l => W u k * W j l) = S3 (fun j k l => W u j * W k l) := hp12 (fun j k l => W u j * W k l)
    have e11 : S3 (fun j k l => W u l * W j k) = S3 (fun j k l => W u j * W k l) := by
      calc S3 (fun j k l => W u l * W j k) = S3 (fun j k l => W u j * W l k) := hp13 (fun j k l => W u j * W l k)
        _ = S3 (fun j k l => W u j * W k l) := hcongr _ _ (fun j k l => by rw [hsym l k])
    have e12 : S3 (fun j k l => (W j l) ^ 2) = S3 (fun j k l => (W j k) ^ 2) := hp23 (fun j k l => (W j k) ^ 2)
    have e13 : S3 (fun j k l => (W k l) ^ 2) = S3 (fun j k l => (W j k) ^ 2) := by
      calc S3 (fun j k l => (W k l) ^ 2) = S3 (fun j k l => (W j l) ^ 2) := hp12 (fun j k l => (W j l) ^ 2)
        _ = S3 (fun j k l => (W j k) ^ 2) := e12
    have e14 : S3 (fun j k l => W k j * W k l) = S3 (fun j k l => W j k * W j l) := hp12 (fun j k l => W j k * W j l)
    have e15 : S3 (fun j k l => W l j * W l k) = S3 (fun j k l => W j k * W j l) := by
      calc S3 (fun j k l => W l j * W l k) = S3 (fun j k l => W j l * W j k) := hp13 (fun j k l => W j l * W j k)
        _ = S3 (fun j k l => W j k * W j l) := hcongr _ _ (fun j k l => mul_comm _ _)
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]; ring
  rw [hEq]
  dsimp only [S3]
  rw [hB1, hB2, hB3, hB4, hB5, hB6]; ring

set_option maxHeartbeats 800000 in
/-- Quartic identity `4 ‖H‖^2 - ‖D3 H‖^2 = T0^2 / 2 - 5 * T1 + ∑_{i ≠ j} ((W^2)_{ij} - 2 W_{ij}^2)^2`. -/
lemma quartic_identity {n : ℕ} (hn : 4 ≤ n) (W : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0)
    (hrow : ∀ i, ∑ j : Fin n, W i j = 0) :
    let H : Vertex n → ℝ := fun x =>
      (1 / 8 : ℝ) * ∑ i ∈ x.val, ∑ j ∈ x.val, ∑ k ∈ x.val, ∑ l ∈ x.val,
        if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then W i j * W k l else 0
    let R : Fin n → ℝ := fun i => ∑ j : Fin n, (W i j) ^ 2
    let W2 : Fin n → Fin n → ℝ := fun i j => ∑ t : Fin n, W i t * W t j
    4 * (∑ x : Vertex n, (H x) ^ 2) - ∑ T : Triple n, (D3 H T) ^ 2 =
      (∑ i : Fin n, R i) ^ 2 / 2 - 5 * (∑ i : Fin n, (R i) ^ 2) +
        ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (W2 i j - 2 * (W i j) ^ 2) ^ 2 else 0 := by
  classical
  intro H R W2
  let T0 : ℝ := ∑ i : Fin n, R i
  let T1 : ℝ := ∑ i : Fin n, (R i) ^ 2
  let T2 : ℝ := ∑ i : Fin n, ∑ j : Fin n, (W i j) ^ 4
  let SW2 : ℝ := ∑ i : Fin n, ∑ j : Fin n, (W2 i j) ^ 2
  let SW2w : ℝ := ∑ i : Fin n, ∑ j : Fin n, W2 i j * (W i j) ^ 2
  -- Step 1: 8 * ∑ x, (H x)^2 = T0^2 + 2 * (SW2 - T1) - 6 * T1 + 4 * T2
  have hH_val : ∀ x : Vertex n,
      24 * (H x) ^ 2 = ∑ i ∈ x.val, ∑ j ∈ x.val, ∑ k ∈ x.val, ∑ l ∈ x.val,
        if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
          (W i j * W k l + W i k * W j l + W i l * W j k) ^ 2 else 0 := by
    intro x
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, heq⟩ := Finset.card_eq_four.mp x.property
    have hHx : H x = W a b * W c d + W a c * W b d + W a d * W b c := by
      dsimp only [H]; rw [heq]
      simp only [Finset.sum_insert (show a ∉ ({b, c, d} : Finset (Fin n)) by simp [hab, hac, had]),
        Finset.sum_insert (show b ∉ ({c, d} : Finset (Fin n)) by simp [hbc, hbd]),
        Finset.sum_insert (show c ∉ ({d} : Finset (Fin n)) by simp [hcd]),
        Finset.sum_singleton, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte,
        hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm,
        not_false_eq_true, and_self, hsym b a, hsym c a, hsym d a, hsym c b, hsym d b, hsym d c]
      ring
    rw [hHx, heq]
    simp only [Finset.sum_insert (show a ∉ ({b, c, d} : Finset (Fin n)) by simp [hab, hac, had]),
      Finset.sum_insert (show b ∉ ({c, d} : Finset (Fin n)) by simp [hbc, hbd]),
      Finset.sum_insert (show c ∉ ({d} : Finset (Fin n)) by simp [hcd]),
      Finset.sum_singleton, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte,
      hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm,
      not_false_eq_true, and_self, hsym b a, hsym c a, hsym d a, hsym c b, hsym d b, hsym d c]
    ring
  have h24H : 24 * ∑ x : Vertex n, (H x) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
          (W i j * W k l + W i k * W j l + W i l * W j k) ^ 2 else 0 :=
    sum_four_distinct_eq_24_vertex _ (fun _ _ _ _ _ _ => rfl) (fun x => (H x) ^ 2) hH_val
  let Q (i j k l : Fin n) : Prop := i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
  let S4 (F : Fin n → Fin n → Fin n → Fin n → ℝ) : ℝ :=
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if Q i j k l then F i j k l else 0
  have hS4_add : ∀ F G, S4 (fun i j k l => F i j k l + G i j k l) = S4 F + S4 G := fun F G => by
    dsimp only [S4]
    simp_rw [show ∀ i j k l, (if Q i j k l then F i j k l + G i j k l else 0) =
      (if Q i j k l then F i j k l else 0) + (if Q i j k l then G i j k l else 0) from fun _ _ _ _ => by split_ifs <;> ring,
      Finset.sum_add_distrib]
  have hS4_mul : ∀ (c : ℝ) F, S4 (fun i j k l => c * F i j k l) = c * S4 F := fun c F => by
    dsimp only [S4]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
      Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by split_ifs <;> ring))))
  have hS4_23 : ∀ F, S4 (fun i j k l => F i k j l) = S4 F := fun F => by
    dsimp only [S4]; refine Finset.sum_congr rfl (fun i _ => ?_); rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => by
      have hp : Q i j k l ↔ Q i k j l := by simp only [Q, ne_comm]; tauto
      by_cases h : Q i j k l
      · rw [if_pos h, if_pos (hp.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hp.mpr h'))])))
  have hS4_34 : ∀ F, S4 (fun i j k l => F i j l k) = S4 F := fun F => by
    dsimp only [S4]; refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => by
      have hp : Q i j k l ↔ Q i j l k := by simp only [Q, ne_comm]; tauto
      by_cases h : Q i j k l
      · rw [if_pos h, if_pos (hp.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hp.mpr h'))]))
  have hS4_24 : ∀ F, S4 (fun i j k l => F i l k j) = S4 F := fun F => by
    calc S4 (fun i j k l => F i l k j) = S4 (fun i j k l => F i l j k) := hS4_23 (fun i j k l => F i l j k)
      _ = S4 (fun i j k l => F i k j l) := hS4_34 (fun i j k l => F i k j l)
      _ = S4 F := hS4_23 F
  have h24H_sym : 24 * ∑ x : Vertex n, (H x) ^ 2 =
      3 * S4 (fun i j k l => (W i j) ^ 2 * (W k l) ^ 2) +
      6 * S4 (fun i j k l => W i j * W j k * W k l * W l i) := by
    rw [h24H]; change S4 (fun i j k l => (W i j * W k l + W i k * W j l + W i l * W j k) ^ 2) = _
    have hcongr : ∀ F G, (∀ i j k l, F i j k l = G i j k l) → S4 F = S4 G := fun F G h => by
      dsimp only [S4]; exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by rw [h i j k l]))))
    have hex : ∀ i j k l, (W i j * W k l + W i k * W j l + W i l * W j k) ^ 2 =
        (W i j) ^ 2 * (W k l) ^ 2 + (W i k) ^ 2 * (W j l) ^ 2 + (W i l) ^ 2 * (W j k) ^ 2 +
        2 * (W i j * W k l * W i k * W j l) +
        2 * (W i j * W k l * W i l * W j k) +
        2 * (W i k * W j l * W i l * W j k) := fun _ _ _ _ => by ring
    rw [hcongr _ _ hex]
    repeat rw [hS4_add]
    repeat rw [hS4_mul]
    have a2 : S4 (fun i j k l => (W i k) ^ 2 * (W j l) ^ 2) = S4 (fun i j k l => (W i j) ^ 2 * (W k l) ^ 2) :=
      hS4_23 (fun i j k l => (W i j) ^ 2 * (W k l) ^ 2)
    have a3 : S4 (fun i j k l => (W i l) ^ 2 * (W j k) ^ 2) = S4 (fun i j k l => (W i j) ^ 2 * (W k l) ^ 2) := by
      calc S4 (fun i j k l => (W i l) ^ 2 * (W j k) ^ 2)
          = S4 (fun i j k l => (W i j) ^ 2 * (W l k) ^ 2) := hS4_24 (fun i j k l => (W i j) ^ 2 * (W l k) ^ 2)
        _ = S4 (fun i j k l => (W i j) ^ 2 * (W k l) ^ 2) := hcongr _ _ (fun i j k l => by rw [hsym l k])
    have b1 : S4 (fun i j k l => W i j * W k l * W i k * W j l) =
        S4 (fun i j k l => W i j * W j k * W k l * W l i) := by
      calc S4 (fun i j k l => W i j * W k l * W i k * W j l)
          = S4 (fun i j k l => W i j * W l k * W i l * W j k) := hS4_34 (fun i j k l => W i j * W l k * W i l * W j k)
        _ = S4 (fun i j k l => W i j * W j k * W k l * W l i) := hcongr _ _ (fun i j k l => by rw [hsym l k, hsym i l]; ring)
    have b2 : S4 (fun i j k l => W i j * W k l * W i l * W j k) =
        S4 (fun i j k l => W i j * W j k * W k l * W l i) :=
      hcongr _ _ (fun i j k l => by rw [hsym i l]; ring)
    have b3 : S4 (fun i j k l => W i k * W j l * W i l * W j k) =
        S4 (fun i j k l => W i j * W j k * W k l * W l i) := by
      calc S4 (fun i j k l => W i k * W j l * W i l * W j k)
          = S4 (fun i j k l => W i j * W k l * W i l * W k j) := hS4_23 (fun i j k l => W i j * W k l * W i l * W k j)
        _ = S4 (fun i j k l => W i j * W j k * W k l * W l i) := hcongr _ _ (fun i j k l => by rw [hsym k j, hsym i l]; ring)
    rw [a2, a3, b1, b2, b3]; ring
  -- Evaluate ord_a = T0^2 - 4*T1 + 2*T2 and ord_b = SW2 - 2*T1 + T2
  have hord_a : S4 (fun i j k l => (W i j) ^ 2 * (W k l) ^ 2) = T0 ^ 2 - 4 * T1 + 2 * T2 := by
    have hT02 : T0 ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (W i j) ^ 2 * (W k l) ^ 2 := by
      dsimp only [T0, R]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => Finset.mul_sum _ _ _)
    have hpt : ∀ i j k l : Fin n,
        (W i j) ^ 2 * (W k l) ^ 2 =
        (if Q i j k l then (W i j) ^ 2 * (W k l) ^ 2 else 0) +
        (if i = k then (W i j) ^ 2 * (W i l) ^ 2 else 0) +
        (if i = l then (W i j) ^ 2 * (W k i) ^ 2 else 0) +
        (if j = k then (W i j) ^ 2 * (W j l) ^ 2 else 0) +
        (if j = l then (W i j) ^ 2 * (W k j) ^ 2 else 0) -
        (if i = k ∧ j = l then (W i j) ^ 4 else 0) -
        (if i = l ∧ j = k then (W i j) ^ 4 else 0) := fun i j k l => by
      by_cases hij : i = j
      · subst hij; simp [hdiag, Q]
      · by_cases hkl : k = l
        · subst hkl
          by_cases hik : i = k
          · subst hik; simp [hdiag, Q, hij, Ne.symm hij]
          · by_cases hjk : j = k
            · subst hjk; simp [hdiag, Q, hij, Ne.symm hij, hik, Ne.symm hik]
            · simp [hdiag, Q, hij, hik, hjk]
        · by_cases hik : i = k
          · subst hik
            by_cases hjl : j = l
            · subst hjl; simp [Q, hij, Ne.symm hij, hsym j i]; try ring
            · have hil : i ≠ l := hkl
              have hjk : j ≠ i := Ne.symm hij
              simp [Q, hij, hil, hjk, hjl]
          · by_cases hil : i = l
            · subst hil
              by_cases hjk : j = k
              · subst hjk; simp [Q, hij, Ne.symm hij, hsym j i]; try ring
              · simp [Q, hij, Ne.symm hij, hik, hjk, Ne.symm hkl, Ne.symm hik, Ne.symm hjk, hsym k i]
            · by_cases hjk : j = k
              · subst hjk; simp [Q, hij, hik, hil, hkl]
              · by_cases hjl : j = l
                · subst hjl; simp [Q, hij, hik, hil, hjk, hkl]
                · simp [Q, hij, hik, hil, hjk, hjl, hkl]
    have hsum_all : T0 ^ 2 =
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if Q i j k l then (W i j) ^ 2 * (W k l) ^ 2 else 0) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if i = k then (W i j) ^ 2 * (W i l) ^ 2 else 0) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if i = l then (W i j) ^ 2 * (W k i) ^ 2 else 0) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if j = k then (W i j) ^ 2 * (W j l) ^ 2 else 0) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if j = l then (W i j) ^ 2 * (W k j) ^ 2 else 0) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if i = k ∧ j = l then (W i j) ^ 4 else 0) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if i = l ∧ j = k then (W i j) ^ 4 else 0) := by
      rw [hT02]
      calc _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              ((if Q i j k l then (W i j) ^ 2 * (W k l) ^ 2 else 0) +
               (if i = k then (W i j) ^ 2 * (W i l) ^ 2 else 0) +
               (if i = l then (W i j) ^ 2 * (W k i) ^ 2 else 0) +
               (if j = k then (W i j) ^ 2 * (W j l) ^ 2 else 0) +
               (if j = l then (W i j) ^ 2 * (W k j) ^ 2 else 0) -
               (if i = k ∧ j = l then (W i j) ^ 4 else 0) -
               (if i = l ∧ j = k then (W i j) ^ 4 else 0)) :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
              Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => hpt i j k l))))
        _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have c1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if i = k then (W i j) ^ 2 * (W i l) ^ 2 else 0) = T1 := by
      dsimp only [T1, R]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_comm, Finset.mul_sum]; simp
    have c2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if i = l then (W i j) ^ 2 * (W k i) ^ 2 else 0) = T1 := by
      dsimp only [T1, R]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by simp [hsym k i])
    have c3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if j = k then (W i j) ^ 2 * (W j l) ^ 2 else 0) = T1 := by
      dsimp only [T1, R]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm, Finset.mul_sum]; simp [hsym i j]
    have c4 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if j = l then (W i j) ^ 2 * (W k j) ^ 2 else 0) = T1 := by
      dsimp only [T1, R]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by simp [hsym i j, hsym k j])
    have c5 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if i = k ∧ j = l then (W i j) ^ 4 else 0) = T2 := by
      dsimp only [T2]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have hrew : ∀ k l : Fin n, (if i = k ∧ j = l then (W i j) ^ 4 else 0) =
          if k = i then (if l = j then (W i j) ^ 4 else 0) else 0 := fun k l => by
        by_cases h1 : k = i
        · subst h1; by_cases h2 : l = j
          · subst h2; simp
          · simp [h2, Ne.symm h2]
        · simp [h1, Ne.symm h1]
      simp_rw [hrew]; simp
    have c6 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if i = l ∧ j = k then (W i j) ^ 4 else 0) = T2 := by
      dsimp only [T2]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have hrew : ∀ k l : Fin n, (if i = l ∧ j = k then (W i j) ^ 4 else 0) =
          if k = j then (if l = i then (W i j) ^ 4 else 0) else 0 := fun k l => by
        by_cases h1 : k = j
        · subst h1; by_cases h2 : l = i
          · subst h2; simp
          · simp [h2, Ne.symm h2]
        · simp [h1, Ne.symm h1]
      simp_rw [hrew]; simp
    rw [c1, c2, c3, c4, c5, c6] at hsum_all
    dsimp only [S4]; linarith
  have hord_b : S4 (fun i j k l => W i j * W j k * W k l * W l i) = SW2 - 2 * T1 + T2 := by
    have hSW2 : SW2 = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        W i j * W j k * W k l * W l i := by
      dsimp only [SW2, W2]
      calc ∑ i : Fin n, ∑ k : Fin n, (∑ j : Fin n, W i j * W j k) ^ 2
          = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n, W i j * W j k * W k l * W l i := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun l _ => by rw [hsym i l, hsym l k]; ring)
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, W i j * W j k * W k l * W l i := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    have hpt : ∀ i j k l : Fin n,
        W i j * W j k * W k l * W l i =
        (if Q i j k l then W i j * W j k * W k l * W l i else 0) +
        (if i = k then (W i j) ^ 2 * (W i l) ^ 2 else 0) +
        (if j = l then (W i j) ^ 2 * (W k j) ^ 2 else 0) -
        (if i = k ∧ j = l then (W i j) ^ 4 else 0) := fun i j k l => by
      by_cases hij : i = j
      · subst hij
        by_cases hil : i = l
        · subst hil; simp [hdiag, Q]
        · simp [hdiag, Q, hil]
      · by_cases hjk : j = k
        · subst hjk
          by_cases hjl : j = l
          · subst hjl; simp [hdiag, Q, hij, Ne.symm hij]
          · simp [hdiag, Q, hij, Ne.symm hij, hjl]
        · by_cases hkl : k = l
          · subst hkl
            by_cases hik : i = k
            · subst hik; simp [hdiag, Q, hij, Ne.symm hij, hjk, Ne.symm hjk]
            · simp [hdiag, Q, hij, hjk, Ne.symm hjk, hik]
          · by_cases hli : l = i
            · subst l
              by_cases hik : i = k
              · subst k; simp [hdiag, Q, hij, Ne.symm hij]
              · simp [hdiag, Q, hij, Ne.symm hij, hjk, hkl, hik]
            · by_cases hik : i = k
              · subst hik
                by_cases hjl : j = l
                · subst hjl; simp [Q, hij, hsym j i]; try ring
                · simp [Q, hij, hjk, hkl, hli, hjl, hsym j i, hsym l i]; try ring
              · by_cases hjl : j = l
                · subst hjl; simp [Q, hij, hjk, hkl, hli, hik, hsym j k, hsym j i]; try ring
                · simp [Q, hij, hjk, hkl, hli, Ne.symm hli, hik, hjl]
    have hsum_all : SW2 =
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if Q i j k l then W i j * W j k * W k l * W l i else 0) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if i = k then (W i j) ^ 2 * (W i l) ^ 2 else 0) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if j = l then (W i j) ^ 2 * (W k j) ^ 2 else 0) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, if i = k ∧ j = l then (W i j) ^ 4 else 0) := by
      rw [hSW2]
      calc _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              ((if Q i j k l then W i j * W j k * W k l * W l i else 0) +
               (if i = k then (W i j) ^ 2 * (W i l) ^ 2 else 0) +
               (if j = l then (W i j) ^ 2 * (W k j) ^ 2 else 0) -
               (if i = k ∧ j = l then (W i j) ^ 4 else 0)) :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
              Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => hpt i j k l))))
        _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have c1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if i = k then (W i j) ^ 2 * (W i l) ^ 2 else 0) = T1 := by
      dsimp only [T1, R]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_comm, Finset.mul_sum]; simp
    have c4 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if j = l then (W i j) ^ 2 * (W k j) ^ 2 else 0) = T1 := by
      dsimp only [T1, R]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by simp [hsym i j, hsym k j])
    have c5 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if i = k ∧ j = l then (W i j) ^ 4 else 0) = T2 := by
      dsimp only [T2]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have hrew : ∀ k l : Fin n, (if i = k ∧ j = l then (W i j) ^ 4 else 0) =
          if k = i then (if l = j then (W i j) ^ 4 else 0) else 0 := fun k l => by
        by_cases h1 : k = i
        · subst h1; by_cases h2 : l = j
          · subst h2; simp
          · simp [h2, Ne.symm h2]
        · simp [h1, Ne.symm h1]
      simp_rw [hrew]; simp
    rw [c1, c4, c5] at hsum_all
    dsimp only [S4]; linarith
  -- Step 2: Explicit formula for D3 H T on a triple T = {a, b, c}
  have hDH_val : ∀ T : Triple n,
      6 * (D3 H T) ^ 2 = ∑ i ∈ T.val, ∑ j ∈ T.val, ∑ k ∈ T.val,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then
          4 * (W i j * W i k + W i j * W j k + W i k * W j k) ^ 2 else 0 := by
    intro T
    obtain ⟨a, b, c, hab, hac, hbc, heq⟩ := Finset.card_eq_three.mp T.property
    have hD3 : D3 H T = -2 * (W a b * W a c + W a b * W b c + W a c * W b c) := by
      unfold D3
      have hbi : (∑ x : Vertex n, if T.val ⊆ x.val then H x else 0) =
          ∑ l ∈ Finset.univ \ T.val,
            if hl : l ∉ T.val then H ⟨insert l T.val, by rw [Finset.card_insert_of_notMem hl, T.property]⟩ else 0 := by
        rw [← Finset.sum_filter]
        symm
        have hcomp_pos : 0 < (Finset.univ \ T.val).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, T.property]; omega
        obtain ⟨l0, hl0m⟩ := Finset.card_pos.mp hcomp_pos
        have hl0 : l0 ∉ T.val := (Finset.mem_sdiff.mp hl0m).2
        let g : Fin n → Vertex n := fun l =>
          if hl : l ∉ T.val then (⟨insert l T.val, by rw [Finset.card_insert_of_notMem hl, T.property]⟩ : Vertex n)
          else (⟨insert l0 T.val, by rw [Finset.card_insert_of_notMem hl0, T.property]⟩ : Vertex n)
        have hg_eq : ∀ l (hl : l ∉ T.val),
            g l = ⟨insert l T.val, by rw [Finset.card_insert_of_notMem hl, T.property]⟩ := fun l hl => by
          dsimp only [g]; exact dif_pos hl
        refine Finset.sum_nbij g ?_ ?_ ?_ ?_
        · intro l hl
          have hln : l ∉ T.val := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hl)).2
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hg_eq l hln]
          exact Finset.subset_insert _ _
        · intro l1 hl1 l2 hl2 heq'
          have h1 : l1 ∉ T.val := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hl1)).2
          have h2 : l2 ∉ T.val := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hl2)).2
          rw [hg_eq l1 h1, hg_eq l2 h2] at heq'
          have heq'' : insert l1 T.val = insert l2 T.val := congrArg Subtype.val heq'
          have hm : l1 ∈ insert l2 T.val := heq'' ▸ Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp hm with h | h
          · exact h
          · exact (h1 h).elim
        · intro x hx
          have hsub : T.val ⊆ x.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          have hc1 : (x.val \ T.val).card = 1 := by rw [Finset.card_sdiff_of_subset hsub, x.property, T.property]
          obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hc1
          have hlm : l ∈ x.val \ T.val := hl ▸ Finset.mem_singleton_self l
          rw [Finset.mem_sdiff] at hlm
          refine ⟨l, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlm.2⟩), ?_⟩
          rw [hg_eq l hlm.2]
          apply Subtype.ext; ext u; simp only [Finset.mem_insert]
          constructor
          · rintro (rfl | hu); exact hlm.1; exact hsub hu
          · intro hu
            by_cases huT : u ∈ T.val
            · exact Or.inr huT
            · left
              have : u ∈ x.val \ T.val := Finset.mem_sdiff.mpr ⟨hu, huT⟩
              rw [hl, Finset.mem_singleton] at this; exact this
        · intro l hl
          have hln : l ∉ T.val := (Finset.mem_sdiff.mp hl).2
          rw [hg_eq l hln]
          exact dif_pos hln
      rw [hbi]
      have hterm : ∀ l ∈ Finset.univ \ T.val,
          (if hl : l ∉ T.val then H ⟨insert l T.val, by rw [Finset.card_insert_of_notMem hl, T.property]⟩ else 0) =
          W a b * W c l + W a c * W b l + W b c * W a l := by
        intro l hl
        have hln : l ∉ T.val := (Finset.mem_sdiff.mp hl).2
        rw [dif_pos hln]
        have hla : l ≠ a := fun h => hln (heq ▸ by simp [h])
        have hlb : l ≠ b := fun h => hln (heq ▸ by simp [h])
        have hlc : l ≠ c := fun h => hln (heq ▸ by simp [h])
        dsimp only [H]
        have hset : insert l T.val = {l, a, b, c} := by rw [heq]
        rw [hset]
        simp only [Finset.sum_insert (show l ∉ ({a, b, c} : Finset (Fin n)) by simp [hla, hlb, hlc]),
          Finset.sum_insert (show a ∉ ({b, c} : Finset (Fin n)) by simp [hab, hac]),
          Finset.sum_insert (show b ∉ ({c} : Finset (Fin n)) by simp [hbc]),
          Finset.sum_singleton, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte,
          hla, hlb, hlc, hab, hac, hbc, hla.symm, hlb.symm, hlc.symm, hab.symm, hac.symm, hbc.symm,
          not_false_eq_true, and_self, hsym a l, hsym b l, hsym c l, hsym b a, hsym c a, hsym c b]
        ring
      rw [Finset.sum_congr rfl hterm]
      have hsum_out : ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w → T.val = {u, v, w} →
          ∑ l ∈ Finset.univ \ T.val, W u l = -W u v - W u w := by
        intro u v w huv huw hvw hT
        have h0 := hrow u
        have hsp : (∑ l : Fin n, W u l) = (∑ l ∈ T.val, W u l) + ∑ l ∈ Finset.univ \ T.val, W u l := by
          rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        have hTsum : ∑ l ∈ T.val, W u l = W u v + W u w := by
          rw [hT, Finset.sum_insert (by simp [huv, huw]), Finset.sum_insert (by simp [hvw]),
            Finset.sum_singleton, hdiag]; ring
        rw [hTsum] at hsp
        linarith
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsc := hsum_out c a b hac.symm hbc.symm hab (by rw [heq]; ext u; simp; tauto)
      have hsb := hsum_out b a c hab.symm hbc hac (by rw [heq]; ext u; simp; tauto)
      have hsa := hsum_out a b c hab hac hbc heq
      rw [hsc, hsb, hsa, hsym c a, hsym c b, hsym b a]; ring
    rw [hD3, heq]
    simp only [Finset.sum_insert (show a ∉ ({b, c} : Finset (Fin n)) by simp [hab, hac]),
      Finset.sum_insert (show b ∉ ({c} : Finset (Fin n)) by simp [hbc]),
      Finset.sum_singleton, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte,
      hab, hac, hbc, hab.symm, hac.symm, hbc.symm, not_false_eq_true, and_self,
      hsym b a, hsym c a, hsym c b]
    ring
  have h6DH : 6 * ∑ T : Triple n, (D3 H T) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then
          4 * (W i j * W i k + W i j * W j k + W i k * W j k) ^ 2 else 0 :=
    sum_three_distinct_eq_6_triple _ (fun T => (D3 H T) ^ 2) hDH_val
  -- Evaluate 6 * ∑ (D3 H T)^2 = 12 * (T1 - T2) + 24 * SW2w
  let P3 (i j k : Fin n) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k
  let S3 (F : Fin n → Fin n → Fin n → ℝ) : ℝ :=
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if P3 i j k then F i j k else 0
  have hS3_add : ∀ F G, S3 (fun i j k => F i j k + G i j k) = S3 F + S3 G := fun F G => by
    dsimp only [S3]
    simp_rw [show ∀ i j k, (if P3 i j k then F i j k + G i j k else 0) =
      (if P3 i j k then F i j k else 0) + (if P3 i j k then G i j k else 0) from fun _ _ _ => by split_ifs <;> ring,
      Finset.sum_add_distrib]
  have hS3_mul : ∀ (c : ℝ) F, S3 (fun i j k => c * F i j k) = c * S3 F := fun c F => by
    dsimp only [S3]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
      Finset.sum_congr rfl (fun _ _ => by split_ifs <;> ring)))
  have hS3_12 : ∀ F, S3 (fun i j k => F j i k) = S3 F := fun F => by
    dsimp only [S3]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by
      have hp : P3 i j k ↔ P3 j i k := by simp only [P3, ne_comm]; tauto
      by_cases h : P3 i j k
      · rw [if_pos h, if_pos (hp.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hp.mpr h'))])))
  have hS3_23 : ∀ F, S3 (fun i j k => F i k j) = S3 F := fun F => by
    dsimp only [S3]; refine Finset.sum_congr rfl (fun i _ => ?_); rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by
      have hp : P3 i j k ↔ P3 i k j := by simp only [P3, ne_comm]; tauto
      by_cases h : P3 i j k
      · rw [if_pos h, if_pos (hp.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hp.mpr h'))]))
  have hS3_13 : ∀ F, S3 (fun i j k => F k j i) = S3 F := fun F => by
    calc S3 (fun i j k => F k j i) = S3 (fun i j k => F k i j) := hS3_12 (fun i j k => F k i j)
      _ = S3 (fun i j k => F j i k) := hS3_23 (fun i j k => F j i k)
      _ = S3 F := hS3_12 F
  have h6DH_sym : 6 * ∑ T : Triple n, (D3 H T) ^ 2 =
      12 * S3 (fun i j k => (W i j) ^ 2 * (W i k) ^ 2) +
      24 * S3 (fun i j k => (W i j) ^ 2 * W i k * W j k) := by
    rw [h6DH]; change S3 (fun i j k => 4 * (W i j * W i k + W i j * W j k + W i k * W j k) ^ 2) = _
    have hcongr : ∀ F G, (∀ i j k, F i j k = G i j k) → S3 F = S3 G := fun F G h => by
      dsimp only [S3]; exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => by rw [h i j k])))
    have hex : ∀ i j k, 4 * (W i j * W i k + W i j * W j k + W i k * W j k) ^ 2 =
        4 * ((W i j) ^ 2 * (W i k) ^ 2) + 4 * ((W j i) ^ 2 * (W j k) ^ 2) + 4 * ((W k i) ^ 2 * (W k j) ^ 2) +
        8 * ((W i j) ^ 2 * W i k * W j k) + 8 * ((W i k) ^ 2 * W i j * W k j) + 8 * ((W j k) ^ 2 * W j i * W k i) :=
      fun i j k => by rw [hsym j i, hsym k i, hsym k j]; ring
    rw [hcongr _ _ hex]
    repeat rw [hS3_add]
    repeat rw [hS3_mul]
    have c1 : S3 (fun i j k => (W j i) ^ 2 * (W j k) ^ 2) = S3 (fun i j k => (W i j) ^ 2 * (W i k) ^ 2) :=
      hS3_12 (fun i j k => (W i j) ^ 2 * (W i k) ^ 2)
    have c2 : S3 (fun i j k => (W k i) ^ 2 * (W k j) ^ 2) = S3 (fun i j k => (W i j) ^ 2 * (W i k) ^ 2) := by
      calc S3 (fun i j k => (W k i) ^ 2 * (W k j) ^ 2)
          = S3 (fun i j k => (W i k) ^ 2 * (W i j) ^ 2) := hS3_13 (fun i j k => (W i k) ^ 2 * (W i j) ^ 2)
        _ = S3 (fun i j k => (W i j) ^ 2 * (W i k) ^ 2) := hcongr _ _ (fun _ _ _ => mul_comm _ _)
    have d1 : S3 (fun i j k => (W i k) ^ 2 * W i j * W k j) = S3 (fun i j k => (W i j) ^ 2 * W i k * W j k) :=
      hS3_23 (fun i j k => (W i j) ^ 2 * W i k * W j k)
    have d2 : S3 (fun i j k => (W j k) ^ 2 * W j i * W k i) = S3 (fun i j k => (W i j) ^ 2 * W i k * W j k) := by
      calc S3 (fun i j k => (W j k) ^ 2 * W j i * W k i)
          = S3 (fun i j k => (W i k) ^ 2 * W i j * W k j) := hS3_12 (fun i j k => (W i k) ^ 2 * W i j * W k j)
        _ = S3 (fun i j k => (W i j) ^ 2 * W i k * W j k) := d1
    rw [c1, c2, d1, d2]; ring
  have hord_c : S3 (fun i j k => (W i j) ^ 2 * (W i k) ^ 2) = T1 - T2 := by
    dsimp only [S3, T1, T2, R]
    have h1 : ∀ i : Fin n, (∑ j : Fin n, (W i j) ^ 2) ^ 2 - (∑ j : Fin n, (W i j) ^ 4) =
        ∑ j : Fin n, ∑ k : Fin n, if P3 i j k then (W i j) ^ 2 * (W i k) ^ 2 else 0 := fun i => by
      rw [sq, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      have hsp : ∑ k : Fin n, (W i j) ^ 2 * (W i k) ^ 2 =
          (∑ k : Fin n, if P3 i j k then (W i j) ^ 2 * (W i k) ^ 2 else 0) + (W i j) ^ 4 := by
        have hpt : ∀ k : Fin n, (W i j) ^ 2 * (W i k) ^ 2 =
            (if P3 i j k then (W i j) ^ 2 * (W i k) ^ 2 else 0) + (if k = j then (W i j) ^ 4 else 0) := fun k => by
          by_cases hij : i = j
          · subst hij; simp [hdiag, P3]
          · by_cases hik : i = k
            · subst hik; simp [hdiag, P3, hij, Ne.symm hij]
            · by_cases hjk : j = k
              · subst hjk; simp [P3, hij]; ring
              · simp [P3, hij, hik, hjk, Ne.symm hjk]
        calc ∑ k : Fin n, (W i j) ^ 2 * (W i k) ^ 2
            = ∑ k : Fin n, ((if P3 i j k then (W i j) ^ 2 * (W i k) ^ 2 else 0) +
                (if k = j then (W i j) ^ 4 else 0)) := Finset.sum_congr rfl (fun k _ => hpt k)
          _ = _ := by rw [Finset.sum_add_distrib]; simp
      linarith
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl (fun i _ => h1 i)).symm
  have hord_d : S3 (fun i j k => (W i j) ^ 2 * W i k * W j k) = SW2w := by
    dsimp only [S3, SW2w, W2]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hij : i = j
    · subst hij; simp [hdiag, P3]
    · by_cases hik : i = k
      · subst hik; simp [hdiag, P3]
      · by_cases hjk : j = k
        · subst hjk; simp [hdiag, P3]
        · simp [P3, hij, hik, hjk, hsym k j]; ring
  -- Combine! Notice SW2_off = SW2 - T1 and ∑_{i ≠ j} (W2 i j - 2 W i j^2)^2 = (SW2 - T1) - 4*SW2w + 4*T2!
  have hdiag_W2 : ∀ i : Fin n, W2 i i = R i := fun i => by
    dsimp only [W2, R]; refine Finset.sum_congr rfl (fun t _ => by rw [hsym t i, sq])
  have hsq_rhs : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (W2 i j - 2 * (W i j) ^ 2) ^ 2 else 0) =
      (SW2 - T1) - 4 * SW2w + 4 * T2 := by
    have hsp : ∀ i j : Fin n,
        (if i ≠ j then (W2 i j - 2 * (W i j) ^ 2) ^ 2 else 0) =
        (W2 i j) ^ 2 - (if i = j then (R i) ^ 2 else 0) -
        4 * (W2 i j * (W i j) ^ 2) + 4 * (W i j) ^ 4 := fun i j => by
      by_cases hij : i = j
      · subst hij; simp [hdiag, hdiag_W2]
      · simp [hij]; ring
    simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hT1' : (∑ i : Fin n, ∑ j : Fin n, if i = j then (R i) ^ 2 else 0) = T1 := by
      dsimp only [T1]; simp
    rw [hT1']
  rw [hord_a, hord_b] at h24H_sym
  rw [hord_c, hord_d] at h6DH_sym
  rw [hsq_rhs]
  linarith

/-! ### Section 6: Proving H ∈ range U3 and closing n ≥ 11 -/

lemma mem_range_U3_of_poly_ann {n : ℕ} (hn : 8 ≤ n) {g : Vertex n → ℝ}
    (hann : ∀ x : Vertex n,
      let B : (Vertex n → ℝ) → (Vertex n → ℝ) := fun h y => Aop h y + 4 * h y
      let r0 : ℝ := 4 * (n : ℝ) - 12
      let r2 : ℝ := 2 * (n : ℝ) - 10
      let r3 : ℝ := (n : ℝ) - 6
      B (B (B g)) x - (r0 + r2 + r3) * B (B g) x + (r0 * r2 + r0 * r3 + r2 * r3) * B g x -
        (r0 * r2 * r3) * g x = 0) :
    ∃ ψ : Triple n → ℝ, ∀ x : Vertex n, g x = U3 ψ x := by
  let B : (Vertex n → ℝ) → (Vertex n → ℝ) := fun h y => Aop h y + 4 * h y
  let r0 : ℝ := 4 * (n : ℝ) - 12
  let r2 : ℝ := 2 * (n : ℝ) - 10
  let r3 : ℝ := (n : ℝ) - 6
  have hc_ne : r0 * r2 * r3 ≠ 0 := by
    have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h0 : r0 ≠ 0 := by dsimp [r0]; linarith
    have h2 : r2 ≠ 0 := by dsimp [r2]; linarith
    have h3 : r3 ≠ 0 := by dsimp [r3]; linarith
    exact mul_ne_zero (mul_ne_zero h0 h2) h3
  let q : Vertex n → ℝ := fun y =>
    (1 / (r0 * r2 * r3)) * (B (B g) y - (r0 + r2 + r3) * B g y + (r0 * r2 + r0 * r3 + r2 * r3) * g y)
  refine ⟨D3 q, fun x => ?_⟩
  rw [U3_D3_eq]
  have hBq : Aop q x + 4 * q x =
      (1 / (r0 * r2 * r3)) * (B (B (B g)) x - (r0 + r2 + r3) * B (B g) x +
        (r0 * r2 + r0 * r3 + r2 * r3) * B g x) := by
    have hBadd : ∀ f1 f2 : Vertex n → ℝ, B (fun y => f1 y + f2 y) x = B f1 x + B f2 x := fun f1 f2 => by
      dsimp only [B]; rw [Aop_add]; ring
    have hBsub : ∀ f1 f2 : Vertex n → ℝ, B (fun y => f1 y - f2 y) x = B f1 x - B f2 x := fun f1 f2 => by
      have : (fun y => f1 y - f2 y) = fun y => f1 y + (-1) * f2 y := by ext y; ring
      rw [this, hBadd]; dsimp only [B]; rw [Aop_smul]; ring
    have hBsmul : ∀ (c : ℝ) (f1 : Vertex n → ℝ), B (fun y => c * f1 y) x = c * B f1 x := fun c f1 => by
      dsimp only [B]; rw [Aop_smul]; ring
    change B q x = _
    dsimp only [q]
    rw [hBsmul, hBadd, hBsub, hBsmul, hBsmul]
  rw [hBq]
  have hx := hann x
  dsimp only [B, r0, r2, r3] at hx ⊢
  have heq : (Aop (fun y => Aop (fun y => Aop g y + 4 * g y) y + 4 * (Aop g y + 4 * g y)) x +
      4 * (Aop (fun y => Aop g y + 4 * g y) x + 4 * (Aop g x + 4 * g x)) -
      (4 * (n : ℝ) - 12 + (2 * (n : ℝ) - 10) + ((n : ℝ) - 6)) *
        (Aop (fun y => Aop g y + 4 * g y) x + 4 * (Aop g x + 4 * g x)) +
      ((4 * (n : ℝ) - 12) * (2 * (n : ℝ) - 10) + (4 * (n : ℝ) - 12) * ((n : ℝ) - 6) +
        (2 * (n : ℝ) - 10) * ((n : ℝ) - 6)) * (Aop g x + 4 * g x)) =
      ((4 * (n : ℝ) - 12) * (2 * (n : ℝ) - 10) * ((n : ℝ) - 6)) * g x := by linarith
  rw [heq]
  have hne' : (4 * (n : ℝ) - 12) * (2 * (n : ℝ) - 10) * ((n : ℝ) - 6) ≠ 0 := hc_ne
  symm
  rw [← mul_assoc, one_div_mul_cancel hne', one_mul]

lemma layer_const_ann_by_charpoly {n : ℕ} {layer : Vertex n → Fin 3}
    {M : Matrix (Fin 3) (Fin 3) ℤ} (hQ : HasQuotient layer M)
    (hcp : M.charpoly =
      (Polynomial.X - Polynomial.C (theta n 0)) *
      (Polynomial.X - Polynomial.C (theta n 2)) *
      (Polynomial.X - Polynomial.C (theta n 3)))
    (v : Fin 3 → ℝ) (x : Vertex n) :
    let g : Vertex n → ℝ := fun y => v (layer y)
    let B : (Vertex n → ℝ) → (Vertex n → ℝ) := fun h y => Aop h y + 4 * h y
    let r0 : ℝ := 4 * (n : ℝ) - 12
    let r2 : ℝ := 2 * (n : ℝ) - 10
    let r3 : ℝ := (n : ℝ) - 6
    B (B (B g)) x - (r0 + r2 + r3) * B (B g) x + (r0 * r2 + r0 * r3 + r2 * r3) * B g x -
      (r0 * r2 * r3) * g x = 0 := by
  intro g B r0 r2 r3
  let MR : Matrix (Fin 3) (Fin 3) ℝ := M.map (Int.cast : ℤ → ℝ)
  have hCH : Polynomial.aeval MR MR.charpoly = 0 := Matrix.aeval_self_charpoly MR
  have hcpR : MR.charpoly =
      (Polynomial.X - Polynomial.C (theta n 0 : ℝ)) *
      (Polynomial.X - Polynomial.C (theta n 2 : ℝ)) *
      (Polynomial.X - Polynomial.C (theta n 3 : ℝ)) := by
    have hm : MR.charpoly = M.charpoly.map (Int.castRingHom ℝ) := by
      simpa [MR] using (Matrix.charpoly_map M (Int.castRingHom ℝ))
    rw [hm, hcp]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp only [RingHom.coe_coe, eq_intCast]
  rw [hcpR] at hCH
  simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at hCH
  -- Rewrite in terms of N := MR + 4 • 1
  let N : Matrix (Fin 3) (Fin 3) ℝ := MR + (4 : ℝ) • 1
  have hth0 : (theta n 0 : ℝ) = r0 - 4 := by unfold theta; dsimp [r0]; push_cast; ring
  have hth2 : (theta n 2 : ℝ) = r2 - 4 := by unfold theta; dsimp [r2]; push_cast; ring
  have hth3 : (theta n 3 : ℝ) = r3 - 4 := by unfold theta; dsimp [r3]; push_cast; ring
  have hN0 : (N - r0 • 1) * (N - r2 • 1) * (N - r3 • 1) = 0 := by
    have h1 : MR - (theta n 0 : ℝ) • 1 = N - r0 • 1 := by
      rw [hth0]; dsimp [N]; ext i j; simp [sub_smul]; ring
    have h2 : MR - (theta n 2 : ℝ) • 1 = N - r2 • 1 := by
      rw [hth2]; dsimp [N]; ext i j; simp [sub_smul]; ring
    have h3 : MR - (theta n 3 : ℝ) • 1 = N - r3 • 1 := by
      rw [hth3]; dsimp [N]; ext i j; simp [sub_smul]; ring
    rw [← h1, ← h2, ← h3]; exact hCH
  have hNv : ((N - r0 • 1) * (N - r2 • 1) * (N - r3 • 1)) *ᵥ v = 0 := by rw [hN0, Matrix.zero_mulVec]
  have hB_eq : ∀ (w : Fin 3 → ℝ) (y : Vertex n), B (fun z => w (layer z)) y = (N *ᵥ w) (layer y) := by
    intro w y
    dsimp only [B, N]
    rw [mulVec_Aop_layer hQ w y, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [MR]
  have hB1 : ∀ y, B g y = (N *ᵥ v) (layer y) := hB_eq v
  have hB2 : ∀ y, B (B g) y = (N *ᵥ (N *ᵥ v)) (layer y) := fun y => by
    have hfun : B g = fun z => (N *ᵥ v) (layer z) := funext hB1
    rw [hfun, hB_eq]
  have hB3 : ∀ y, B (B (B g)) y = (N *ᵥ (N *ᵥ (N *ᵥ v))) (layer y) := fun y => by
    have hfun : B (B g) = fun z => (N *ᵥ (N *ᵥ v)) (layer z) := funext hB2
    rw [hfun, hB_eq]
  rw [hB3 x, hB2 x, hB1 x]
  have hstep : ∀ (r : ℝ) (w : Fin 3 → ℝ), (N - r • 1) *ᵥ w = N *ᵥ w - r • w := fun r w => by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hpoly_exp : ((N - r0 • 1) * (N - r2 • 1) * (N - r3 • 1)) *ᵥ v =
      N *ᵥ (N *ᵥ (N *ᵥ v)) - (r0 + r2 + r3) • (N *ᵥ (N *ᵥ v)) +
        (r0 * r2 + r0 * r3 + r2 * r3) • (N *ᵥ v) - (r0 * r2 * r3) • v := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstep, hstep, hstep]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hpoly_exp] at hNv
  have hi := congr_fun hNv (layer x)
  simpa [g] using hi

lemma main_disproof : ¬ (type_of% @OMA.S_arxiv_2210_11184.main) := by
  classical
  rintro ⟨n, C, layer, M, hn, _hD1, _hD2, hP, hQ, hcp⟩
  have hn11 : 11 ≤ n := eleven_le_of_code hn hP hQ hcp
  -- 1. Build nonzero layer-constant θ₂-eigenfunction f
  have hroot2 : (M.charpoly.map (Int.castRingHom ℝ)).eval (2 * (n : ℝ) - 14) = 0 := by
    rw [hcp]
    have hth2 : ((theta n 2 : ℤ) : ℝ) = 2 * (n : ℝ) - 14 := by unfold theta; push_cast; ring
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    simp only [RingHom.coe_coe, eq_intCast, hth2]
    ring
  obtain ⟨v, hv0, hMv⟩ := exists_nonzero_eigenvector hroot2
  let f : Vertex n → ℝ := fun x => v (layer x)
  have hf_ne : ∃ x : Vertex n, f x ≠ 0 := by
    have : ∃ i : Fin 3, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    obtain ⟨i, hi⟩ := this
    obtain ⟨x, hx⟩ := hP.1 i
    exact ⟨x, by dsimp [f]; rw [hx]; exact hi⟩
  have hf_eig : ∀ x : Vertex n, Aop f x = (2 * (n : ℝ) - 14) * f x := fun x => by
    dsimp only [f]
    rw [mulVec_Aop_layer hQ v x, hMv]; simp
  -- ∑ x, f x = 0 since θ₂ ≠ θ₀
  have hsum_f : ∑ x : Vertex n, f x = 0 := by
    have h1 : ∑ x : Vertex n, Aop f x = (4 * ((n : ℝ) - 4)) * ∑ x : Vertex n, f x := by
      have hadj := Aop_selfAdj (fun _ => (1 : ℝ)) f
      have hl : ∑ x : Vertex n, (1 : ℝ) * Aop f x = ∑ x : Vertex n, Aop f x := by simp
      rw [← hl, hadj, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      unfold Aop; rw [Finset.sum_boole, deg_vertex x, Nat.cast_mul, Nat.cast_sub (by omega)]
      norm_num
    have h2 : ∑ x : Vertex n, Aop f x = (2 * (n : ℝ) - 14) * ∑ x : Vertex n, f x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => hf_eig x)
    have hn11r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn11
    nlinarith
  have hpoint_f : ∀ u : Fin n, (∑ x : Vertex n, if u ∈ x.val then f x else 0) = 0 := fun u => by
    have h := layer_const_through_point_sum hn hQ hcp v u
    rw [hsum_f, mul_zero] at h
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h).resolve_left hn0
  -- 2. Define harmonic pair-weight matrix W
  let cden : ℝ := ((n : ℝ) - 4) * ((n : ℝ) - 5) / 2
  have hcden_pos : 0 < cden := by
    have hn11r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn11
    dsimp [cden]; nlinarith
  let W : Fin n → Fin n → ℝ := fun i j =>
    if i = j then 0 else (1 / cden) * ∑ x : Vertex n, if i ∈ x.val ∧ j ∈ x.val then f x else 0
  have hWsym : ∀ i j, W i j = W j i := fun i j => by
    dsimp only [W]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg (Ne.symm hij)]; congr 1
      refine Finset.sum_congr rfl (fun x _ => by simp [and_comm])
  have hWdiag : ∀ i, W i i = 0 := fun i => by simp [W]
  have hWrow : ∀ i, ∑ j : Fin n, W i j = 0 := fun i => by
    dsimp only [W]
    have h1 : (∑ j : Fin n, if i = j then 0 else (1 / cden) * ∑ x : Vertex n, if i ∈ x.val ∧ j ∈ x.val then f x else 0) =
        (1 / cden) * ∑ x : Vertex n, if i ∈ x.val then f x * ((x.val.erase i).card : ℝ) else 0 := by
      calc _ = (1 / cden) * ∑ j : Fin n, ∑ x : Vertex n, if i ≠ j ∧ i ∈ x.val ∧ j ∈ x.val then f x else 0 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
              by_cases hij : i = j
              · simp [hij]
              · simp [hij]
        _ = (1 / cden) * ∑ x : Vertex n, ∑ j : Fin n, if i ≠ j ∧ i ∈ x.val ∧ j ∈ x.val then f x else 0 := by
              rw [Finset.sum_comm]
        _ = _ := by
              congr 1; refine Finset.sum_congr rfl (fun x _ => ?_)
              by_cases hix : i ∈ x.val
              · rw [if_pos hix]
                have h2 : (∑ j : Fin n, if i ≠ j ∧ i ∈ x.val ∧ j ∈ x.val then f x else 0) =
                    ∑ j ∈ x.val.erase i, f x := by
                  rw [← Finset.sum_filter]; congr 1; ext j; simp [Finset.mem_erase, hix, ne_comm, and_comm]
                rw [h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
              · simp [hix]
    rw [h1]
    have h3 : (∑ x : Vertex n, if i ∈ x.val then f x * ((x.val.erase i).card : ℝ) else 0) =
        3 * ∑ x : Vertex n, if i ∈ x.val then f x else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hix : i ∈ x.val
      · rw [if_pos hix, if_pos hix, Finset.card_erase_of_mem hix, x.property]; norm_num; ring
      · simp [hix]
    rw [h3, hpoint_f i]; ring
  have hf_W : ∀ x : Vertex n, f x = (1 / 2 : ℝ) * ∑ i ∈ x.val, ∑ j ∈ x.val, W i j := fun x => by
    have hu := U2_D2_eq_of_eig_theta2 hn hf_eig x
    have hmul : (1 / 2 : ℝ) * ∑ i ∈ x.val, ∑ j ∈ x.val, W i j =
        (1 / cden) * ((1 / 2 : ℝ) * ∑ i ∈ x.val, ∑ j ∈ x.val,
          if i = j then (0 : ℝ) else ∑ y : Vertex n, if i ∈ y.val ∧ j ∈ y.val then f y else 0) := by
      dsimp only [W]
      rw [← mul_assoc, mul_comm (1 / cden), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
    rw [hmul, hu]
    have hcd : ((n : ℝ) - 4) * ((n : ℝ) - 5) / 2 = cden := rfl
    rw [hcd]; field_simp [hcden_pos.ne']
  -- 3. R i is constant R > 0
  let R : Fin n → ℝ := fun i => ∑ j : Fin n, (W i j) ^ 2
  have hR_const : ∀ u w : Fin n, R u = R w := fun u w => by
    have hsu := through_point_sq_sum (by omega) W hWsym hWdiag hWrow u
    have hsw := through_point_sq_sum (by omega) W hWsym hWdiag hWrow w
    have heq_f2 : ∀ a : Fin n,
        ∑ x : Vertex n, (if a ∈ x.val then ((1 / 2 : ℝ) * ∑ i ∈ x.val, ∑ j ∈ x.val, W i j) ^ 2 else 0) =
        ∑ x : Vertex n, if a ∈ x.val then (v (layer x)) ^ 2 else 0 := fun a =>
      Finset.sum_congr rfl (fun x _ => by split_ifs; rw [← hf_W x]; rfl)
    dsimp only at hsu hsw
    rw [heq_f2 u] at hsu; rw [heq_f2 w] at hsw
    have hbal_u := layer_const_through_point_sum hn hQ hcp (fun i => (v i) ^ 2) u
    have hbal_w := layer_const_through_point_sum hn hQ hcp (fun i => (v i) ^ 2) w
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hsame : (∑ x : Vertex n, if u ∈ x.val then (v (layer x)) ^ 2 else 0) =
        ∑ x : Vertex n, if w ∈ x.val then (v (layer x)) ^ 2 else 0 :=
      mul_left_cancel₀ hn0 (hbal_u.trans hbal_w.symm)
    have hdiff : 3 * ((n : ℝ) - 5) * ((n : ℝ) - 8) * (R u - R w) = 0 := by
      dsimp only [R]; linarith
    have hfac : 3 * ((n : ℝ) - 5) * ((n : ℝ) - 8) ≠ 0 := by
      have hn11r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn11
      nlinarith
    have := (mul_eq_zero.mp hdiff).resolve_left hfac
    linarith
  let u0 : Fin n := ⟨0, by omega⟩
  have hR_pos : 0 < R u0 := by
    obtain ⟨x, hfx⟩ := hf_ne
    have hW_ne : ∃ i j : Fin n, W i j ≠ 0 := by
      by_contra hall; push Not at hall
      have := hf_W x
      simp only [hall, Finset.sum_const_zero, mul_zero] at this
      exact hfx this
    obtain ⟨i, j, hij⟩ := hW_ne
    have hRi_pos : 0 < R i := by
      dsimp only [R]
      calc 0 < (W i j) ^ 2 := sq_pos_of_ne_zero hij
        _ ≤ ∑ t : Fin n, (W i t) ^ 2 := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [hR_const u0 i]; exact hRi_pos
  -- 4. Define H and prove H ∈ range U3
  let H : Vertex n → ℝ := fun x =>
    (1 / 8 : ℝ) * ∑ i ∈ x.val, ∑ j ∈ x.val, ∑ k ∈ x.val, ∑ l ∈ x.val,
      if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then W i j * W k l else 0
  have hf2_range : ∃ ψ1 : Triple n → ℝ, ∀ x : Vertex n, (f x) ^ 2 = U3 ψ1 x :=
    mem_range_U3_of_poly_ann hn (layer_const_ann_by_charpoly hQ hcp (fun i => (v i) ^ 2))
  obtain ⟨ψ1, hψ1⟩ := hf2_range
  -- Express (f x)^2 = 2 * H x + U3 ψ_rest x!
  let ψ_rest : Triple n → ℝ := fun T =>
    (1 / 4 : ℝ) * (∑ i ∈ T.val, ∑ j ∈ T.val, (W i j) ^ 2) +
    (∑ i ∈ T.val, ∑ j ∈ T.val, ∑ k ∈ T.val, if i ≠ j ∧ i ≠ k ∧ j ≠ k then W i j * W i k else 0)
  have hf2_decomp : ∀ x : Vertex n, (f x) ^ 2 = 2 * H x + U3 ψ_rest x := fun x => by
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, heq⟩ := Finset.card_eq_four.mp x.property
    have hfx : f x = W a b + W a c + W a d + W b c + W b d + W c d := by
      rw [hf_W x, heq]
      simp only [Finset.sum_insert (show a ∉ ({b, c, d} : Finset (Fin n)) by simp [hab, hac, had]),
        Finset.sum_insert (show b ∉ ({c, d} : Finset (Fin n)) by simp [hbc, hbd]),
        Finset.sum_insert (show c ∉ ({d} : Finset (Fin n)) by simp [hcd]),
        Finset.sum_singleton, hWdiag, hWsym b a, hWsym c a, hWsym d a, hWsym c b, hWsym d b, hWsym d c]
      ring
    have hHx : H x = W a b * W c d + W a c * W b d + W a d * W b c := by
      dsimp only [H]; rw [heq]
      simp only [Finset.sum_insert (show a ∉ ({b, c, d} : Finset (Fin n)) by simp [hab, hac, had]),
        Finset.sum_insert (show b ∉ ({c, d} : Finset (Fin n)) by simp [hbc, hbd]),
        Finset.sum_insert (show c ∉ ({d} : Finset (Fin n)) by simp [hcd]),
        Finset.sum_singleton, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte,
        hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm,
        not_false_eq_true, and_self, hWsym b a, hWsym c a, hWsym d a, hWsym c b, hWsym d b, hWsym d c]
      ring
    -- Evaluate U3 ψ_rest x on the 4 triples inside x = {a, b, c, d}
    have hTsub : (Finset.univ.filter fun T : Triple n => T.val ⊆ x.val) =
        {⟨{a, b, c}, by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]⟩,
         ⟨{a, b, d}, by rw [Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_insert_of_notMem (by simp [hbd]), Finset.card_singleton]⟩,
         ⟨{a, c, d}, by rw [Finset.card_insert_of_notMem (by simp [hac, had]), Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]⟩,
         ⟨{b, c, d}, by rw [Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]⟩} := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff]
      constructor
      · intro hsub
        have hcard1 : (x.val \ T.val).card = 1 := by rw [Finset.card_sdiff_of_subset hsub, x.property, T.property]
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
        have hum : u ∈ x.val \ T.val := hu ▸ Finset.mem_singleton_self u
        have hTeq : T.val = x.val.erase u := by
          ext z; simp only [Finset.mem_erase]
          constructor
          · intro hz; exact ⟨fun hzu => (Finset.mem_sdiff.mp hum).2 (hzu ▸ hz), hsub hz⟩
          · rintro ⟨hzu, hzx⟩; by_contra hzT
            have : z ∈ x.val \ T.val := Finset.mem_sdiff.mpr ⟨hzx, hzT⟩
            rw [hu, Finset.mem_singleton] at this; exact hzu this
        have hux : u ∈ ({a, b, c, d} : Finset (Fin n)) := heq ▸ (Finset.mem_sdiff.mp hum).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hux
        rw [hTeq, heq]
        rcases hux with hu | hu | hu | hu <;> rw [hu]
        · right; right; right
          exact Finset.erase_insert (by simp [hab, hac, had])
        · right; right; left
          rw [Finset.insert_comm a b, Finset.erase_insert (by simp [hab.symm, hbc, hbd])]
        · right; left
          rw [Finset.insert_comm b c, Finset.insert_comm a c, Finset.erase_insert (by simp [hac.symm, hbc.symm, hcd])]
        · left
          ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hzd, rfl | rfl | rfl | rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact (hzd rfl).elim
          · rintro (rfl | rfl | rfl)
            · exact ⟨had, Or.inl rfl⟩
            · exact ⟨hbd, Or.inr (Or.inl rfl)⟩
            · exact ⟨hcd, Or.inr (Or.inr (Or.inl rfl))⟩
      · rintro (h | h | h | h) <;> rw [h, heq] <;> intro z hz <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢ <;> tauto
    have hψ_eval : ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w →
        ∀ hc : ({u, v, w} : Finset (Fin n)).card = 3,
        ψ_rest ⟨{u, v, w}, hc⟩ =
        (1 / 2 : ℝ) * ((W u v) ^ 2 + (W u w) ^ 2 + (W v w) ^ 2) +
        2 * (W u v * W u w + W u v * W v w + W u w * W v w) := by
      intro u v w huv huw hvw hc
      dsimp only [ψ_rest]
      simp only [Finset.sum_insert (show u ∉ ({v, w} : Finset (Fin n)) by simp [huv, huw]),
        Finset.sum_insert (show v ∉ ({w} : Finset (Fin n)) by simp [hvw]),
        Finset.sum_singleton, hWdiag, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte,
        huv, huw, hvw, huv.symm, huw.symm, hvw.symm, not_false_eq_true, and_self,
        hWsym v u, hWsym w u, hWsym w v]
      ring
    have hU3_val : U3 ψ_rest x =
        (W a b) ^ 2 + (W a c) ^ 2 + (W a d) ^ 2 + (W b c) ^ 2 + (W b d) ^ 2 + (W c d) ^ 2 +
        2 * (W a b * W a c + W a b * W a d + W a c * W a d +
             W a b * W b c + W a b * W b d + W b c * W b d +
             W a c * W b c + W a c * W c d + W b c * W c d +
             W a d * W b d + W a d * W c d + W b d * W c d) := by
      unfold U3; rw [← Finset.sum_filter, hTsub]
      have hne1 : ({a, b, c} : Finset (Fin n)) ≠ {a, b, d} := fun h => by
        have : c ∈ ({a, b, d} : Finset (Fin n)) := h ▸ by simp
        simp [hac.symm, hbc.symm, hcd] at this
      have hne2 : ({a, b, c} : Finset (Fin n)) ≠ {a, c, d} := fun h => by
        have : b ∈ ({a, c, d} : Finset (Fin n)) := h ▸ by simp
        simp [hab.symm, hbc, hbd] at this
      have hne3 : ({a, b, c} : Finset (Fin n)) ≠ {b, c, d} := fun h => by
        have : a ∈ ({b, c, d} : Finset (Fin n)) := h ▸ by simp
        simp [hab, hac, had] at this
      have hne4 : ({a, b, d} : Finset (Fin n)) ≠ {a, c, d} := fun h => by
        have : b ∈ ({a, c, d} : Finset (Fin n)) := h ▸ by simp
        simp [hab.symm, hbc, hbd] at this
      have hne5 : ({a, b, d} : Finset (Fin n)) ≠ {b, c, d} := fun h => by
        have : a ∈ ({b, c, d} : Finset (Fin n)) := h ▸ by simp
        simp [hab, hac, had] at this
      have hne6 : ({a, c, d} : Finset (Fin n)) ≠ {b, c, d} := fun h => by
        have : a ∈ ({b, c, d} : Finset (Fin n)) := h ▸ by simp
        simp [hab, hac, had] at this
      rw [Finset.sum_insert (by simp [Subtype.ext_iff, hne1, hne2, hne3]),
        Finset.sum_insert (by simp [Subtype.ext_iff, hne4, hne5]),
        Finset.sum_insert (by simp [Subtype.ext_iff, hne6]),
        Finset.sum_singleton]
      rw [hψ_eval a b c hab hac hbc, hψ_eval a b d hab had hbd,
        hψ_eval a c d hac had hcd, hψ_eval b c d hbc hbd hcd]
      ring
    rw [hfx, hHx, hU3_val]; ring
  let ψH : Triple n → ℝ := fun T => (1 / 2 : ℝ) * (ψ1 T - ψ_rest T)
  have hH_eq_U3 : H = U3 ψH := by
    ext x
    have h1 := hf2_decomp x
    have h2 := hψ1 x
    have hU : U3 ψH x = (1 / 2 : ℝ) * (U3 ψ1 x - U3 ψ_rest x) := by
      unfold U3; dsimp only [ψH]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun T _ => by split_ifs <;> ring)
    linarith
  -- 5. Combine spectral lower bound with quartic identity for final contradiction!
  have hspec : ((n : ℝ) - 6) * (∑ x : Vertex n, (H x) ^ 2) ≤ ∑ T : Triple n, (D3 H T) ^ 2 := by
    rw [hH_eq_U3]; exact norm_D3_ge_of_mem_range_U3 (by omega) ψH
  have hquart := quartic_identity (by omega) W hWsym hWdiag hWrow
  have hsumR : ∑ i : Fin n, R i = (n : ℝ) * R u0 := by
    have : ∑ i : Fin n, R i = ∑ _i : Fin n, R u0 := Finset.sum_congr rfl (fun i _ => hR_const i u0)
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsumR2 : ∑ i : Fin n, (R i) ^ 2 = (n : ℝ) * (R u0) ^ 2 := by
    have : ∑ i : Fin n, (R i) ^ 2 = ∑ _i : Fin n, (R u0) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by rw [hR_const i u0])
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnn_extra : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      if i ≠ j then ((∑ t : Fin n, W i t * W t j) - 2 * (W i j) ^ 2) ^ 2 else 0 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl))
  have hH_nn : 0 ≤ ∑ x : Vertex n, (H x) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hn11r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn11
  have hpos_rhs : 0 < (n : ℝ) * ((n : ℝ) - 10) / 2 * (R u0) ^ 2 :=
    mul_pos (div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)) (sq_pos_of_pos hR_pos)
  have h4le : 4 * (∑ x : Vertex n, (H x) ^ 2) ≤ ((n : ℝ) - 6) * (∑ x : Vertex n, (H x) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hH_nn
  have hupper : 4 * (∑ x : Vertex n, (H x) ^ 2) - ∑ T : Triple n, (D3 H T) ^ 2 ≤ 0 := by linarith
  dsimp only [H, R] at hquart hsumR hsumR2
  rw [hsumR, hsumR2] at hquart
  have hrew : ((n : ℝ) * ∑ j : Fin n, (W u0 j) ^ 2) ^ 2 / 2 -
      5 * ((n : ℝ) * (∑ j : Fin n, (W u0 j) ^ 2) ^ 2) =
      (n : ℝ) * ((n : ℝ) - 10) / 2 * (R u0) ^ 2 := by
    dsimp only [R]; ring
  rw [hrew] at hquart
  linarith [hquart, hnn_extra, hpos_rhs, hupper]

end Arxiv221011184

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2210_11184.main) :=
  Arxiv221011184.main_disproof


