import OMAStatements.S_mo_291868
import Mathlib

open OMA.S_mo_291868

private lemma construct_iff_patches (G : Type) [Group G] [Finite G] (k : ℕ) :
    Construct G k ↔ Patches G k := by
  classical
  constructor
  · rintro ⟨d, a, hfree⟩
    have : ∀ i : Fin k, CompactSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d i + 2))) 1) :=
      fun i => isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    have : CompactSpace (ProductSpheres d) := Pi.compactSpace
    letI : Fintype G := Fintype.ofFinite G
    have hloc : ∀ x : ProductSpheres d,
        ∃ W : Set (ProductSpheres d),
          IsOpen W ∧ x ∈ W ∧ ∀ g : G, g ≠ 1 → ∀ y ∈ W, a g y ∉ W := by
      intro x
      have hsep : ∀ g : G, g ≠ 1 →
          ∃ W : Set (ProductSpheres d),
            IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, a g y ∉ W := by
        intro g hg
        obtain ⟨U, V, hUo, hVo, hxU, hgxV, hdisj⟩ := t2_separation (hfree g hg x).symm
        refine ⟨U ∩ a g ⁻¹' V, hUo.inter (hVo.preimage (a g).continuous), ⟨hxU, hgxV⟩, ?_⟩
        intro y hy hgy
        exact Set.disjoint_left.mp hdisj hgy.1 hy.2
      choose Wg hWg using fun g : {g : G // g ≠ 1} => hsep g.1 g.2
      let W : Set (ProductSpheres d) := ⋂ g : {g : G // g ≠ 1}, Wg g
      refine ⟨W, isOpen_iInter_of_finite (fun g => (hWg g).1),
        Set.mem_iInter.mpr (fun g => (hWg g).2.1), ?_⟩
      intro g hg y hy hgy
      exact (hWg ⟨g, hg⟩).2.2 y (Set.mem_iInter.mp hy ⟨g, hg⟩) (Set.mem_iInter.mp hgy ⟨g, hg⟩)
    choose W hWo hWmem hWdisj using hloc
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo
      (fun x _ => Set.mem_iUnion.mpr ⟨x, hWmem x⟩)
    refine ⟨d, a, t.image W, ?_, ?_⟩
    · intro x
      have hx : x ∈ ⋃ i ∈ t, W i := ht (Set.mem_univ x)
      rw [Set.mem_iUnion₂] at hx
      rcases hx with ⟨x0, hx0, hxx0⟩
      exact ⟨W x0, Finset.mem_image_of_mem W hx0, hxx0⟩
    · intro U hU
      rcases Finset.mem_image.mp hU with ⟨x0, _, rfl⟩
      exact ⟨hWo x0, hWdisj x0⟩
  · rintro ⟨d, a, C, hcov, hopen⟩
    refine ⟨d, a, fun g hg x => ?_⟩
    rcases hcov x with ⟨U, hUC, hxU⟩
    intro hgx
    have hnot := (hopen U hUC).2 g hg x hxU
    rw [hgx] at hnot
    exact hnot hxU

theorem OMA.solution : type_of% @OMA.S_mo_291868.main := by
  refine ⟨construct_iff_patches, ?_⟩
  intro p hp _hp2 k _hk
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite (Elementary p (k + 1)) :=
    Finite.of_equiv (Fin (k + 1) → ZMod p) Multiplicative.ofAdd
  constructor
  · rintro ⟨G, _, _, ⟨e, he⟩, ⟨d, a, hfree⟩⟩
    refine (construct_iff_patches (Elementary p (k + 1)) k).mp ⟨d, a.comp e, ?_⟩
    intro g hg x
    have heg : e g ≠ 1 := fun h => hg (he (h.trans (map_one e).symm))
    exact hfree (e g) heg x
  · intro hP
    have hC := (construct_iff_patches (Elementary p (k + 1)) k).mpr hP
    exact ⟨Elementary p (k + 1), inferInstance, inferInstance,
      ⟨MonoidHom.id _, Function.injective_id⟩, hC⟩
