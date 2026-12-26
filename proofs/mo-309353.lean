import OMAStatements.S_mo_309353
import Mathlib

open OMA.S_mo_309353 Topology
open scoped InnerProductSpace

universe u v

private lemma tests_iff_covers {G : Type u} [Group G]
    {X Y : Type u} [MulAction G X] [MulAction G Y] (x : X) (y : Y) (F : Finset G) :
    Tests x y F ↔
      Covers (MulAction.stabilizer G x : Set G) (MulAction.stabilizer G y : Set G) F := by
  constructor
  · intro h g
    obtain ⟨f, hf, a, hax, hafy⟩ := h g
    refine ⟨f, hf, a, hax, f⁻¹ * a⁻¹ * g, ?_, by group⟩
    change (f⁻¹ * a⁻¹ * g) • y = y
    rw [mul_smul, mul_smul, ← hafy, inv_smul_smul, inv_smul_smul]
  · intro h g
    obtain ⟨f, hf, a, ha, b, hb, rfl⟩ := h g
    refine ⟨f, hf, a, ha, ?_⟩
    rw [mul_smul, mul_smul, (show b • y = y from hb)]

private lemma roelcke_iff_discretePairs (G : Type u) [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] : Roelcke G ↔ DiscretePairs G := by
  constructor
  · intro hR X Y _ _ x y hUx hUy
    let W : Set G := {a : G | a • x = x} ∩ {a : G | a • y = y}
    have hW : W ∈ 𝓝 (1 : G) := (hUx.inter hUy).mem_nhds ⟨one_smul G x, one_smul G y⟩
    obtain ⟨F, hCov⟩ := hR W hW
    refine ⟨F, (tests_iff_covers x y F).mpr fun g => ?_⟩
    obtain ⟨f, hf, a, ha, b, hb, rfl⟩ := hCov g
    exact ⟨f, hf, a, ha.1, b, hb.2, rfl⟩
  · intro hD W hW
    obtain ⟨U, hUW⟩ := NonarchimedeanGroup.is_nonarchimedean W hW
    let x₀ : G ⧸ (U : Subgroup G) := QuotientGroup.mk (1 : G)
    have hstab : {a : G | a • x₀ = x₀} = (U : Set G) := by
      ext a
      change (QuotientGroup.mk (a * 1) : G ⧸ (U : Subgroup G)) = QuotientGroup.mk 1 ↔
        a ∈ (U : Subgroup G)
      rw [mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff]
    have hopen : IsOpen {a : G | a • x₀ = x₀} := by
      rw [hstab]
      exact U.isOpen
    obtain ⟨F, hT⟩ := hD (G ⧸ (U : Subgroup G)) (G ⧸ (U : Subgroup G)) x₀ x₀ hopen hopen
    have hCov := (tests_iff_covers x₀ x₀ F).mp hT
    refine ⟨F, fun g => ?_⟩
    obtain ⟨f, hf, a, ha, b, hb, rfl⟩ := hCov g
    have haU : a ∈ (U : Set G) := by
      rw [← hstab]
      exact ha
    have hbU : b ∈ (U : Set G) := by
      rw [← hstab]
      exact hb
    exact ⟨f, hf, a, hUW haU, b, hUW hbU, rfl⟩

private lemma tests_imp_sampling {G : Type u} [Group G]
    {X Y : Type u} [MulAction G X] [MulAction G Y] (x : X) (y : Y) (F : Finset G) :
    Tests x y F → Sampling.{u, v} (MulAction.stabilizer G x) (MulAction.stabilizer G y) F := by
  intro hT E _ _ π ξ W hDense hV hU
  have hCov := (tests_iff_covers x y F).mp hT
  let L : W →ₗ[ℂ] (↥F → ℂ) :=
    { toFun := fun w f => ⟪π f.val ξ, (w : E)⟫_ℂ
      map_add' := fun w₁ w₂ => by
        ext f
        exact inner_add_right (π f.val ξ) (w₁ : E) (w₂ : E)
      map_smul' := fun c w => by
        ext f
        exact inner_smul_right (π f.val ξ) (w : E) c }
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hfg : ∀ g : G, ⟪(w : E), π g ξ⟫_ℂ = 0 := by
      intro g
      obtain ⟨f, hf, a, ha, b, hb, rfl⟩ := hCov g
      have h0 : ⟪π f ξ, (w : E)⟫_ℂ = 0 := congrFun hw ⟨f, hf⟩
      have h1 : ⟪π (a * f * b) ξ, (w : E)⟫_ℂ = 0 := by
        rw [map_mul, map_mul]
        change ⟪π a (π f (π b ξ)), (w : E)⟫_ℂ = 0
        rw [hV b hb, ← hU a ha w, (π a).inner_map_map, h0]
      rw [← inner_conj_symm, h1, map_zero]
    have hspan : ∀ z ∈ Submodule.span ℂ (Set.range fun g : G => π g ξ),
        innerSL ℂ (w : E) z = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨g, rfl⟩
        exact hfg g
      | zero => exact map_zero _
      | add z₁ z₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
      | smul c z _ h₁ => rw [map_smul, h₁, smul_zero]
    have hker_closed : IsClosed {z : E | innerSL ℂ (w : E) z = 0} :=
      isClosed_eq (innerSL ℂ (w : E)).continuous continuous_const
    have hcl : closure (Submodule.span ℂ (Set.range fun g : G => π g ξ) : Set E) ⊆
        {z : E | innerSL ℂ (w : E) z = 0} :=
      closure_minimal (fun z hz => hspan z hz) hker_closed
    have hww : ⟪(w : E), (w : E)⟫_ℂ = 0 := by
      have hmem := hcl (hDense (w : E))
      simpa using hmem
    exact Subtype.ext (inner_self_eq_zero.mp hww)
  have : Module.Finite ℂ W := Module.Finite.of_injective L hLinj
  refine ⟨⟨L, hLinj, fun _ _ => rfl⟩, inferInstance, ?_⟩
  have hle := LinearMap.finrank_le_finrank_of_injective hLinj
  simpa [Module.finrank_fin_fun] using hle

theorem OMA.solution : type_of% @OMA.S_mo_309353.main := by
  intro G _ _ _
  refine ⟨roelcke_iff_discretePairs G, fun X Y _ _ x y F => ?_⟩
  exact ⟨tests_iff_covers x y F, tests_imp_sampling x y F⟩
