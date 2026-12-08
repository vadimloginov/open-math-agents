import OMAStatements.S_mo_281354
import Mathlib

-- Problem: mo-281354
-- Upstream: https://mathoverflow.net/questions/281354
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux281354

open Metric Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma laplacian_comp_sub (g : E → ℝ) (a : E) :
    Δ (fun z ↦ g (z - a)) = fun x ↦ (Δ g) (x - a) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  funext x
  simp only [iteratedFDeriv_comp_sub]

lemma iSup_laplacian_comp_sub (g : E → ℝ) (a : E) :
    (⨆ y, |(Δ (fun z ↦ g (z - a))) y|) = ⨆ z, |(Δ g) z| := by
  rw [laplacian_comp_sub]
  exact (Equiv.subRight a).surjective.iSup_comp (fun z ↦ |(Δ g) z|)

end OMA.Aux281354

open Metric Laplacian in
theorem OMA.solution : type_of% @OMA.S_mo_281354.main := by
  intro N _ c ρ _ f M _ hf K hK hKc
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  obtain ⟨x₀, hx₀K, hmin⟩ := hKc.exists_isMinOn hne
    (f := fun x ↦ ρ - dist x c) (by fun_prop)
  set m := ρ - dist x₀ c with hm
  have hmpos : 0 < m := by
    have := hK hx₀K
    rw [mem_ball] at this
    linarith
  set δ := m / 2 with hδ
  have hδpos : 0 < δ := by positivity
  let φ₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) :=
    { rIn := δ / 2, rOut := 3 * δ / 4, rIn_pos := by positivity,
      rIn_lt_rOut := by linarith }
  refine ⟨M * ⨆ z, |(Δ (⇑φ₀)) z|, fun x hx ↦ ?_⟩
  have hxm : m ≤ ρ - dist x c := hmin hx
  have hball : closedBall x δ ⊆ ball c ρ := by
    intro y hy
    rw [mem_closedBall] at hy
    rw [mem_ball]
    have := dist_triangle y x c
    linarith
  have key := hf x (hK hx) δ hδpos hball (δ / 2) (by positivity) (by linarith)
    (fun y ↦ φ₀ (y - x))
    ((φ₀.contDiff).comp (contDiff_id.sub contDiff_const))
    (fun y ↦ φ₀.nonneg' _)
    (by
      intro y hy
      have h1 := tsupport_comp_subset_preimage (⇑φ₀)
        (f := fun y : EuclideanSpace ℝ (Fin N) ↦ y - x) (by fun_prop) hy
      simp only [Set.mem_preimage, φ₀.tsupport_eq, mem_closedBall, dist_zero_right] at h1
      rw [mem_ball, dist_eq_norm]
      have : (3 * δ / 4 : ℝ) < δ := by linarith
      exact lt_of_le_of_lt h1 this)
    (by
      intro y hy
      apply φ₀.one_of_mem_closedBall
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact hy)
  rwa [OMA.Aux281354.iSup_laplacian_comp_sub] at key
