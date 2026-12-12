import OMAStatements.S_mo_497826
import Mathlib

-- Problem: mo-497826
-- Upstream: https://mathoverflow.net/questions/497826
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_497826.main := by
  intro G V _ _ _ _ _ _ ρ
  let μ := fun Φ : V => LinearMap.adjoint (ρ.flip Φ)
  have h (Φ : V) (ξ : G) (w : V) :
      inner ℝ ξ (μ Φ w) = inner ℝ (ρ ξ Φ) w :=
    LinearMap.adjoint_inner_right (ρ.flip Φ) ξ w
  refine ⟨μ, h, ?_, ?_, ?_, ?_⟩
  · intro Φ ν hn
    apply LinearMap.ext
    intro w
    exact ext_inner_left ℝ fun ξ => (hn ξ w).trans (h Φ ξ w).symm
  · intro Φ w α
    have d : HasDerivAt (fun t : ℝ => w + t • ρ α Φ) (ρ α Φ) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (ρ α Φ)).const_add w)
    rw [h, real_inner_comm]
    simpa [← mul_assoc] using d.norm_sq.const_mul (1 / 2 : ℝ)
  · intro U W intertwine Φ w
    apply ext_inner_left ℝ
    intro η
    obtain ⟨ξ, rfl⟩ := U.surjective η
    rw [h, intertwine, W.inner_map_map, U.inner_map_map, h]
  · intro skew Φ
    apply ext_inner_left ℝ
    intro ξ
    rw [h, inner_zero_right]
    have e := skew ξ Φ Φ
    rw [real_inner_comm (ρ ξ Φ)] at e
    linarith
