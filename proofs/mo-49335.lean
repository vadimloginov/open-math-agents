import OMAStatements.S_mo_49335
import Mathlib

-- Problem: mo-49335
-- Upstream: https://mathoverflow.net/questions/49335
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open UniformSpace


theorem OMA.solution : type_of% @OMA.S_mo_49335.main := by
  intro G V _ _ _ ρ
  let F (e : V ≃ₗᵢ[ℝ] V) := Completion.map (⇑e)
  have hc (e : V ≃ₗᵢ[ℝ] V) : Continuous (F e) := Completion.continuous_map
  have he (e : V ≃ₗᵢ[ℝ] V) (x : V) : F e x = ↑(e x) :=
    Completion.map_coe e.isometry.uniformContinuous x
  have hi (e : V ≃ₗᵢ[ℝ] V) : Function.LeftInverse (F e.symm) (F e) := by
    intro x
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq ((hc _).comp (hc _)) continuous_id
    | ih x => rw [he, he, e.symm_apply_apply]
  let L (e : V ≃ₗᵢ[ℝ] V) : Completion V ≃ₗᵢ[ℝ] Completion V :=
    { toFun := F e
      invFun := F e.symm
      left_inv := hi e
      right_inv := hi e.symm
      map_add' := by
        intro x y
        induction x, y using Completion.induction_on₂ with
        | hp => exact isClosed_eq ((hc e).comp (continuous_fst.add continuous_snd))
                    (((hc e).comp continuous_fst).add ((hc e).comp continuous_snd))
        | ih x y => rw [← Completion.coe_add, he, he, he, map_add, Completion.coe_add]
      map_smul' := by
        intro c x
        change F e (c • x) = c • F e x
        induction x using Completion.induction_on with
        | hp => exact isClosed_eq ((hc e).comp (continuous_id.const_smul c))
                    ((hc e).const_smul c)
        | ih x => rw [← Completion.coe_smul, he, he, map_smul, Completion.coe_smul]
      norm_map' := by
        intro x
        change ‖F e x‖ = ‖x‖
        induction x using Completion.induction_on with
        | hp => exact isClosed_eq (hc e).norm continuous_id.norm
        | ih x => rw [he, Completion.norm_coe, Completion.norm_coe, e.norm_map] }
  have lext (a b : Completion V ≃ₗᵢ[ℝ] Completion V)
      (h : ∀ x : V, a x = b x) : a = b :=
    LinearIsometryEquiv.ext (congrFun (Completion.ext a.continuous b.continuous h))
  let R : G →* (Completion V ≃ₗᵢ[ℝ] Completion V) :=
    { toFun := fun g => L (ρ g)
      map_one' := by
        apply lext
        intro x
        change F (ρ 1) x = (x : Completion V)
        rw [he, map_one]
        rfl
      map_mul' := by
        intro g h
        apply lext
        intro x
        change F (ρ (g * h)) x = F (ρ g) (F (ρ h) x)
        rw [he, he, he, map_mul]
        rfl }
  refine ⟨R, fun g => he (ρ g), ?_⟩
  intro S hs
  apply MonoidHom.ext
  intro g
  exact lext _ _ fun x => (hs g x).trans (he (ρ g) x).symm
