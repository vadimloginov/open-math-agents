import OMAStatements.S_mo_339089
import Mathlib

-- Problem: mo-339089
-- Upstream: https://mathoverflow.net/questions/339089
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_339089.main := by
  intro E _ _
  refine ⟨SeparationQuotient.norm_mk, fun _ => norm_eq_zero, ?_,
    isClosed_eq continuous_norm continuous_const, ?_⟩
  · intro x y
    rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, dist_eq_norm]
  intro F _ _ f C _ hf
  have hz : ∀ x, ‖x‖ = 0 → f x = 0 := by
    intro x hx
    apply norm_le_zero_iff.mp
    simpa [hx] using hf x
  let g : SeparationQuotient E →ₗ[ℝ] F :=
    { toFun := SeparationQuotient.lift f
        (SeparationQuotient.apply_eq_apply_of_inseparable f hz)
      map_add' := by
        intro p q
        obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
        obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
        exact map_add f x y
      map_smul' := by
        intro a q
        obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
        exact map_smul f a x }
  refine ⟨g, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · intro q
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    exact hf x
  · intro h hh
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    exact hh.1 x
