import OMAStatements.S_mo_315588
import Mathlib

-- Problem: mo-315588
-- Upstream: https://mathoverflow.net/questions/315588
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315588.main) := by
  intro h
  apply h
  refine ⟨Set.univ, Filter.univ_mem, fun p => p 0 * p 2 - p 1 ^ 2,
    fun p => p 2 ^ 3 - 2 * p 1 * p 2 * p 3 + p 0 * p 3 ^ 2, ?_, ?_, ?_⟩
  · intro x _
    have c : ∀ i : Fin 4, AnalyticAt ℂ (fun p : Fin 4 → ℂ => p i) x :=
      fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).analyticAt x
    exact ((c 0).mul (c 2)).sub ((c 1).pow 2)
  · intro x _
    have c : ∀ i : Fin 4, AnalyticAt ℂ (fun p : Fin 4 → ℂ => p i) x :=
      fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).analyticAt x
    exact ((((c 2).pow 3).sub (((analyticAt_const.mul (c 1)).mul (c 2)).mul (c 3))).add
      ((c 0).mul ((c 3).pow 2)))
  · intro p _
    simp only [OMA.S_mo_315588.wallSurface, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linear_combination p 3 * h2 - p 2 * h3⟩
    · rintro ⟨hF, hG⟩
      have ha : (p 0 * p 3 - p 1 * p 2) ^ 2 = 0 := by
        linear_combination p 0 * hG - p 2 ^ 2 * hF
      have hb : (p 1 * p 3 - p 2 ^ 2) ^ 2 = 0 := by
        linear_combination -(p 3) ^ 2 * hF + p 2 * hG
      exact ⟨hF, pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ha,
        pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hb⟩
