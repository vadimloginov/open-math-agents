import OMAStatements.S_mo_136266
import Mathlib

-- Problem: mo-136266
-- Upstream: https://mathoverflow.net/questions/136266
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_136266

theorem OMA.solution : type_of% @OMA.S_mo_136266.main := by
  constructor
  · intro K V _ _ _
    infer_instance
  intro K _
  constructor
  · intro f
    refine ⟨fun i => (f i)⁻¹, ?_⟩
    funext i
    exact mul_inv_mul_cancel (f i)
  rintro ⟨s, hs⟩
  let q := (finSuppIdeal K).mkQ
  have zero_iff (x : ℕ → K) : q x = 0 ↔ (Function.support x).Finite :=
    Submodule.Quotient.mk_eq_zero _
  have hz : s (q 1) = 0 := by
    funext i
    let e : ℕ → K := fun j => if j = i then 1 else 0
    have he : q e = 0 := by
      apply (zero_iff e).2
      apply (Set.finite_singleton i).subset
      intro j hj
      by_contra h
      exact hj (if_neg h)
    have h : e • s (q 1) = 0 := by
      rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, he, map_zero]
    simpa [e] using congrFun h i
  have h1 : q (s (q 1)) = q 1 := LinearMap.congr_fun hs (q 1)
  rw [hz, map_zero] at h1
  have hf := (zero_iff 1).1 h1.symm
  exact Set.infinite_univ (by simpa using hf : (Set.univ : Set ℕ).Finite)
