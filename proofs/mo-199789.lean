import OMAStatements.S_mo_199789
import Mathlib

-- Problem: mo-199789
-- Upstream: https://mathoverflow.net/questions/199789
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_199789 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_199789.main := by
  intro n hn
  have hne : firstPontryagin n ≠ 0 := by
    intro h
    have he := congrArg (eval (fun _ : Fin n => (1 : ℝ))) h
    simp [firstPontryagin] at he
    omega
  have hz : eval (fun _ : Fin n => (0 : ℝ)) (firstPontryagin n) = 0 := by
    simp [firstPontryagin]
  have hi : isHyperoctahedralInvariant n (firstPontryagin n) := by
    constructor
    · intro σ
      simp only [firstPontryagin, map_sum, map_pow, rename_X]
      exact Equiv.sum_comp σ (fun i => (X i : MvPolynomial (Fin n) ℝ) ^ 2)
    · intro ε hε
      simp [firstPontryagin, mul_pow, ← map_pow C, hε]
  refine ⟨hne, hz, hi, ?_⟩
  intro S hS hinj
  apply hne
  apply hinj
  rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (hS _ hi hz)
