import OMAStatements.S_mo_433491
import Mathlib

-- Problem: mo-433491
-- Upstream: https://mathoverflow.net/questions/433491
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_433491

theorem OMA.solution : type_of% @OMA.S_mo_433491.main := by
  intro n
  have anti : ∀ A B : AddSubgroup (EuclideanSpace ℝ (Fin n)),
      A ≤ B → polar B ≤ polar A := by
    intro A B h x hx y hy
    exact hx y (h hy)
  have incl : ∀ A : AddSubgroup (EuclideanSpace ℝ (Fin n)),
      A ≤ polar (polar A) := by
    intro A x hx y hy
    rw [real_inner_comm]
    exact hy x hx
  refine ⟨anti, incl, fun A => le_antisymm (anti _ _ (incl A)) (incl _), ?_⟩
  apply le_antisymm
  · intro x hx i
    have hi : EuclideanSpace.single i (1 : ℝ) ∈ intLattice n := by
      intro j
      by_cases h : i = j
      · exact ⟨1, by simp [h]⟩
      · exact ⟨0, by simp [Ne.symm h]⟩
    simpa [EuclideanSpace.inner_single_right] using hx _ hi
  · intro x hx y hy
    change ∀ i, ∃ k : ℤ, x i = (k : ℝ) at hx
    change ∀ i, ∃ k : ℤ, y i = (k : ℝ) at hy
    choose a ha using hx
    choose b hb using hy
    refine ⟨∑ i, b i * a i, ?_⟩
    simp [PiLp.inner_apply, ha, hb]
