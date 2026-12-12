import OMAStatements.S_mo_271750
import Mathlib

-- Problem: mo-271750
-- Upstream: https://mathoverflow.net/questions/271750
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_271750

theorem OMA.solution : type_of% @OMA.S_mo_271750.main := by
  have formula (u v : Fin 4 → ℂ) :
      sympForm u v = u 0 * v 3 + u 1 * v 2 - u 2 * v 1 - u 3 * v 0 := by
    simp [sympForm, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sympJ]
    ring
  have alt (u : Fin 4 → ℂ) : sympForm u u = 0 := by rw [formula]; ring
  have nd (u : Fin 4 → ℂ) (h : ∀ v, sympForm u v = 0) : u = 0 := by
    have a := h (Pi.single 3 1)
    have b := h (Pi.single 2 1)
    have c := h (Pi.single 1 1)
    have d := h (Pi.single 0 1)
    simp [formula] at a b c d
    funext i
    fin_cases i <;> assumption
  refine ⟨?_, ?_, alt, nd, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sympJ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, sympJ]
  · intro V
    let B := Matrix.toBilin' sympJ
    have ev (u v : Fin 4 → ℂ) : B u v = sympForm u v :=
      Matrix.toBilin'_apply' _ _ _
    have ha : B.IsAlt := fun u => (ev u u).trans (alt u)
    have hn : B.Nondegenerate := by
      apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
      exact fun u h => nd u fun v => (ev u v).symm.trans (h v)
    have eq (W : Submodule ℂ (Fin 4 → ℂ)) : sympOrth W = B.orthogonal W := by
      ext v
      change (∀ u ∈ W, sympForm u v = 0) ↔ ∀ u ∈ W, B u v = 0
      simp only [ev]
    rw [eq V, eq]
    refine ⟨?_, LinearMap.BilinForm.orthogonal_orthogonal hn ha.isRefl V⟩
    have dim := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) V
    rw [hn.ker_eq_bot, inf_bot_eq] at dim
    simpa using dim
  · ext v
    constructor
    · intro h
      have a := h (Pi.single 0 1) (Submodule.subset_span (by simp))
      have b := h (Pi.single 1 1) (Submodule.subset_span (by simp))
      simp [formula] at a b
      refine Submodule.mem_span_pair.mpr ⟨v 0, v 1, ?_⟩
      funext i
      fin_cases i <;> simp [a, b]
    · intro hv u hu
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
      obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hu
      simp [formula]
