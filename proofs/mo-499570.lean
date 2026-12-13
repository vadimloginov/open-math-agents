import OMAStatements.S_mo_499570
import Mathlib

-- Problem: mo-499570
-- Upstream: https://mathoverflow.net/questions/499570
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_499570

open OMA.S_mo_499570

lemma unit_of_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (h : inner ℝ x x = 1) : ‖x‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg x]

noncomputable def rotate {n : ℕ} (t : ℝ) (p : Stiefel2 n) : Stiefel2 n :=
  ⟨(Real.cos t • p.val.1 + Real.sin t • p.val.2,
    (-Real.sin t) • p.val.1 + Real.cos t • p.val.2), by
    have h := p.property
    have h' := (real_inner_comm p.val.1 p.val.2).trans h.2.2
    refine ⟨unit_of_inner _ ?_, unit_of_inner _ ?_, ?_⟩
    all_goals
      simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq p.val.1,
        real_inner_self_eq_norm_sq p.val.2, h.1, h.2.1, h.2.2, h']
    · linear_combination Real.sin_sq_add_cos_sq t
    · linear_combination Real.sin_sq_add_cos_sq t
    · ring⟩

end OMA.Aux_mo_499570

open OMA.Aux_mo_499570 in
theorem OMA.solution : type_of% @OMA.S_mo_499570.main := by
  intro n
  refine ⟨{
    toFun := fun z => rotate ((z.1 : ℝ) * Real.pi) z.2
    continuous_toFun := by unfold rotate; fun_prop
    map_zero_left := ?_
    map_one_left := ?_
  }⟩
  · intro p
    apply Subtype.ext
    simp [rotate]
  · intro p
    apply Subtype.ext
    simp [rotate, OMA.S_mo_499570.antipodalMap]
