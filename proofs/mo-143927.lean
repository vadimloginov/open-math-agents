import OMAStatements.S_mo_143927
import Mathlib

-- Problem: mo-143927
-- Upstream: https://mathoverflow.net/questions/143927
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143927.main) := by
  intro h
  obtain ⟨a, ha⟩ := h 1 le_rfl (MvPolynomial.X 0 ^ 2)
    ⟨fun _ _ => 1, by simp [pow_two]⟩
  have he := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (1 : ℤ))) ha
  simp only [map_pow, MvPolynomial.eval_X, one_pow, map_neg] at he
  exact (not_le_of_gt one_pos) (he.trans_le (neg_nonpos.mpr (sq_nonneg _)))
