import OMAStatements.S_mo_237222
import Mathlib

-- Problem: mo-237222
-- Upstream: https://mathoverflow.net/questions/237222
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_237222.main := by
  intro n k f V
  constructor
  · unfold V
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (MvPolynomial.continuous_eval (f i))
  · intro hf x hx y hy r s hr hs hrs i
    obtain ⟨c, a, ha⟩ := hf i
    have h := add_nonneg (mul_nonneg hr (hx i)) (mul_nonneg hs (hy i))
    apply le_of_le_of_eq h
    symm
    simp only [ha, map_add, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_add r c, mul_add s c, Finset.mul_sum, Finset.mul_sum]
    rw [show (∑ j, a j * (r * x j + s * y j)) =
        ∑ j, (r * (a j * x j) + s * (a j * y j)) from
          Finset.sum_congr rfl fun j _ => by ring, Finset.sum_add_distrib]
    linear_combination -c * hrs
