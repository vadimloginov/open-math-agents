import OMAStatements.S_mo_57629
import Mathlib

-- Problem: mo-57629
-- Upstream: https://mathoverflow.net/questions/57629
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_57629.main := by
  intro n hn A
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (k : Fin n) :
      ∑ σ : Equiv.Perm (Fin n), A i (σ i) =
        ∑ σ : Equiv.Perm (Fin n), A i (σ k) := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap k i))
      (fun σ => A i (σ i)) (fun σ => A i (σ k)) ?_
    intro σ
    change A i (σ i) = A i (σ (Equiv.swap k i k))
    rw [Equiv.swap_apply_left]
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by positivity)
  calc
    _ = ∑ k : Fin n, ∑ σ : Equiv.Perm (Fin n), A i (σ k) := by
      simp only [← h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ _σ : Equiv.Perm (Fin n), ∑ j : Fin n, A i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ => Equiv.sum_comp σ (A i)
    _ = _ := by
      have hf : n.factorial = n * (n - 1).factorial := by
        simpa [Nat.sub_add_cancel hn] using Nat.factorial_succ (n - 1)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, hf, Nat.cast_mul, mul_assoc]
