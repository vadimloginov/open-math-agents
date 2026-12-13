import OMAStatements.S_mo_214734
import Mathlib

-- Problem: mo-214734
-- Upstream: https://mathoverflow.net/questions/214734
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_214734

theorem OMA.solution : type_of% @OMA.S_mo_214734.main := by
  intro d F V x t pde unitGrad mixed diff
  have ht : (fun y => deriv (fun τ => F y τ) t) = (fun y => -V y t) := by
    funext y
    simp [pde y, unitGrad y]
  let g := fun (i : Fin d) (τ : ℝ) => partialSpace (fun y => F y τ) x i
  let v := fun i => partialSpace (fun y => V y t) x i
  have hg (i : Fin d) : HasDerivAt (g i) (-v i) t := by
    have h := mixed i
    rw [ht, show partialSpace (fun y => -V y t) x i = -v i from
      (diff i).hasDerivAt.neg.deriv] at h
    exact h
  have hs (i : Fin d) : HasDerivAt (fun τ => g i τ ^ 2) (-2 * (g i t * v i)) t := by
    simp only [pow_two]
    rw [show -2 * (g i t * v i) = -v i * g i t + g i t * -v i by ring]
    exact (hg i).mul (hg i)
  have h := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hs i)).const_mul (1 / 2 : ℝ)
  rw [← Finset.mul_sum, ← mul_assoc, show (1 / 2 : ℝ) * -2 = -1 by norm_num, neg_one_mul] at h
  exact ⟨h, (congrArg (· = 0) h.deriv).to_iff.trans neg_eq_zero⟩
