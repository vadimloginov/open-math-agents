import OMAStatements.S_mo_212523
import Mathlib

-- Problem: mo-212523
-- Upstream: https://mathoverflow.net/questions/212523
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux212523

open Finset

theorem sum_sym {M : Type*} [AddCommMonoid M] (f : ℤ → M) (n : ℕ) :
    ∑ m ∈ Icc (-(n : ℤ)) (n : ℤ), f m = f 0 + ∑ m ∈ Icc (1 : ℤ) n, (f m + f (-m)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)
        = insert (-((k : ℤ) + 1)) (insert ((k : ℤ) + 1) (Icc (-(k : ℤ)) k)) := by
      ext x; simp; omega
    have h2 : Icc (1 : ℤ) ((k + 1 : ℕ) : ℤ) = insert ((k : ℤ) + 1) (Icc (1 : ℤ) k) := by
      ext x; simp; omega
    rw [h1, h2, sum_insert (by simp; omega), sum_insert (by simp), sum_insert (by simp), ih]
    abel

end OMA.Aux212523

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_212523.main := by
  intro nmax U P a b hP hU hUa hU0 φ
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [OMA.Aux212523.sum_sym, Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  · simp [hU0]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [hU n m, hUa n m hm1, hP n m]
    have e1 : Complex.exp (((m : ℝ) * φ : ℝ) * Complex.I)
        = (Real.cos ((m : ℝ) * φ) : ℂ) + (Real.sin ((m : ℝ) * φ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have e2 : Complex.exp ((((-m : ℤ) : ℝ) * φ : ℝ) * Complex.I)
        = (Real.cos ((m : ℝ) * φ) : ℂ) - (Real.sin ((m : ℝ) * φ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      rw [neg_mul, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [e1, e2, map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat]
    generalize Real.cos ((m : ℝ) * φ) = c
    generalize Real.sin ((m : ℝ) * φ) = s
    apply Complex.ext <;> simp <;> ring
