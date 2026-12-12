import OMAStatements.S_mo_395914
import Mathlib

-- Problem: mo-395914
-- Upstream: https://mathoverflow.net/questions/395914
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open Polynomial Polynomial.Chebyshev

theorem OMA.solution : type_of% @OMA.S_mo_395914.main := by
  intro n hn
  have pell : T ℂ n ^ 2 - 1 = (X ^ 2 - 1) * U ℂ ((n : ℤ) - 1) ^ 2 := by
    apply Polynomial.funext
    intro x
    obtain ⟨t, rfl⟩ := Complex.cos_surjective x
    simp only [eval_sub, eval_pow, eval_one, eval_mul, eval_X, T_complex_cos]
    have h := U_complex_cos t ((n : ℤ) - 1)
    rw [Int.cast_sub, Int.cast_one, sub_add_cancel] at h
    rw [Complex.cos_sq', Complex.cos_sq', ← h]
    ring
  have crit (z : ℂ) : (T ℂ n).derivative.eval z = 0 ↔
      (U ℂ ((n : ℤ) - 1)).eval z = 0 := by
    have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [T_derivative_eq_U, h]
  refine ⟨pell, ?_, ?_, ?_⟩
  · intro z hz
    have h := congrArg (eval z) pell
    simp [(crit z).mp hz] at h
    exact sq_eq_one_iff.mp (sub_eq_zero.mp h)
  · intro z
    rw [crit]
    obtain _ | m := n
    · omega
    have hc : (U ℝ m).roots.card = (U ℝ m).natDegree := by
      rw [roots_U_real, ← Finset.card_def, Finset.card_image_of_injOn,
        Finset.card_range, natDegree_U_natCast]
      exact (Finset.range m).nodup_map_iff_injOn.mp (roots_U_real_nodup m)
    have hm := roots_map_of_injective_of_card_eq_natDegree
      (f := Complex.ofRealHom) Complex.ofReal_injective hc
    rw [map_U, roots_U_real] at hm
    rw [Nat.cast_succ, add_sub_cancel_right, ← IsRoot.def,
      ← mem_roots (U_ne_zero ℂ _ (by omega)), ← hm]
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_image, Finset.mem_range,
      Complex.ofRealHom_eq_coe]
    constructor
    · rintro ⟨x, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k+1, by omega, by omega, by simp⟩
    · rintro ⟨k, hk, hkn, rfl⟩
      obtain _ | k := k
      · omega
      exact ⟨_, ⟨k, by omega, rfl⟩, by simp⟩
  · intro k _ _
    have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Complex.ofReal_cos, T_complex_cos]
    push_cast
    rw [mul_div_cancel₀ _ h]
    exact_mod_cast Real.cos_nat_mul_pi k
