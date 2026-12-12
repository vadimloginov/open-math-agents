import OMAStatements.S_mo_208854
import Mathlib

-- Problem: mo-208854
-- Upstream: https://mathoverflow.net/questions/208854
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_208854.main := by
  intro θ hθ ht r p
  have hd : 0 < 2 - θ := by linarith
  have hr : 1 / r = 1 - θ / 2 := by
    unfold r
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · unfold r p at *
    refine ⟨(lt_div_iff₀ hd).2 (by linarith), (div_lt_iff₀ hd).2 (by linarith),
      (lt_div_iff₀ hθ).2 (by linarith), by rw [hr]; ring, ?_⟩
    rw [hr]
    field_simp
    ring
  · intro k chi f fhat
    have hc (x y : Fin k → Bool) : |chi x y| = 1 := by
      unfold chi
      rw [Finset.abs_prod]
      apply Finset.prod_eq_one
      intro i _
      split <;> simp
    have orth (x b : Fin k → Bool) :
        ∑ y, chi x y * chi b y = if x = b then (2 : ℝ)^k else 0 := by
      let s (a t : Bool) : ℝ := if a && t then -1 else 1
      have bit (a c : Bool) : (∑ t, s a t * s c t) = if a = c then 2 else 0 := by
        cases a <;> cases c <;> norm_num [Fintype.sum_bool, s]
      unfold chi
      simp only [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (κ := fun _ : Fin k => Bool)
        (fun i t => s (x i) t * s (b i) t)]
      simp only [bit]
      split
      · subst b
        simp
      · rename_i h
        obtain ⟨i, hi⟩ := Function.ne_iff.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    have hf (q : (Fin k → Bool) × (Fin k → Bool)) : |f q| = 1 := hc _ _
    have h4 : (4 : ℝ)^k = (2^k : ℝ)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hh (ξ : (Fin k → Bool) × (Fin k → Bool)) : |fhat ξ| = ((2 : ℝ)^k)⁻¹ := by
      unfold fhat f
      rw [Fintype.sum_prod_type]
      simp only [mul_right_comm (chi _ _) (chi ξ.1 _) (chi ξ.2 _), ← Finset.sum_mul, orth,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [abs_mul, abs_mul, hc, abs_of_pos (by positivity), abs_of_pos (by positivity), h4]
      field_simp
    have card : (Fintype.card ((Fin k → Bool) × (Fin k → Bool)) : ℝ) = 4^k := by
      simp [h4, sq]
    simp only [hf, hh, Real.one_rpow, one_pow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card, mul_one, inv_mul_cancel₀ (by positivity : (4 : ℝ)^k ≠ 0)]
    refine ⟨trivial, ?_, ?_⟩
    · rw [h4, inv_pow, mul_inv_cancel₀ (by positivity)]
    · have hp : 0 < (2 : ℝ)^k := by positivity
      have rp : 0 < r := by unfold r; positivity
      rw [h4, Real.inv_rpow hp.le, Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) k (1 - θ)]
      rw [← Real.rpow_two, ← div_eq_mul_inv, ← Real.rpow_sub hp, ← Real.rpow_mul hp.le]
      congr 1
      rw [sub_mul, mul_one_div_cancel rp.ne', hr]
      ring
  · intro C
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C
      (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < 1 - θ))
    exact ⟨k, by rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]; exact hk⟩
