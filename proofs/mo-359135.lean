import OMAStatements.S_mo_359135
import Mathlib

-- Problem: mo-359135
-- Upstream: https://mathoverflow.net/questions/359135
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_359135.main := by
  intro H _ _ A z hA hz
  have hp := abs_pos.mpr hz
  have formula (v : H) :
      inner ℂ v (A v - z • v) = inner ℂ v (A v) - z * ↑(‖v‖ ^ 2) := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      Complex.ofReal_pow]
    rfl
  have bound (v : H) : |z.im| * ‖v‖ ≤ ‖A v - z • v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    have h := (Complex.abs_im_le_norm (inner ℂ v (A v - z • v))).trans
      (norm_inner_le_norm v _)
    rw [formula] at h
    rw [Complex.sub_im, (hA v).1, zero_sub, abs_neg, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, abs_mul,
      abs_of_nonneg (sq_nonneg ‖v‖)] at h
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
    linarith
  refine ⟨bound, ?_, ?_⟩
  · intro v
    let r := ‖A v - z • v‖
    have hv : ‖v‖ ≤ r / |z.im| := (le_div_iff₀ hp).mpr (by
      rw [mul_comm]
      exact bound v)
    have h := (Complex.re_le_norm (inner ℂ v (A v - z • v))).trans
      (norm_inner_le_norm v _)
    rw [formula] at h
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at h
    calc
      _ ≤ ‖v‖ * r + z.re * ‖v‖ ^ 2 := sub_le_iff_le_add.mp h
      _ ≤ (r / |z.im|) * r + |z.re| * (r / |z.im|) ^ 2 := by
        have hr : 0 ≤ r := norm_nonneg _
        gcongr
        exact le_abs_self _
      _ = (1 / |z.im| + |z.re| / |z.im| ^ 2) * r ^ 2 := by
        field_simp
  · intro x y he
    change A x - z • x = A y - z • y at he
    have h := bound (x - y)
    rw [map_sub, smul_sub, sub_sub_sub_comm, he, sub_self, norm_zero] at h
    by_contra hn
    exact (mul_pos hp (norm_pos_iff.mpr (sub_ne_zero.mpr hn))).not_ge h
