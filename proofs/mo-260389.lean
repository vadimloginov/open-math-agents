import OMAStatements.S_mo_260389
import Mathlib

-- Problem: mo-260389
-- Upstream: https://mathoverflow.net/questions/260389
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_260389 ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_260389.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩
    constructor
    · rintro ⟨p, hp⟩
      simp only [cover, Prod.mk.injEq] at hp
      obtain ⟨h1, h2, h3⟩ := hp
      simp only; rw [← h1, ← h2, ← h3]; ring
    · intro h
      simp only at h
      by_cases ha : a = 0
      · subst ha
        have hc : c = 0 := by
          have : c ^ 2 = 0 := by rw [← h]; ring
          exact pow_eq_zero_iff (by norm_num) |>.mp this
        subst hc
        obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq b (by norm_num : 0 < 2)
        exact ⟨(0, x), by simp [cover, hx]⟩
      · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq a (by norm_num : 0 < 2)
        have hu0 : u ≠ 0 := by rintro rfl; apply ha; rw [← hu]; ring
        refine ⟨(u, c / u), ?_⟩
        simp only [cover, Prod.mk.injEq]
        refine ⟨hu, ?_, ?_⟩
        · field_simp
          rw [← h, ← hu]
        · field_simp
  · rintro ⟨u, v⟩ ⟨x, y⟩
    constructor
    · intro h
      simp only [cover, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with rfl | rfl <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with rfl | rfl
      · left; rfl
      · have : u * y = 0 := by linear_combination -h3 / 2
        rcases mul_eq_zero.mp this with rfl | rfl
        · right; simp
        · left; simp
      · have : x * v = 0 := by linear_combination -h3 / 2
        rcases mul_eq_zero.mp this with rfl | rfl
        · left; simp
        · right; simp
      · right; simp
    · rintro (h | h)
      · rw [h]
      · rw [h]; simp [cover]
  · rintro ⟨u, v⟩ hp ⟨A, B, C⟩ ⟨h1, h2⟩
    simp only [disc]
    simp only at h1 h2
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by rintro rfl; exact hp (by simp [hu])
      apply mul_left_cancel₀ hv
      linear_combination 2 * A * h2 - C * h1
    · apply mul_left_cancel₀ hu
      linear_combination 2 * B * h1 - C * h2
  · simp [disc, dc]
  · refine ⟨fun p => p.1 - conj p.2, fun z => (z / 2, -conj z / 2),
      fun q => ((1 - q.1 : ℂ) * q.2.1 + (q.1 : ℂ) * ((q.2.1 - conj q.2.2) / 2),
                (1 - q.1 : ℂ) * q.2.2 + (q.1 : ℂ) * (-conj (q.2.1 - conj q.2.2) / 2)),
      fun q => Complex.exp (Real.pi * q.1 * Complex.I) * q.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · fun_prop
    · fun_prop
    · fun_prop
    · fun_prop
    · intro z
      refine ⟨?_, ?_, ?_⟩
      · simp only [inside]
        simp [Complex.mul_re, Complex.div_re, Complex.div_im]
        nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      · simp only; rw [Complex.ext_iff]; simp [Complex.div_re, Complex.div_im]; constructor <;> ring
      · simp only [Prod.neg_mk]; simp; constructor <;> ring
    · rintro ⟨u, v⟩
      refine ⟨?_, ?_, ?_⟩
      · simp; ring
      · simp
      · simp
    · rintro t ⟨ht0, ht1⟩ ⟨u, v⟩ hin
      simp only [inside, size] at hin ⊢
      simp only [Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
        Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.div_re, Complex.div_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Prod.fst_neg, Prod.snd_neg, Prod.neg_mk, Prod.mk.injEq] at hin ⊢
      norm_num at hin ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | trivial
        | (simp only [and_self]; done)
        | (refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring_nf <;> trivial)
        | (refine ⟨?_, ?_⟩ <;> ring_nf <;> trivial)
        | linarith
        | nlinarith [mul_nonneg (sq_nonneg (1 - t)) (sub_nonneg.mpr hin),
            mul_nonneg (mul_nonneg ht0 (by linarith : (0:ℝ) ≤ 2 - t))
              (add_nonneg (sq_nonneg (u.re - v.re)) (sq_nonneg (u.im + v.im)))]
        | nlinarith [mul_nonneg (sq_nonneg (1 - t)) (add_nonneg (sq_nonneg (u.re + v.re)) (sq_nonneg (u.im - v.im)))]
        | nlinarith [sq_nonneg (u.re + v.re), sq_nonneg (u.im - v.im),
            sq_nonneg (u.re - v.re), sq_nonneg (u.im + v.im),
            mul_nonneg ht0 (sub_nonneg.mpr ht1), mul_nonneg ht0 ht0,
            mul_nonneg (mul_nonneg ht0 ht0) (add_nonneg (sq_nonneg (u.re + v.re)) (sq_nonneg (u.im - v.im))),
            mul_nonneg ht0 (add_nonneg (sq_nonneg (u.re + v.re)) (sq_nonneg (u.im - v.im))),
            sq_nonneg (1 - t)]
    · intro z
      refine ⟨?_, ?_, ?_⟩
      · simp
      · simp only [Complex.ofReal_one, mul_one]
        rw [Complex.exp_pi_mul_I]; ring
      · intro t
        rw [norm_mul, Complex.norm_exp]
        simp
