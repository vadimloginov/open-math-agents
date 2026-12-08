import OMAStatements.S_mo_463096
import Mathlib

-- Problem: mo-463096
-- Upstream: https://mathoverflow.net/questions/463096
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux463096

lemma pair (a b c d : ℝ)
    (h1 : a * (2 + b^2 + c^2 + d^2 + b^2*c^2*d^2) = 2 * (b + c + d))
    (h2 : b * (2 + a^2 + c^2 + d^2 + a^2*c^2*d^2) = 2 * (a + c + d)) :
    a = b ∨ a + b ≤ 1 := by
  by_cases hab : a = b
  · exact Or.inl hab
  right
  have key : (a - b) * ((a + b) * (2 + c^2 + d^2) - 2 * (c + d)) = 0 := by
    linear_combination a * h1 - b * h2
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have k2 : (a + b) * (2 + c^2 + d^2) = 2 * (c + d) := by
    have := (mul_eq_zero.mp key).resolve_left hne
    linarith
  by_contra hlt
  push Not at hlt
  have hpos : 0 < 2 + c^2 + d^2 := by positivity
  nlinarith [sq_nonneg (c - 1), sq_nonneg (d - 1), mul_lt_mul_of_pos_right hlt hpos]

lemma lt_bound (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hb1 : b < 1) (hc1 : c < 1) (hd1 : d < 1)
    (h1 : a * (2 + b^2 + c^2 + d^2 + b^2*c^2*d^2) = 2 * (b + c + d)) :
    2 * (b + c + d) < 6 * a := by
  have hb2 : b^2 < 1 := by nlinarith
  have hc2 : c^2 < 1 := by nlinarith
  have hd2 : d^2 < 1 := by nlinarith
  have hbc : b^2 * c^2 < 1 := by nlinarith [sq_nonneg b, sq_nonneg c]
  have hbcd : b^2 * c^2 * d^2 < 1 := by nlinarith [sq_nonneg d, mul_nonneg (sq_nonneg b) (sq_nonneg c)]
  have : 2 + b^2 + c^2 + d^2 + b^2*c^2*d^2 < 6 := by linarith
  nlinarith

lemma core (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h1 : a * (2 + b^2 + c^2 + d^2 + b^2*c^2*d^2) = 2 * (b + c + d))
    (h2 : b * (2 + a^2 + c^2 + d^2 + a^2*c^2*d^2) = 2 * (a + c + d))
    (h3 : c * (2 + a^2 + b^2 + d^2 + a^2*b^2*d^2) = 2 * (a + b + d))
    (h4 : d * (2 + a^2 + b^2 + c^2 + a^2*b^2*c^2) = 2 * (a + b + c)) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
  by_cases hall : a = b ∧ a = c ∧ a = d
  · obtain ⟨rfl, rfl, rfl⟩ := hall
    have e : a * (a^6 + 3 * a^2 - 4) = 0 := by linear_combination h1
    have e2 : a^6 + 3 * a^2 - 4 = 0 := (mul_eq_zero.mp e).resolve_left ha.ne'
    have e3 : (a^2 - 1) * (a^4 + a^2 + 4) = 0 := by linear_combination e2
    have e4 : a^2 - 1 = 0 := (mul_eq_zero.mp e3).resolve_right (by positivity)
    have : a = 1 := by nlinarith
    exact ⟨this, this, this, this⟩
  exfalso
  have pab := pair a b c d h1 h2
  have pac := pair a c b d (by linear_combination h1) (by linear_combination h3)
  have pad := pair a d b c (by linear_combination h1) (by linear_combination h4)
  have pbc := pair b c a d (by linear_combination h2) (by linear_combination h3)
  have pbd := pair b d a c (by linear_combination h2) (by linear_combination h4)
  have pcd := pair c d a b (by linear_combination h3) (by linear_combination h4)
  have ha1 : a < 1 := by
    by_contra h; push Not at h
    exact hall ⟨pab.resolve_right (by intro; linarith), pac.resolve_right (by intro; linarith),
      pad.resolve_right (by intro; linarith)⟩
  have hb1 : b < 1 := by
    by_contra h; push Not at h
    have e1 := pab.resolve_right (by intro; linarith)
    have e2 := pbc.resolve_right (by intro; linarith)
    have e3 := pbd.resolve_right (by intro; linarith)
    exact hall ⟨e1, e1.trans e2, e1.trans e3⟩
  have hc1 : c < 1 := by
    by_contra h; push Not at h
    have e1 := pac.resolve_right (by intro; linarith)
    have e2 := pbc.resolve_right (by intro; linarith)
    have e3 := pcd.resolve_right (by intro; linarith)
    exact hall ⟨e1.trans e2.symm, e1, e1.trans e3⟩
  have hd1 : d < 1 := by
    by_contra h; push Not at h
    have e1 := pad.resolve_right (by intro; linarith)
    have e2 := pbd.resolve_right (by intro; linarith)
    have e3 := pcd.resolve_right (by intro; linarith)
    exact hall ⟨e1.trans e2.symm, e1.trans e3.symm, e1⟩
  have l1 := lt_bound a b c d ha hb hc hd hb1 hc1 hd1 h1
  have l2 := lt_bound b a c d hb ha hc hd ha1 hc1 hd1 h2
  have l3 := lt_bound c a b d hc ha hb hd ha1 hb1 hd1 h3
  have l4 := lt_bound d a b c hd ha hb hc ha1 hb1 hc1 h4
  linarith

lemma conv (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : 2 + b^2 + c^2 + d^2 + b^2 * c^2 * d^2
        - 2 * (b^2 / (a * b) + c^2 / (a * c) + d^2 / (a * d)) = 0) :
    a * (2 + b^2 + c^2 + d^2 + b^2*c^2*d^2) = 2 * (b + c + d) := by
  have e1 : b^2 / (a * b) = b / a := by field_simp
  have e2 : c^2 / (a * c) = c / a := by field_simp
  have e3 : d^2 / (a * d) = d / a := by field_simp
  rw [e1, e2, e3] at h
  have : 2 * (b / a + c / a + d / a) * a = 2 * (b + c + d) := by field_simp
  have h' : 2 + b^2 + c^2 + d^2 + b^2 * c^2 * d^2 = 2 * (b / a + c / a + d / a) := by linarith
  rw [mul_comm, h', this]

end OMA.Aux463096

theorem OMA.solution : type_of% @OMA.S_mo_463096.main := by
  intro x₁ x₂ x₃ x₄
  constructor
  · rintro ⟨h1, h2, h3, h4, e1, e2, e3, e4⟩
    set a := Real.sqrt x₁ with ha_def
    set b := Real.sqrt x₂ with hb_def
    set c := Real.sqrt x₃ with hc_def
    set d := Real.sqrt x₄ with hd_def
    have ha : 0 < a := Real.sqrt_pos.mpr h1
    have hb : 0 < b := Real.sqrt_pos.mpr h2
    have hc : 0 < c := Real.sqrt_pos.mpr h3
    have hd : 0 < d := Real.sqrt_pos.mpr h4
    have hx1 : x₁ = a^2 := (Real.sq_sqrt h1.le).symm
    have hx2 : x₂ = b^2 := (Real.sq_sqrt h2.le).symm
    have hx3 : x₃ = c^2 := (Real.sq_sqrt h3.le).symm
    have hx4 : x₄ = d^2 := (Real.sq_sqrt h4.le).symm
    have s : ∀ u v : ℝ, 0 ≤ u → Real.sqrt (u * v) = Real.sqrt u * Real.sqrt v :=
      fun u v hu => Real.sqrt_mul hu v
    rw [s _ _ h1.le, s _ _ h1.le, s _ _ h1.le] at e1
    rw [s _ _ h1.le, s _ _ h2.le, s _ _ h2.le] at e2
    rw [s _ _ h1.le, s _ _ h2.le, s _ _ h3.le] at e3
    rw [s _ _ h1.le, s _ _ h2.le, s _ _ h3.le] at e4
    rw [← ha_def, ← hb_def, ← hc_def, ← hd_def] at e1 e2 e3 e4
    simp only [hx1, hx2, hx3, hx4] at e1 e2 e3 e4
    have f1 := OMA.Aux463096.conv a b c d ha hb hc hd e1
    have f2 := OMA.Aux463096.conv b a c d hb ha hc hd (by rw [mul_comm b a]; linarith)
    have f3 := OMA.Aux463096.conv c a b d hc ha hb hd (by rw [mul_comm c a, mul_comm c b]; linarith)
    have f4 := OMA.Aux463096.conv d a b c hd ha hb hc
      (by rw [mul_comm d a, mul_comm d b, mul_comm d c]; linarith)
    obtain ⟨r1, r2, r3, r4⟩ := OMA.Aux463096.core a b c d ha hb hc hd f1 f2 f3 f4
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hx1, r1]; norm_num
    · rw [hx2, r2]; norm_num
    · rw [hx3, r3]; norm_num
    · rw [hx4, r4]; norm_num
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num
