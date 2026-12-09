import OMAStatements.S_mo_139401
import Mathlib

-- Problem: mo-139401
-- Upstream: https://mathoverflow.net/questions/139401
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux139401
open OMA.S_mo_139401

theorem b_nonneg_of (b d : ℝ) (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ 2 * b * t + d) : 0 ≤ b := by
  by_contra hb
  push Not at hb
  have hd : 0 ≤ d := by simpa using h 0 le_rfl
  have := h ((d + 1) / (-b)) (div_nonneg (by linarith) (by linarith))
  have hb0 : b ≠ 0 := hb.ne
  have e : 2 * b * ((d + 1) / (-b)) = -2 * (d + 1) := by field_simp
  rw [e] at this
  linarith

theorem part1 (a b d : ℝ) : IsCopositive2 a b d ↔ 0 ≤ a ∧ 0 ≤ d ∧ 0 ≤ b + Real.sqrt (a * d) := by
  constructor
  · intro h
    have ha : 0 ≤ a := by simpa using h 1 0 (by norm_num) le_rfl
    have hd : 0 ≤ d := by simpa using h 0 1 le_rfl (by norm_num)
    refine ⟨ha, hd, ?_⟩
    rcases ha.eq_or_lt with ha0 | ha0
    · subst ha0
      have : 0 ≤ b := b_nonneg_of b d (fun t ht => by simpa using h t 1 ht (by norm_num))
      simpa using this
    rcases hd.eq_or_lt with hd0 | hd0
    · subst hd0
      have : 0 ≤ b := b_nonneg_of b a (fun t ht => by
        have := h 1 t (by norm_num) ht; nlinarith)
      simpa using this
    have hx := h (Real.sqrt d) (Real.sqrt a) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hd, Real.sq_sqrt ha] at hx
    have hsad : Real.sqrt (a * d) = Real.sqrt a * Real.sqrt d := Real.sqrt_mul ha d
    have hpos : 0 < Real.sqrt a * Real.sqrt d := by positivity
    rw [hsad]
    have hsq : (Real.sqrt a * Real.sqrt d) ^ 2 = a * d := by
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hd]
    nlinarith
  · rintro ⟨ha, hd, hb⟩ x y hx hy
    have hsad : Real.sqrt (a * d) = Real.sqrt a * Real.sqrt d := Real.sqrt_mul ha d
    rw [hsad] at hb
    have h1 := Real.sq_sqrt ha
    have h2 := Real.sq_sqrt hd
    have hxy : 0 ≤ x * y := mul_nonneg hx hy
    nlinarith [sq_nonneg (Real.sqrt a * x - Real.sqrt d * y), mul_nonneg hb hxy]

end OMA.Aux139401

open OMA.Aux139401 OMA.S_mo_139401 in
theorem OMA.solution : type_of% @OMA.S_mo_139401.main := by
  refine ⟨part1, ?_, ?_⟩
  · intro a₁ b₁ d₁ a₂ b₂ d₂ t h1 h2 ht
    refine ⟨fun x y hx hy => ?_, fun x y hx hy => ?_⟩
    · have := h1 x y hx hy; have := h2 x y hx hy; nlinarith
    · have := h1 x y hx hy; nlinarith [mul_nonneg ht this]
  · intro a₁ a₂ b₁ b₂ h1 h2 h3 h4
    simp only
    refine ⟨fun x y hx hy => by positivity, ?_⟩
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      have := Real.mul_self_sqrt (mul_nonneg h1.le h3.le)
      field_simp
      nlinarith
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have := Real.mul_self_sqrt (mul_nonneg h2.le h4.le)
      field_simp
      nlinarith
