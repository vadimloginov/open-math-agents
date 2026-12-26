import OMAStatements.S_arxiv_2610_33990
import Mathlib

-- ID: arxiv-2610.33990
-- UTC: 2026-12-26T13:55:19Z
-- SHA: 9af837fe45428584006e51719a24d6ce5fa8f8e9
-- Model: unknown
-- Completing the square in c gives a binary norm form for each fixed
-- (a,b,d,e). On the generic stratum the fine condition asks for a second
-- value represented by the same norm form. Uniform counting estimates
-- with the height, primitivity and resultant restrictions remain open.

theorem OMA.partial_1 (a b c d e f : ℚ) (ha : a ≠ 0) :
    (f ^ 2 = a ^ 3 * b ^ 3 / 108 - a ^ 3 * c ^ 2 / 18 - a * b ^ 2 * d ^ 2 / 24 -
      c * d ^ 3 / 6 + a * c * d * e / 2 + b * d ^ 2 * e / 4 - a * b * e ^ 2 / 4 - e ^ 3 / 2) ↔
    (2*a^3*c + 3*d^3 - 9*a*d*e)^2 + 2*a*(6*a*f)^2 =
      (a^2*b + 3*a*e - 3*d^2)^2 * (2*a^2*b/3 - 4*a*e + d^2) := by
  constructor
  · intro h
    linear_combination 72*a^3*h
  · intro h
    apply mul_left_cancel₀ (show (72:ℚ)*a^3 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
    linear_combination h

theorem OMA.partial_2 (a m : ℚ) (ha : a ≠ 0) :
    (∃ u v w : ℚ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧ u^2 = -m*v^2 + (-2*a)*w^2) ↔
    ∃ x y : ℚ, x^2 + 2*a*y^2 = -m := by
  constructor
  · rintro ⟨u,v,w,hn,h⟩
    by_cases hv : v = 0
    · subst v
      have hw : w ≠ 0 := by
        intro he
        subst w
        simp at h
        simp [h] at hn
      refine ⟨(1-m)/2, w*(1+m)/(2*u), ?_⟩
      have hu : u ≠ 0 := by
        intro hz
        subst u
        simp [ha,hw] at h
      field_simp
      linear_combination (1+m)^2 * h
    · refine ⟨u/v,w/v,?_⟩
      field_simp
      linear_combination h
  · rintro ⟨x,y,h⟩
    exact ⟨x,1,y,Or.inr (Or.inl one_ne_zero),by linear_combination h⟩

