import OMAStatements.S_mo_162046
import Mathlib

-- Problem: mo-162046
-- Upstream: https://mathoverflow.net/questions/162046
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_162046

theorem OMA.solution : type_of% @OMA.S_mo_162046.main := by
  intro x y hx hy
  have dx (a b : ℝ) : ux a b = (4 / 3 : ℝ) * a ^ ((4 : ℝ) / 3 - 1) :=
    ((Real.hasDerivAt_rpow_const (x := a) (p := 4 / 3) (Or.inr (by norm_num))).sub_const
      (b ^ ((4 : ℝ) / 3))).deriv
  have dy (a b : ℝ) : uy a b = -((4 / 3 : ℝ) * b ^ ((4 : ℝ) / 3 - 1)) :=
    ((Real.hasDerivAt_rpow_const (x := b) (p := 4 / 3) (Or.inr (by norm_num))).const_sub
      (a ^ ((4 : ℝ) / 3))).deriv
  have d (a : ℝ) (ha : 0 < a) :=
    (Real.hasDerivAt_rpow_const (x := a) (p := 4 / 3 - 1) (Or.inl ha.ne')).const_mul
      (4 / 3 : ℝ)
  have cancel (a : ℝ) (ha : 0 < a) :
      (a ^ ((4 : ℝ) / 3 - 1)) ^ (2 : ℕ) * a ^ ((4 : ℝ) / 3 - 1 - 1) = 1 := by
    rw [sq, ← Real.rpow_add ha, ← Real.rpow_add ha]
    norm_num
  unfold uxx uxy uyy
  simp only [dx, dy]
  erw [(d x hx).deriv, (d y hy).neg.deriv, deriv_const]
  linear_combination 64 / 81 * cancel x hx - 64 / 81 * cancel y hy
