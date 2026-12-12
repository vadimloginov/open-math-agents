import OMAStatements.S_mo_349251
import Mathlib

-- Problem: mo-349251
-- Upstream: https://mathoverflow.net/questions/349251
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_349251 Finsupp

namespace OMA.Aux_mo_349251

variable {k L : Type} [CommRing k] [LieRing L] [LieAlgebra k L]
variable (κ : L →ₗ[k] L →ₗ[k] k) (u v w : ℤ →₀ L)

lemma ca : loopCocycle κ (u + v) w = loopCocycle κ u w + loopCocycle κ v w := by
  unfold loopCocycle
  apply sum_add_index'
  · simp
  · intros
    simp [mul_add, ite_add_zero, sum_add]

lemma cb : loopCocycle κ w (u + v) = loopCocycle κ w u + loopCocycle κ w v := by
  unfold loopCocycle
  rw [← sum_add]
  congr 1
  funext m x
  apply sum_add_index'
  · simp
  · intros
    simp [mul_add, ite_add_zero]

lemma ba : loopBracket (u + v) w = loopBracket u w + loopBracket v w := by
  unfold loopBracket
  apply sum_add_index'
  · simp
  · intros
    simp [add_lie, single_add, sum_add]

lemma bb : loopBracket w (u + v) = loopBracket w u + loopBracket w v := by
  unfold loopBracket
  rw [← sum_add]
  congr 1
  funext m x
  apply sum_add_index'
  · simp
  · intros
    simp [lie_add, single_add]

lemma cs (m n : ℤ) (x y : L) : loopCocycle κ (single m x) (single n y) =
    if m + n = 0 then (m : k) * κ x y else 0 := by
  unfold loopCocycle
  rw [sum_single_index (by simp), sum_single_index (by simp)]

lemma bs (m n : ℤ) (x y : L) : loopBracket (single m x) (single n y) =
    single (m + n) ⁅x, y⁆ := by
  unfold loopBracket
  rw [sum_single_index (by simp), sum_single_index (by simp)]

omit [LieAlgebra k L] in
lemma extendZero (f : (ℤ →₀ L) → k) (ha : ∀ a b, f (a + b) = f a + f b)
    (hs : ∀ m x, f (single m x) = 0) : ∀ a, f a = 0 := by
  intro a
  induction a using Finsupp.induction with
  | zero => simpa using hs 0 0
  | single_add m x a _ _ ih => rw [ha, hs, ih, add_zero]

end OMA.Aux_mo_349251

open OMA.Aux_mo_349251

theorem OMA.solution : type_of% @OMA.S_mo_349251.main := by
  intro k L _ _ _ κ sym inv
  have skew : ∀ u v : ℤ →₀ L, loopCocycle κ u v + loopCocycle κ v u = 0 := by
    intro u v
    revert u
    apply extendZero
    · intros
      simp only [ca, cb]
      abel
    intro m x
    revert v
    apply extendZero
    · intros
      simp only [ca, cb]
      abel
    intro n y
    rw [cs, cs, sym y x, add_comm n m]
    by_cases h : m + n = 0
    · rw [if_pos h, if_pos h, ← add_mul, ← Int.cast_add, h, Int.cast_zero, zero_mul]
    · simp [h]
  constructor
  · intro u
    induction u using Finsupp.induction with
    | zero => simp [loopCocycle]
    | single_add m x a _ _ ih =>
      have d : loopCocycle κ (single m x) (single m x) = 0 := by
        rw [cs]
        split
        · have : m = 0 := by omega
          simp [this]
        · rfl
      rw [ca, cb, cb, d, ih, zero_add, add_zero, skew]
  · have cyc (x y z : L) : κ ⁅x, y⁆ z = κ ⁅y, z⁆ x := by
      have h := inv x z y
      rw [← lie_skew y x, map_neg, LinearMap.neg_apply, sym x] at h
      exact neg_add_eq_zero.mp h
    intro u v w
    revert u
    apply extendZero
    · intros
      simp only [ba, bb, ca, cb]
      abel
    intro m x
    revert v
    apply extendZero
    · intros
      simp only [ba, bb, ca, cb]
      abel
    intro n y
    revert w
    apply extendZero
    · intros
      simp only [ba, bb, ca, cb]
      abel
    intro p z
    simp only [bs, cs]
    rw [show n + p + m = m + n + p by omega, show p + m + n = m + n + p by omega,
      ← cyc x y z, cyc z x y]
    by_cases h : m + n + p = 0
    · simp only [if_pos h, ← add_mul, ← Int.cast_add]
      rw [show m + n + (n + p) + (p + m) = 0 by omega, Int.cast_zero, zero_mul]
    · simp [h]
