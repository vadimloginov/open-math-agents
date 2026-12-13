import OMAStatements.S_mo_227091
import Mathlib

-- Problem: mo-227091
-- Upstream: https://mathoverflow.net/questions/227091
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_227091

theorem OMA.solution : type_of% @OMA.S_mo_227091.main := by
  constructor
  · intro A B k θ σ μ t ha hb
    have dx (x : ℝ) : HasDerivAt (cirAnsatz A B t)
        (cirAnsatz A B t x * (-B t)) x := by
      unfold cirAnsatz
      simpa only [mul_one] using
        (((hasDerivAt_id' x).const_mul (B t)).const_sub (-A t)).exp
    have dxx (x : ℝ) : deriv (deriv (cirAnsatz A B t)) x =
        cirAnsatz A B t x * (-B t) * (-B t) := by
      rw [show deriv (cirAnsatz A B t) = fun y => cirAnsatz A B t y * (-B t)
        from funext fun y => (dx y).deriv]
      exact ((dx x).mul_const _).deriv
    have dt (x : ℝ) : deriv (fun s => cirAnsatz A B s x) t =
        cirAnsatz A B t x * (-deriv A t - deriv B t * x) :=
      (ha.hasDerivAt.neg.sub (hb.hasDerivAt.mul_const x)).exp.deriv
    simp only [dt, dxx, fun x => (dx x).deriv]
    constructor
    · intro h
      have eq (x : ℝ) : -deriv A t - deriv B t * x =
          k * (θ - x) * (-B t) + 1 / 2 * σ ^ 2 * x * (-B t) ^ 2 - μ * x := by
        apply mul_left_cancel₀ (show cirAnsatz A B t x ≠ 0 from Real.exp_ne_zero _)
        rw [h x]
        ring
      constructor <;> linarith only [eq 0, eq 1]
    · rintro ⟨h₁, h₂⟩ x
      rw [h₁, h₂]
      ring
  · intro k σ μ hp hn
    constructor
    · simp [cirB]
    intro t ht
    let g := Real.sqrt (k ^ 2 + 2 * σ ^ 2 * μ)
    have hg : 0 < g := Real.sqrt_pos.2 hp
    have gs : g ^ 2 = k ^ 2 + 2 * σ ^ 2 * μ := Real.sq_sqrt hp.le
    have hk : 0 ≤ g + k := by nlinarith
    have he : 0 ≤ Real.exp (g * t) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hg.le ht))
    have hd : (g + k) * (Real.exp (g * t) - 1) + 2 * g ≠ 0 :=
      ne_of_gt (by positivity)
    have de := (((hasDerivAt_id' t).const_mul g).exp.sub_const 1)
    have dh := (de.const_mul (2 * μ)).div
      ((de.const_mul (g + k)).add_const (2 * g)) hd
    apply dh.congr_deriv
    simp only [cirB, ← show g = Real.sqrt (k ^ 2 + 2 * σ ^ 2 * μ) from rfl, mul_one]
    field_simp
    linear_combination -μ * (Real.exp (g * t) - 1) ^ 2 * gs
