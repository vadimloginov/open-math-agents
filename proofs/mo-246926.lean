import OMAStatements.S_mo_246926
import Mathlib

-- Problem: mo-246926
-- Upstream: https://mathoverflow.net/questions/246926
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_246926.main := by
  constructor
  · intro G M _ _ _ _ x y S r hs hb hy g
    by_contra! h
    have hz : g⁻¹ • y ∈ S := by
      apply hb
      rw [Metric.mem_ball, ← dist_smul g, smul_inv_smul, dist_comm]
      exact h
    apply hy g
    intro k hk
    change k • y = y at hk
    have hf : (g⁻¹ * k * g) • x = x := by
      apply hs.2.2 _ _ hz
      rwa [mul_smul, smul_inv_smul, mul_smul, hk]
    change k • (g • x) = g • x
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at hf
    exact hf
  · rintro ⟨ε, he, hall⟩
    let x : ℂ := ↑(ε / 2)
    have hx : x ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    obtain ⟨S, hs, hb⟩ := hall x hx
    have hz : (0 : ℂ) ∈ S := by
      apply hb
      rw [Metric.mem_ball, dist_zero_left, show x = (↑(ε / 2) : ℂ) from rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos he)]
      exact half_lt_self he
    have hf : (-1 : Circle) • x = x :=
      hs.2.2 _ 0 hz (by simpa only [smul_zero] using hz)
    rw [Circle.smul_def, Circle.coe_neg, Circle.coe_one, smul_eq_mul, neg_one_mul] at hf
    exact hx (neg_eq_self.mp hf)
