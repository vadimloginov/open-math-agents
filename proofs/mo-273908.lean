import OMAStatements.S_mo_273908
import Mathlib

-- Problem: mo-273908
-- Upstream: https://mathoverflow.net/questions/273908
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_273908.main := by
  constructor
  · intro E _ _ n p A B hn hp
    have h : HasDerivAt (fun t : ℝ => A + t • B) B 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const B).const_add A
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hd := ((h.norm_sq.const_add (n : ℝ)).rpow_const (p := p / 2)
      (Or.inl (by positivity))).const_mul (1 / p)
    simp only [zero_smul, add_zero] at hd
    convert! hd using 1
    field_simp
  · intro E _ _ x w hx
    constructor
    · intro h
      have hv : inner ℝ x (w - inner ℝ w x • x) = 0 := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hx, real_inner_comm x w]
        ring
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [inner_sub_left, real_inner_smul_left, hv, h _ hv, mul_zero, sub_zero]
    · intro h v hv
      rw [h, real_inner_smul_left, hv, mul_zero]
