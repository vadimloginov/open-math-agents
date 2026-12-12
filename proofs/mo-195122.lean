import OMAStatements.S_mo_195122
import Mathlib

-- Problem: mo-195122
-- Upstream: https://mathoverflow.net/questions/195122
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_195122.main := by
  constructor
  · intro a c u v q hu hv
    let p := 1 - c
    let f := fun z : ℝ => z ^ p
    let g := fun z : ℝ => p * z ^ (p - 1)
    let k := fun z : ℝ => p * ((p - 1) * z ^ (p - 1 - 1))
    have hf (z : ℝ) (hz : z > 0) : HasDerivAt f (g z) z :=
      Real.hasDerivAt_rpow_const (Or.inl hz.ne')
    have hg (z : ℝ) (hz : z > 0) : HasDerivAt g (k z) z :=
      (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hz.ne')).const_mul p
    refine ⟨fun z => g z * u z + f z * v z,
      fun z => k z * u z + g z * v z + (g z * v z + f z * q z), ?_, ?_, ?_⟩
    · intro z hz
      exact (hf z hz).mul (hu z hz)
    · intro z hz
      exact ((hg z hz).mul (hu z hz)).add ((hf z hz).mul (hv z hz))
    · intro z hz
      dsimp [k, g, f]
      rw [Real.rpow_sub_one hz.ne', Real.rpow_sub_one hz.ne']
      unfold p
      field_simp
      ring
  · decide
