import OMAStatements.S_mo_316652
import Mathlib

-- Problem: mo-316652
-- Upstream: https://mathoverflow.net/questions/316652
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_316652.main := by
  constructor
  · intro V _ _ D γ hD hγ μ v hv he
    constructor
    · intro hz
      apply hv
      calc
        v = (γ.comp γ) v := by rw [hγ]; rfl
        _ = 0 := by rw [LinearMap.comp_apply, hz, map_zero]
    · have h := DFunLike.congr_fun hD v
      simpa only [LinearMap.comp_apply, LinearMap.neg_apply, he, map_smul, neg_smul] using h
  · intro A _ _ D γ hD hγ μ
    let u : Aˣ := ⟨γ, γ, hγ, hγ⟩
    have hs : spectrum ℂ (γ * D * γ) = spectrum ℂ D :=
      spectrum.units_conjugate (u := u)
    rw [mul_assoc, hD, mul_neg, ← mul_assoc, hγ, one_mul, ← spectrum.neg_eq] at hs
    change μ ∈ spectrum ℂ D ↔ μ ∈ (-spectrum ℂ D : Set ℂ)
    rw [hs]
