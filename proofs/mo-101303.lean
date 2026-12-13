import OMAStatements.S_mo_101303
import Mathlib

-- Problem: mo-101303
-- Upstream: https://mathoverflow.net/questions/101303
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped Topology


open OMA.S_mo_101303 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101303.main) := by
  intro h
  have hF : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, -, h3⟩ := h 2
  let χ : GL2Padic 2 → ℂ := fun g =>
    ((‖((g : Matrix (Fin 2) (Fin 2) ℚ_[2])).det‖ : ℝ) : ℂ)
  have hχ1 : χ 1 = 1 := by simp [χ]
  have hχm : ∀ a b, χ (a * b) = χ a * χ b := by
    intro a b
    simp [χ, Matrix.det_mul]
  let π : GL2Padic 2 →* (ℂ →L[ℂ] ℂ) :=
    { toFun := fun g => χ g • ContinuousLinearMap.id ℂ ℂ
      map_one' := by
        rw [hχ1, one_smul]
        rfl
      map_mul' := fun a b => by
        rw [hχm]
        ext
        simp [mul_smul] }
  have hcont : ∀ v : ℂ, Continuous (fun g : GL2Padic 2 => π g v) := by
    intro v
    have : Continuous χ :=
      Complex.continuous_ofReal.comp (continuous_norm.comp (Units.continuous_val.matrix_det))
    exact this.smul continuous_const
  obtain ⟨R, T, hT⟩ := h3
    { H := ℂ
      π := π
      isStronglyContinuous := hcont
      isHilbertIrred := fun W _ _ => Ideal.eq_bot_or_top W }
  obtain ⟨v, hv⟩ := exists_ne (0 : R.V)
  let A : Matrix (Fin 2) (Fin 2) ℚ_[2] := Matrix.diagonal ![(2 : ℚ_[2]), 1]
  have hA : A.det = 2 := by
    simp [A, Matrix.det_diagonal, Fin.prod_univ_two]
  have hAu : IsUnit A.det := by
    rw [hA]
    exact isUnit_iff_ne_zero.mpr two_ne_zero
  let g : GL2Padic 2 := A.nonsingInvUnit hAu
  have hg : χ g = ((‖(2 : ℚ_[2])‖ : ℝ) : ℂ) := by
    show ((‖A.det‖ : ℝ) : ℂ) = _
    rw [hA]
  have key : UniformSpace.Completion.map (fun w => R.ρ g w) (v : UniformSpace.Completion R.V)
      = ((R.ρ g v : R.V) : UniformSpace.Completion R.V) :=
    UniformSpace.Completion.map_coe
      (LinearIsometry.isometry ⟨R.ρ g, R.isUnitary g⟩).uniformContinuous v
  have h1 := hT g (v : UniformSpace.Completion R.V)
  change T (UniformSpace.Completion.map (fun w => R.ρ g w) (v : UniformSpace.Completion R.V))
    = χ g • T (v : UniformSpace.Completion R.V) at h1
  rw [key, ← map_smul, ← UniformSpace.Completion.coe_smul] at h1
  have h2 := UniformSpace.Completion.coe_injective R.V (T.injective h1)
  have h4 := R.isUnitary g v
  rw [h2, norm_smul, hg] at h4
  have hn : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
    have := Padic.norm_p (p := 2)
    exact_mod_cast this
  rw [Complex.norm_real, norm_norm, hn] at h4
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h5 : (2 : ℝ)⁻¹ = 1 := mul_right_cancel₀ hv' (h4.trans (one_mul _).symm)
  norm_num at h5
