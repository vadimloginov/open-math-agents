import OMAStatements.S_mo_229315
import Mathlib

-- Problem: mo-229315
-- Upstream: https://mathoverflow.net/questions/229315
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_229315.main := by
  intro k _ _
  have nf : ∀ p : Option k, ¬ Module.Flat k[X] (k[X] ⧸ OMA.S_mo_229315.chartIdeal k p) := by
    intro p hf
    have hr : (X - C (p.getD 0) : k[X]) ∈ nonZeroDivisors k[X] :=
      mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero _)
    have h := Module.Flat.isSMulRegular_of_nonZeroDivisors
      (M := k[X] ⧸ OMA.S_mo_229315.chartIdeal k p) hr
    have h1 : (Ideal.Quotient.mk (OMA.S_mo_229315.chartIdeal k p) 1) = 0 := by
      apply h
      show _ • _ = _ • (0 : k[X] ⧸ OMA.S_mo_229315.chartIdeal k p)
      rw [smul_zero]
      change Ideal.Quotient.mk _ ((X - C (p.getD 0)) * 1) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      simp [OMA.S_mo_229315.chartIdeal, RingHom.mem_ker]
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1
    simp [OMA.S_mo_229315.chartIdeal, RingHom.mem_ker] at h1
  refine ⟨inferInstance, nf, ?_⟩
  rintro ⟨D, hD, hF⟩
  let s : (Option k →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun _ => (1 : ℤ))
  have hle : OMA.S_mo_229315.principalDivisors k ≤ LinearMap.ker s := by
    unfold OMA.S_mo_229315.principalDivisors
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp [s]
  have hs := hle hD
  rw [LinearMap.mem_ker] at hs
  by_cases h0 : D = 0
  · subst h0
    simp [s] at hs
  · obtain ⟨p, hp⟩ := Finsupp.ne_iff.mp h0
    exact nf p (hF p (by simpa using hp))
