import OMAStatements.S_mo_196022
import Mathlib

-- Problem: mo-196022
-- Upstream: https://mathoverflow.net/questions/196022
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_196022.main := by
  classical
  intro k K G _ _ _ _ _ n ρ₁ ρ₂ h
  obtain ⟨P, hp, hg⟩ := h
  let ι := Module.Free.ChooseBasisIndex k K
  let b : Module.Basis ι k K := Module.Free.chooseBasis k K
  let L : K →ₗ[k] MvPolynomial ι k := b.constr k MvPolynomial.X
  let A := P.map L
  let e : MvPolynomial ι k →ₐ[k] K := MvPolynomial.aeval b
  have he : e.toLinearMap.comp L = LinearMap.id := by
    apply b.ext
    intro i
    change e (L (b i)) = b i
    simp [L, e]
  have ha : e.toRingHom.mapMatrix A = P := by
    ext i j
    exact DFunLike.congr_fun he (P i j)
  have hn : A.det ≠ 0 := by
    intro hz
    apply hp.ne_zero
    rw [← ha, ← RingHom.map_det, hz, map_zero]
  obtain ⟨x, hx⟩ : ∃ x : ι → k, MvPolynomial.eval x A.det ≠ 0 := by
    by_contra! hzero
    apply hn
    apply MvPolynomial.funext
    intro x
    rw [hzero, map_zero]
  let f : K →ₗ[k] k := (MvPolynomial.aeval x).toLinearMap.comp L
  refine ⟨P.map f, isUnit_iff_ne_zero.mpr ?_, ?_⟩
  · rw [RingHom.map_det, RingHom.mapMatrix_apply] at hx
    simpa [A, Matrix.map_map, f, Function.comp_def, MvPolynomial.aeval_eq_eval] using hx
  intro g
  ext i j
  have ht := congrArg f (congrArg (fun M => M i j) (hg g))
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum] at ht ⊢
  have hr (a : K) (c : k) : f (a * algebraMap k K c) = f a * c := by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hl (a : K) (c : k) : f (algebraMap k K c * a) = c * f a := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  simpa only [hr, hl] using ht
