import OMAStatements.S_mo_281308
import Mathlib

-- Problem: mo-281308
-- Upstream: https://mathoverflow.net/questions/281308
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Matrix OMA.S_mo_281308

theorem OMA.solution : type_of% @OMA.S_mo_281308.main := by
  intro K I _ _ _ _ n w F J ρ hF hJ hg hn
  let A := graded w F
  have h : ∀ v ∈ fixedSpace ρ, A.mulVecLin v ∈ fixedSpace ρ := by
    intro v hv i
    obtain ⟨j, hj⟩ := hn i
    change ρ i *ᵥ (graded w F *ᵥ v) = graded w F *ᵥ v
    rw [mulVec_mulVec, hj, ← mulVec_mulVec, hv j]
  refine ⟨h, ?_⟩
  have ht (i : I) : (F * J i).trace = (A * ρ i).trace := by
    rw [← hg i]
    apply Finset.sum_congr rfl
    intro a _
    simp only [diag_apply, mul_apply, A, graded, of_apply]
    apply Finset.sum_congr rfl
    intro b _
    rcases lt_trichotomy (w a) (w b) with hab | hab | hab
    · simp [hJ i b a hab]
    · simp [hab]
    · simp [hF a b hab]
  let P := (Fintype.card I : K)⁻¹ • ∑ i, ρ i
  have hp (v : Fin n → K) : P.mulVecLin v ∈ fixedSpace ρ := by
    intro i
    rw [mulVecLin_apply, mulVec_mulVec]
    have he : ρ i * P = P := by
      unfold P
      rw [mul_smul_comm, Finset.mul_sum]
      simp only [← map_mul]
      exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft i) ρ)
    rw [he]
  have hid (v : fixedSpace ρ) : P.mulVecLin v.val = v.val := by
    unfold P
    rw [mulVecLin_apply, smul_mulVec, sum_mulVec]
    have hv : ∀ i, ρ i *ᵥ v.val = v.val := v.property
    simp only [hv, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K]
    exact inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero) _
  let g := (A.mulVecLin.restrict h).comp (P.mulVecLin.codRestrict _ hp)
  have he : A.mulVecLin.restrict h = g.comp (fixedSpace ρ).subtype := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change A.mulVecLin v.val = A.mulVecLin (P.mulVecLin v.val)
    rw [hid]
  have hs : LinearMap.trace K _ (A.mulVecLin.restrict h) =
      (Fintype.card I : K)⁻¹ * ∑ i, (F * J i).trace := by
    rw [he, LinearMap.trace_comp_comm']
    change LinearMap.trace K _ (A.mulVecLin.comp P.mulVecLin) = _
    rw [← mulVecLin_mul, ← toLin'_apply', trace_toLin'_eq]
    unfold P
    rw [mul_smul_comm, Finset.mul_sum, trace_smul, trace_sum, smul_eq_mul]
    simp only [ht]
  refine ⟨hs, ht, ?_⟩
  intro hi
  have ht' (i : I) : (F * J i).trace = F.trace := by
    rw [ht, hi, mul_one]
    simp [A, trace, graded]
  have hs' : LinearMap.trace K _ (A.mulVecLin.restrict h) = F.trace := by
    rw [hs]
    simp only [ht', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero) _
  exact ⟨hs', fun i => (ht' i).trans hs'.symm⟩
