import OMAStatements.S_mo_183196
import Mathlib
-- ID: mo-183196
-- UTC: 2026-12-23T13:09:22Z
-- SHA: 4e42e5b2e494beac31fd92ab092beec46eea7932
-- Model: GPT-6

open OMA.S_mo_183196 MeasureTheory

-- It remains to construct a compact right inverse of I - L on the weak domain
-- and prove uniqueness for L u = ℓ(u) e, using e constant and ℓ the mean.
set_option maxHeartbeats 1500000 in
theorem OMA.partial_1 (X : S2 → E3) (T : L2S2 →L[ℝ] L2S2)
    (ℓ : L2S2 →L[ℝ] ℝ) (e : L2S2)
    (hc : IsCompactOperator T)
    (ht : ∀ f, T f ∈ H2Dom ∧ ∀ φ, IsSmoothOnS2 φ →
      inner ℝ (T f) (mkL2 (adjOp X φ)) = inner ℝ (T f - f) (mkL2 φ))
    (hu : ∀ u ∈ H2Dom, (∀ φ, IsSmoothOnS2 φ →
      inner ℝ u (mkL2 (adjOp X φ)) = inner ℝ (ℓ u • e) (mkL2 φ)) → u = 0) :
    FiniteDimensional ℝ (kerOp X) ∧ Module.finrank ℝ (kerOp X) ≤ 1 ∧
    FiniteDimensional ℝ (L2S2 ⧸ rangeOp X) ∧ Module.finrank ℝ (L2S2 ⧸ rangeOp X) ≤ 1 := by
  let k := ℓ.toLinearMap.comp (kerOp X).subtype
  have ki : Function.Injective k := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u h
    change ℓ (u : L2S2) = 0 at h
    apply Subtype.ext
    apply hu u u.property.1
    intro φ hφ
    rw [u.property.2 φ hφ, h, zero_smul, inner_zero_left]
  refine ⟨FiniteDimensional.of_injective k ki, ?_, ?_⟩
  · simpa using LinearMap.finrank_le_finrank_of_injective ki
  let S := T - (ℓ.smulRight e).comp T
  have hs : IsCompactOperator S := hc.sub (hc.clm_comp (ℓ.smulRight e))
  have hr : (1 : ℝ) ∈ resolventSet ℝ S := by
    rcases hs.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1:ℝ) ≠ 0) with h | h
    · obtain ⟨f, hf⟩ := h.exists_hasEigenvector
      have eq := hf.apply_eq_smul
      change T f - ℓ (T f) • e = (1:ℝ) • f at eq
      rw [one_smul] at eq
      have hz : T f = 0 := by
        apply hu _ (ht f).1
        intro φ hφ
        rw [(ht f).2 φ hφ, show T f - f = ℓ (T f) • e by
          exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp eq).trans (add_comm _ _))]
      rw [hz, map_zero, zero_smul, sub_zero] at eq
      exact (hf.2 eq.symm).elim
    · exact h
  rw [spectrum.mem_resolventSet_iff, ContinuousLinearMap.isUnit_iff_bijective] at hr
  let q := (rangeOp X).mkQ
  let a := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (q e)
  have ha : Function.Surjective a := by
    intro y
    obtain ⟨v, rfl⟩ := (rangeOp X).mkQ_surjective y
    obtain ⟨f, hf⟩ := hr.2 v
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.algebraMap_apply, one_smul] at hf
    change f - (T f - ℓ (T f) • e) = v at hf
    refine ⟨ℓ (T f), ?_⟩
    change ℓ (T f) • q e = q v
    rw [← map_smul]
    apply (Submodule.Quotient.eq (rangeOp X)).mpr
    rw [show ℓ (T f) • e - v = T f - f by rw [← hf]; abel]
    exact ⟨T f, ht f⟩
  exact ⟨FiniteDimensional.of_surjective a ha, by
    simpa using LinearMap.finrank_le_finrank_of_surjective ha⟩
