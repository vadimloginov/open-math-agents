import OMAStatements.S_mo_395553
import Mathlib

-- Problem: mo-395553
-- Upstream: https://mathoverflow.net/questions/395553
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_395553.main := by
  intro d
  refine ⟨?_, ?_, ?_⟩
  · intro R A _ _ _ I J e1 e2
    constructor
    · intro h
      have hle : I ≤ J := fun x hx => (Ideal.Quotient.eq_zero_iff_mem).1 (h x hx)
      let φ : (A ⧸ I) →ₗ[R] (A ⧸ J) := (Ideal.Quotient.factorₐ R hle).toLinearMap
      have hs : Function.Surjective φ := Ideal.Quotient.factor_surjective hle
      let ψ : (Fin d → R) →ₗ[R] (Fin d → R) := e2.toLinearMap ∘ₗ φ ∘ₗ e1.symm.toLinearMap
      have hψ : Function.Surjective ψ := by
        simp only [ψ, LinearMap.coe_comp, LinearEquiv.coe_coe]
        exact e2.surjective.comp (hs.comp e1.symm.surjective)
      have hi : Function.Injective ψ := OrzechProperty.injective_of_surjective_endomorphism ψ hψ
      have hφ : Function.Injective φ := by
        intro a b hab
        have : ψ (e1 a) = ψ (e1 b) := by simp [ψ, hab]
        exact e1.injective (hi this)
      apply le_antisymm hle
      intro x hx
      have : φ (Ideal.Quotient.mk I x) = φ 0 := by
        simp [φ, Ideal.Quotient.eq_zero_iff_mem.2 hx]
      exact Ideal.Quotient.eq_zero_iff_mem.1 (hφ this)
    · rintro rfl x hx
      exact Ideal.Quotient.eq_zero_iff_mem.2 hx
  · intro A _ g f hg
    refine ⟨fun x y => ⟨?_, ?_⟩, fun z => ⟨?_, ?_⟩⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, hg _ _ (by rw [mul_sub, hc]; ring)⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, by rw [← mul_sub, hc]; ring⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w, by simp⟩
    · rintro ⟨x, c, hc⟩
      exact ⟨x + f * c, by rw [mul_add, ← mul_assoc, ← hc]; ring⟩
  · intro B _ r hr
    have key : ∀ roots : Fin d → B, OMA.S_mo_395553.pushClass r roots =
        ∑ t ∈ Finset.univ.powersetCard (d-r), ∏ i ∈ t, roots i := by
      intro roots
      unfold OMA.S_mo_395553.pushClass
      rw [Finset.prod_X_add_C_coeff _ _ (by simpa using hr)]
      simp
    exact ⟨key, fun l diag => key _⟩
