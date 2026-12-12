import OMAStatements.S_mo_59448
import Mathlib

-- Problem: mo-59448
-- Upstream: https://mathoverflow.net/questions/59448
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_59448

lemma invert {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Submodule ℝ H} {A : D →ₗ[ℝ] H} {T : H →ₗ[ℝ] H}
    (hTD : ∀ x : H, T x ∈ D) (hinj : Function.Injective T)
    (hA : ∀ x : H, A ⟨T x, hTD x⟩ = x)
    {v : H} {μ : ℝ} (hv : v ≠ 0) (he : T v = μ • v) :
    μ ≠ 0 ∧ ∃ (hi : v ∈ D), A ⟨v, hi⟩ = μ⁻¹ • v := by
  have hm : μ ≠ 0 := by
    intro hz
    apply hv
    apply hinj
    rw [he, hz, zero_smul, map_zero]
  have ht : T (μ⁻¹ • v) = v := by
    rw [map_smul, he, inv_smul_smul₀ hm]
  refine ⟨hm, ht ▸ hTD (μ⁻¹ • v), ?_⟩
  exact (congrArg A (Subtype.ext ht.symm)).trans (hA (μ⁻¹ • v))

end OMA.Aux_mo_59448

theorem OMA.solution : type_of% @OMA.S_mo_59448.main := by
  constructor
  · intro H ι _ _ D A T hTD hinj hA e μ ho he i
    exact OMA.Aux_mo_59448.invert hTD hinj hA (ho.ne_zero i) (he i)
  · intro E _ _ _ n D A T hTD hn hs hinj hA
    refine ⟨hs.eigenvectorBasis hn, fun i => (hs.eigenvalues hn i)⁻¹, ?_⟩
    intro i
    exact (OMA.Aux_mo_59448.invert hTD hinj hA
      ((hs.eigenvectorBasis hn).orthonormal.ne_zero i)
      (hs.apply_eigenvectorBasis hn i)).2
