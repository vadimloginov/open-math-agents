import OMAStatements.S_mo_320675
import Mathlib

-- Problem: mo-320675
-- Upstream: https://mathoverflow.net/questions/320675
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_320675.main := by
  constructor
  · intro k U p Dp hi hd hn A hA hsub
    have d := fun z (hz : z ∈ A) => (hd z (hsub hz)).hasFDerivWithinAt (s := A)
    have pos := fun z (hz : z ∈ A) => abs_pos.mpr (hn z (hsub hz))
    have eqn := (lintegral_abs_det_fderiv_eq_addHaar_image volume hA d (hi.mono hsub)).symm
    refine ⟨pos, eqn, ?_⟩
    rw [eqn, setLIntegral_eq_zero_iff' hA (aemeasurable_ofReal_abs_det_fderivWithin volume hA d)]
    constructor
    · intro h
      have ha : ∀ᵐ z ∂volume, z ∉ A :=
        h.mono fun z hz hmem => (ENNReal.ofReal_pos.mpr (pos z hmem)).ne' (hz hmem)
      simpa [ae_iff] using ha
    · intro h
      have ha : ∀ᵐ z ∂volume, z ∉ A := by simpa [ae_iff] using h
      exact ha.mono fun _ hz hmem => (hz hmem).elim
  · intro k l U φ Dφ hi hd hn E hE hsub
    have d := fun z (hz : z ∈ E) => (hd z (hsub hz)).hasFDerivWithinAt (s := E)
    refine ⟨fun z hz => abs_pos.mpr (hn z (hsub hz)), ?_⟩
    have : (volume : Measure ((Fin k → ℝ) × (Fin l → ℝ))).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      exact Measure.prod.instIsAddHaarMeasure volume volume
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hE d (hi.mono hsub),
      ← lintegral_indicator hE]
    exact lintegral_prod _ ((aemeasurable_indicator_iff hE).mpr
      (aemeasurable_ofReal_abs_det_fderivWithin volume hE d))
