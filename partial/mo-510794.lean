import OMAStatements.S_mo_510794
import Mathlib
-- ID: mo-510794
-- UTC: 2026-12-25T22:39:43Z
-- Source: 9f99f6f60523af13fa12f8e2629d417f9945fa6a
-- Model: GPT-6

open OMA.S_mo_510794
open scoped RealInnerProductSpace

-- Antipodal reflection gives a second disk for a centrally symmetric
-- boundary if the disk image is not centrally symmetric.
-- The general boundary and symmetric disk cases remain open here.
theorem OMA.partial_1 {H : ℝ} {γ : ℝ → E3} {u : E2 → E3}
    (hu : IsCMCDisk H γ u)
    (hb : Neg.neg '' Set.range γ = Set.range γ)
    (ha : ∃ p ∈ D2, -u p ∉ u '' D2) :
    ∃ v : E2 → E3, IsCMCDisk H γ v ∧ u '' D2 ≠ v '' D2 := by
  obtain ⟨⟨U, hU, hD, hs⟩, hi, hc, he⟩ := hu
  refine ⟨-u, ⟨⟨U, hU, hD, hs.neg⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp a b hab
    apply hi p hp
    simpa only [fderiv_neg, ContinuousLinearMap.neg_apply, neg_inj] using hab
  · intro p hp
    have dn (j : Fin 2) (f : E2 → E3) : pderiv2 j (-f) = -pderiv2 j f := by
      funext x
      simp [pderiv2, fderiv_neg]
    have cn (a b : E3) : cross3 (-a) (-b) = cross3 a b := by
      simp [cross3]
    rw [← hc p hp]
    unfold absMeanCurv
    simp only [dn, Pi.neg_apply, cn, inner_neg_left, inner_neg_right, neg_neg]
    apply abs_eq_abs.mpr
    right
    ring
  · change (Neg.neg ∘ u) '' S1 = _
    rw [Set.image_comp, he, hb]
  · obtain ⟨p, hp, hn⟩ := ha
    intro eq
    apply hn
    rw [eq]
    exact ⟨p, hp, rfl⟩
