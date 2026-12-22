import OMAStatements.S_mo_484182
import Mathlib
-- ID: mo-484182
-- UTC: 2026-12-22T19:36:06Z
-- SHA: 397dc6f084b9a070844809c38a56ce3df3610ba5
-- Upstream: cf4088415c8f999aee823a77718abb2a3b7f32ba
-- Model: GPT-6
-- Remaining: local connectedness from smoothness and the Smith–Thom/Comessatti estimate.
open OMA.S_mo_484182 MvPolynomial
theorem OMA.partial_1 (P : MvPolynomial (Fin 4) ℝ) : IsCompact (realZeroSet P) := by
  let S := Metric.sphere (0 : Fin 4 → ℝ) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let v : S → NZVec := fun x => ⟨x.val, by
    have h : ‖x.val‖ = 1 := by simpa [S, Metric.mem_sphere] using x.property
    intro he
    simp [he] at h⟩
  let f : S → RP3 := fun x => Quotient.mk rpSetoid (v x)
  have hf : Continuous f := by
    exact continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)
  have hs : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    refine ⟨⟨‖x.val‖⁻¹ • x.val, ?_⟩, ?_⟩
    · simpa [S, Metric.mem_sphere] using norm_smul_inv_norm (𝕜 := ℝ) x.property
    · apply Eq.symm
      exact Quotient.sound ⟨‖x.val‖⁻¹, inv_ne_zero (norm_ne_zero_iff.mpr x.property), fun i => rfl⟩
  have he : f ⁻¹' realZeroSet P =
      ⋂ c : {r : ℝ // r ≠ 0}, {x : S | eval (c.val • x.val) P = 0} := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · intro h c
      exact h ⟨c.val • x.val, smul_ne_zero c.property (v x).property⟩
        (by apply Eq.symm; apply Quotient.sound; exact ⟨c.val, c.property, fun i => rfl⟩)
    · intro h y hy
      obtain ⟨c, hc, e⟩ := Quotient.exact hy.symm
      have hh : y.val = c • x.val := funext e
      rw [hh]
      exact h ⟨c, hc⟩
  have hc : IsClosed (f ⁻¹' realZeroSet P) := by
    rw [he]
    exact isClosed_iInter fun c => isClosed_eq
      (P.continuous_eval.comp (show Continuous (fun x : S => c.val • x.val) by fun_prop)) continuous_const
  simpa only [Set.image_preimage_eq _ hs] using hc.isCompact.image hf

theorem OMA.partial_2 (P : MvPolynomial (Fin 4) ℝ) [LocallyConnectedSpace (realZeroSet P)] :
    Finite (ConnectedComponents (realZeroSet P)) := by
  have := isCompact_iff_compactSpace.mp (OMA.partial_1 P)
  infer_instance
