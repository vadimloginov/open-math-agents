import OMAStatements.S_mo_474688
import Mathlib

-- ID: mo-474688
-- UTC: 2026-12-22T18:34:22Z
-- SHA: e058e5201b65c2bc21ae9f68c78058323214cbe3
-- Model: GPT-6

open scoped ContDiff Manifold
open OMA.S_mo_474688

-- Conjugate f along an ambient isotopy moving the surface off the closed support.
-- The missing step is to treat maps for which no such displacement is available.
theorem OMA.partial_1
    {M S : Type} [TopologicalSpace M] [ChartedSpace (E 4) M]
    (e : S → M) (f : SelfDiffeo M) (A : ℝ → SelfDiffeo M)
    (h0 : ∀ x, A 0 x = x)
    (ha : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E 4)) 𝓘(ℝ, E 4) ∞
      (fun y : ℝ × M => A y.1 y.2))
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E 4)) 𝓘(ℝ, E 4) ∞
      (fun y : ℝ × M => (A y.1).symm y.2))
    (hd : ∀ x, A 1 (e x) ∉ closure {p | f p ≠ p}) :
    ∃ F : ℝ → SelfDiffeo M, F 0 = f ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E 4)) 𝓘(ℝ, E 4) ∞
        (fun y : ℝ × M => F y.1 y.2) ∧
      ∃ U : Set M, IsOpen U ∧ Set.range e ⊆ U ∧ Set.EqOn (F 1) id U := by
  refine ⟨fun t => ((A t).trans f).trans (A t).symm, ?_, ?_,
    (A 1) ⁻¹' (closure {p | f p ≠ p})ᶜ,
    isClosed_closure.isOpen_compl.preimage (A 1).toHomeomorph.continuous, ?_, ?_⟩
  · ext x
    change (A 0).symm (f (A 0 x)) = f x
    simpa only [h0] using (A 0).symm_apply_apply (f x)
  · exact hb.comp (contMDiff_fst.prodMk (f.contMDiff.comp ha))
  · rintro _ ⟨x, rfl⟩
    exact hd x
  · intro p hp
    have h : f (A 1 p) = A 1 p := by
      by_contra hn
      exact hp (subset_closure hn)
    change (A 1).symm (f (A 1 p)) = p
    rw [h, Diffeomorph.symm_apply_apply]
