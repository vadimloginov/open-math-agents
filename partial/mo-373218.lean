import OMAStatements.S_mo_373218
import Mathlib
-- ID: mo-373218
-- UTC: 2026-12-25T22:32:32Z
-- Source: 986f14e6731798e388d642ab97e0f966848cf444
-- Model: GPT-6
-- A local smoothness test for the projective ratios in Fano.
-- Still needed: a homeomorphism passing this test in both directions.
open OMA.S_mo_373218 Filter
open scoped ContDiff Topology

theorem OMA.partial_1 {n r : ℕ} (g : Coord n → Coord n)
    (s : Fin (r+1) → Coord n → ℂ) (j : Fin (r+1)) (x : Coord n)
    (hg : ContinuousAt g x)
    (hs : ∀ k, ContDiffAt ℂ ∞ (s k) (g x)) (hne : s j (g x) ≠ 0)
    (hi : Function.Injective (fderiv ℂ
      (fun z => fun k => s k z / s j z) (g x))) :
    ContDiffAt ℝ ∞ g x ↔
      ∀ k, ContDiffAt ℝ ∞ (fun z => s k (g z) / s j (g z)) x := by
  let F := fun z => fun k => s k z / s j z
  have hF : ContDiffAt ℂ ∞ F (g x) :=
    contDiffAt_pi.mpr fun k => (hs k).div (hs j) hne
  constructor
  · intro h
    exact contDiffAt_pi.mp ((hF.restrict_scalars ℝ).comp x h)
  intro h
  have hc : ContDiffAt ℝ ∞ (F ∘ g) x := contDiffAt_pi.mpr h
  obtain ⟨L,hL⟩ := (fderiv ℂ F (g x)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let P := L.toContinuousLinearMap
  have hd : HasFDerivAt (P ∘ F) (ContinuousLinearEquiv.refl ℂ (Coord n) :
      Coord n →L[ℂ] Coord n) (g x) := by
    have e : P.comp (fderiv ℂ F (g x)) =
        (ContinuousLinearEquiv.refl ℂ (Coord n) : Coord n →L[ℂ] Coord n) := by
      ext v : 1
      exact LinearMap.congr_fun hL v
    rw [← e]
    exact P.hasFDerivAt.comp _ (hF.differentiableAt (by simp)).hasFDerivAt
  have hp : ContDiffAt ℂ ∞ (P ∘ F) (g x) := P.contDiff.contDiffAt.comp _ hF
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  apply (((hp.to_localInverse hd hn).restrict_scalars ℝ).comp x
    ((P.contDiff.contDiffAt.restrict_scalars ℝ).comp x hc)).congr_of_eventuallyEq
  exact (hg.eventually (hp.hasStrictFDerivAt' hd hn).eventually_left_inverse).mono
    fun _ e => e.symm

