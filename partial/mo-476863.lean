import OMAStatements.S_mo_476863
import Mathlib
-- ID: mo-476863
-- UTC: 2026-12-23T15:41:02Z
-- SHA: f08375248bc516d48ac65ab0622820cb107592b1
-- Model: GPT-6

open OMA.S_mo_476863

-- It remains to construct the continuations and functional equations
-- and prove central nonvanishing for four twists of one curve.
theorem OMA.partial_1 (E : WeierstrassCurve ℚ) :
    rankZeroPlus E ↔ ∃ (N : ℕ) (L : ℂ → ℂ), 0 < N ∧ hasAnalyticL E L ∧
      L 1 ≠ 0 ∧ ∃ e, signLaw N L e := by
  constructor
  · rintro ⟨N,L,hN,hL,ho,hs,_⟩
    exact ⟨N,L,hN,hL,(hL.1 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp ho,1,hs⟩
  rintro ⟨N,L,hN,hL,hz,e,he⟩
  have hn : (Real.sqrt N / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
  have hc : completed N L 1 ≠ 0 := by
    simpa [completed, Complex.Gamma_one] using mul_ne_zero (Complex.ofReal_ne_zero.mpr hn) hz
  have unique : ∀ a, signLaw N L a → a = 1 := by
    intro a ha
    have h := ha 1 zero_lt_one one_lt_two
    rw [Complex.ofReal_one, show (2 : ℂ) - 1 = 1 by norm_num] at h
    exact mul_right_cancel₀ hc (h.symm.trans (one_mul _).symm)
  exact ⟨N,L,hN,hL,(hL.1 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hz,
    unique e he ▸ he,unique⟩
#print axioms OMA.partial_1
