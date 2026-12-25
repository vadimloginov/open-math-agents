import OMAStatements.S_mo_57442
import Mathlib
-- ID: mo-57442
-- UTC: 2026-12-25T20:48:28Z
-- SHA: 8da8f48ba26415fbf81474adffa3071213e15b99
-- Model: GPT-6
-- Missing: finite dimensionality and a nonsingular skew pairing on odd homology.
-- The fundamental form on tangent spaces does not by itself supply this pairing.
open OMA.S_mo_57442
theorem OMA.partial_1 (M : Type) [TopologicalSpace M] (k : ℕ)
    [FiniteDimensional ℚ (BettiSpace M k)]
    (A : Matrix (Fin (Module.finrank ℚ (BettiSpace M k)))
      (Fin (Module.finrank ℚ (BettiSpace M k))) ℚ)
    (hs : A.transpose = -A) (hn : A.det ≠ 0) :
    ∃ r : ℕ, Nonempty ((BettiSpace M k) ≃ₗ[ℚ] (Fin (2 * r) → ℚ)) := by
  have he : Even (Module.finrank ℚ (BettiSpace M k)) := by
    by_contra h
    have ho := Nat.not_even_iff_odd.mp h
    have e := Matrix.det_transpose A
    rw [hs, Matrix.det_neg, Fintype.card_fin, ho.neg_one_pow] at e
    exact hn (by linarith)
  obtain ⟨r, hr⟩ := he
  exact ⟨r, ⟨(Module.finBasisOfFinrankEq ℚ (BettiSpace M k)
    (show Module.finrank ℚ (BettiSpace M k) = 2 * r by rw [two_mul, hr])).equivFun⟩⟩
