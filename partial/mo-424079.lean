import OMAStatements.S_mo_424079
import Mathlib
-- mo-424079
-- UTC: 2026-12-26T10:49:00Z
-- Source: 5a42c27a4558a9af01cf0585de82635bf91a0c44
-- Model: GPT-6
-- Necessary condition only. Rationality of Catalan's constant is open.
-- The stated Gamma coefficient gives 1/2, while the base value uses 2.
theorem OMA.partial_1 (h : type_of% @OMA.S_mo_424079.main) :
    ∃ r : ℚ, (r : ℝ) = ∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2 := by
  obtain ⟨f, g, ⟨hf, h0, _⟩, _⟩ := h
  obtain ⟨_, _, p, q, hp, he⟩ := hf 0 0 0 rfl rfl
  change (p : ℝ) = (-1 : ℝ) ^ (0 : ℕ) * Real.sqrt Real.pi ^ 3 *
    Real.Gamma ((↑(0 : ℕ) : ℝ) + 1) * Real.Gamma ((↑(0 : ℕ) : ℝ) + 1) *
    Real.Gamma ((↑(0 : ℕ) : ℝ) + 1) /
    ((2 : ℝ) ^ (0 + 0 + 0 + 1 : ℕ) *
      Real.Gamma (((↑(0 : ℕ) : ℝ) + ↑(0 : ℕ) + 1) / 2) *
      Real.Gamma (((↑(0 : ℕ) : ℝ) + ↑(0 : ℕ) + 1) / 2) *
      Real.Gamma (((↑(0 : ℕ) : ℝ) + ↑(0 : ℕ) + 1) / 2)) at hp
  have hp' : (p : ℝ) = 1 / 2 := by
    rw [hp]
    simp only [Nat.cast_zero, zero_add, pow_zero, one_mul, Real.Gamma_one,
      mul_one, pow_one, Real.Gamma_one_half_eq]
    have hs := Real.sqrt_pos.2 Real.pi_pos
    field_simp
  rw [h0, hp'] at he
  refine ⟨2 * q / 3, ?_⟩
  push_cast
  change 2 * (∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2) =
    1 / 2 * (∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2) + (q : ℝ) at he
  linarith
