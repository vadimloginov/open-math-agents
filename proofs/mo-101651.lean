import OMAStatements.S_mo_101651
import Mathlib

-- ID: mo-101651
-- UTC: 2026-12-22T15:37:27Z
-- SHA: 1b873990b8179c4aaf69c0b1b00a7da2b0171588
-- Upstream main: cee0e357ad49e19a3286257048c9c82ffae1857b
-- Model: GPT-6

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_101651.main := by
  intro n M b i A c hd
  have sign (x : {j : Fin n // j ≠ i} → ℝ) (hx : A *ᵥ x = c) (j) :
      0 ≤ A.det * (A.updateCol j c).det ↔ 0 ≤ x j := by
    have h : cramer A c = A.det • x := by
      rw [← hx, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul,
        smul_mulVec, one_mulVec]
    rw [← cramer_apply, h, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← sq]
    exact mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero hd)
  constructor
  · rintro ⟨x, hx, hp⟩ j
    exact (sign x hx j).mpr (hp j)
  · intro hp
    have hx : A *ᵥ (A.det⁻¹ • cramer A c) = c := by
      rw [mulVec_smul, mulVec_cramer, inv_smul_smul₀ hd]
    exact ⟨_, hx, fun j => (sign _ hx j).mp (hp j)⟩
