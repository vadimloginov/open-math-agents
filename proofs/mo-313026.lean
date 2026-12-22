import OMAStatements.S_mo_313026
import Mathlib
-- ID: mo-313026
-- UTC: 2026-12-22T22:09:15Z
-- SHA: 7b1cfd0abbafd56d760acfeecbb112e275e1d86c
-- Upstream main: 61d16b1e15c13dbd2d866c20273184ed56493d7b
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_313026.main := by
  intro Ω V G B T _ μ _ _ _ _ _ _ _ _ val grad D N S _ g gh f h u uh
    hu huh hgh primal discrete mesh C K hm hc hk dual w hw hd lift hl
  have orth (v : V) (hs : v ∈ S) (hv : D v = 0) :
      inner ℝ (grad (u-uh)) (grad v) = 0 := by
    rw [map_sub, inner_sub_left, primal v hv, discrete v hs hv, sub_self]
  have best : ‖grad (u-uh)‖ ≤ ‖grad (u-w)‖ := by
    have ho := orth (w-uh) (S.sub_mem hw huh) (by rw [map_sub, hd, hgh, sub_self])
    have he : inner ℝ (grad (u-uh)) (grad (u-w)) = ‖grad (u-uh)‖ ^ 2 := by
      rw [show u-w = (u-uh) - (w-uh) by abel, map_sub grad (u-uh) (w-uh),
        inner_sub_right, ho, sub_zero, real_inner_self_eq_norm_sq]
    have hb := real_inner_le_norm (grad (u-uh)) (grad (u-w))
    rw [he, sq] at hb
    rcases (norm_nonneg (grad (u-uh))).eq_or_lt with hz | hp
    · rw [← hz]; exact norm_nonneg _
    exact le_of_mul_le_mul_left hb hp
  refine ⟨best, ?_⟩
  let q := val (u-uh)
  obtain ⟨z, _, hz, bound, zh, hs, hdzh, approx⟩ := dual q
  have eqn := hz (u-uh-lift) (by rw [map_sub, map_sub, hu, hgh, hl, sub_self])
  rw [map_sub grad, inner_sub_left, map_sub val, inner_sub_left] at eqn
  have ident : ‖q‖ ^ 2 = inner ℝ (grad (u-uh)) (grad (z-zh)) +
      inner ℝ (val lift) q + inner ℝ (-(grad lift)) (grad z) := by
    rw [map_sub grad z zh, inner_sub_right, orth zh hs hdzh, inner_neg_left,
      ← real_inner_self_eq_norm_sq]
    change inner ℝ (grad (u-uh)) (grad z) - inner ℝ (grad lift) (grad z) =
      inner ℝ q q - inner ℝ (val lift) q at eqn
    linarith
  have h₁ := (real_inner_le_norm (grad (u-uh)) (grad (z-zh))).trans
    (mul_le_mul best approx (norm_nonneg _) (norm_nonneg _))
  have h₂ := real_inner_le_norm (val lift) q
  have h₃ := real_inner_le_norm (-(grad lift)) (grad z)
  rw [norm_neg] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left bound (norm_nonneg _))
  change ‖q‖ ≤ _
  rcases (norm_nonneg q).eq_or_lt with hzero | hpos
  · rw [← hzero]; positivity
  apply le_of_mul_le_mul_right _ hpos
  rw [← sq, ident]
  exact (add_le_add (add_le_add h₁ h₂) h₄).trans_eq (by ring)
