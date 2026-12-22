import OMAStatements.S_mo_333276
import Mathlib

-- ID: mo-333276
-- UTC: 2026-12-22T15:30:30Z
-- Source: 159e5c59456eb7725d599e153469b44f656f9d45
-- Upstream: e29217e28bd16c23bc6bea72da010b84897f3eb9
-- Model: GPT-6

open Metric Complex OMA.S_mo_333276

-- Dobner's change of variables at t = -4, with s = w + iT.
-- It remains to construct the approximations below for H from the
-- deformed Dirichlet series, including a zero isolated by a circle.
theorem OMA.partial_1 (c : ℂ) (r δ : ℝ) (hr : 0 < r) (hd : 0 < δ)
    (F : ℂ → ℂ) (hc : F c = 0) (hb : ∀ w ∈ sphere c r, 2 * δ ≤ ‖F w‖)
    (approximation : ∀ A : ℝ, ∃ T : ℝ, A ≤ T ∧ ∃ g a : ℂ → ℂ,
      DiffContOnCl ℂ g (ball c r) ∧
      ∀ w ∈ closedBall c r,
        let s := w + T * I
        a w ≠ 0 ∧ g w = a w * H (-4) ((2 * (s + log (s / ↑(2 * Real.pi : ℝ))) - 1) * I) ∧
        ‖g w - F w‖ < δ) :
    ¬ (type_of% @OMA.S_mo_333276.main) := by
  rintro ⟨y, _, hy⟩
  let L := y + r - c.re + 1
  obtain ⟨T, hT, g, a, hg, ha⟩ :=
    approximation (Real.exp L * (2 * Real.pi) + r - c.im)
  have hn : ∀ w ∈ closure (ball c r), g w ≠ 0 := by
    rw [closure_ball c hr.ne']
    intro w hw
    obtain ⟨hw₁, hw₂, _⟩ := ha w hw
    rw [hw₂]
    apply mul_ne_zero hw₁
    apply hy (-4) _ (by norm_num)
    have hdist : ‖w - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hw
    have h₁ := (abs_le.mp ((abs_re_le_norm _).trans hdist)).1
    have h₂ := (abs_le.mp ((abs_im_le_norm _).trans hdist)).1
    simp only [sub_re, sub_im] at h₁ h₂
    have h₃ := (le_abs_self _).trans (abs_im_le_norm (w + T * I))
    rw [add_im, mul_I_im, ofReal_re] at h₃
    have hπ : 0 < 2 * Real.pi := by positivity
    have he : Real.exp L ≤ ‖(w + T * I) / ↑(2 * Real.pi : ℝ)‖ := by
      rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hπ, le_div_iff₀ hπ]
      linarith
    have hl := (Real.le_log_iff_exp_le ((Real.exp_pos L).trans_le he)).2 he
    apply le_trans _ (le_abs_self _)
    rw [mul_I_im, sub_re, one_re, two_mul, add_re, add_re, add_re, mul_I_re,
      ofReal_im, log_re]
    dsimp [L] at hl
    linarith
  have hc' : c ∈ closure (ball c r) := subset_closure (mem_ball_self hr)
  have hbound : ∀ w ∈ frontier (ball c r), ‖g⁻¹ w‖ ≤ δ⁻¹ := by
    rw [frontier_ball c hr.ne']
    intro w hw
    have h := (ha w (sphere_subset_closedBall hw)).2.2
    have hle := norm_sub_le (g w) (g w - F w)
    rw [sub_sub_cancel] at hle
    have hδ : δ ≤ ‖g w‖ := by linarith [hb w hw]
    rw [Pi.inv_apply, norm_inv, inv_le_inv₀ (hd.trans_le hδ) hd]
    exact hδ
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.inv hn) hbound hc'
  rw [Pi.inv_apply, norm_inv, inv_le_inv₀ (norm_pos_iff.mpr (hn c hc')) hd] at h
  have hsmall := (ha c (mem_closedBall_self hr.le)).2.2
  rw [hc, sub_zero] at hsmall
  exact hsmall.not_ge h
