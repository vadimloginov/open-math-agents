import OMAStatements.S_arxiv_2102_13422
import Mathlib

-- ID: arxiv-2102.13422
-- UTC: 2026-12-22T18:56:40Z
-- SHA: 0ce9b3f9b87dbb86e78efd69696b2712d5723de0
-- Upstream: 56f52ccbb1da8f255665ebc67cfeecbf6b7734eb
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13422.main := by
  intro a b lam μ p r cap gradient potential radial primitive reaction power
    _ _ _ _ hμ _ hr _ _ hv hf he hc hp
  have hm : 0 < μ := by linarith
  have hR : 0 < r := lt_trans (by norm_num : (0 : ℝ) < 4) (lt_of_le_of_lt (le_max_right _ _) hr)
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) 4 * he - hp - (1 / μ) * hc +
    (1 / 2) * hv + (1 / μ) * hf
