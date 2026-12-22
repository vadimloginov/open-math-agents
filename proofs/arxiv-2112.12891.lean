import OMAStatements.S_arxiv_2112_12891
import Mathlib

-- ID: arxiv-2112.12891
-- UTC: 2026-12-22T16:27:14Z
-- SHA: 33f7030a5c18c8e07ac1a6971826842640b5f210
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_12891.main := by
  intro x₀ y y₁ y₂ q₀ q₀₁ q₀₂ q₁ q₁₀ q₁₁ q₁₂ hx hy hy₂ h₁ h₀
    hq₁₀ hq₁₁ hq₁₂ hq₀₁ hy₁ hglue
  rw [hq₁₀, hq₁₁, hq₁₂, hq₀₁, hy₁, hglue, div_mul_div_comm, div_mul_div_comm]
  congr 1
  ac_rfl
