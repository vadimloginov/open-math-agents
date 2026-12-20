import OMAStatements.S_mo_391516
import Mathlib

-- Problem: mo-391516
-- Upstream: https://mathoverflow.net/questions/391516
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped Manifold


theorem OMA.solution : type_of% @OMA.S_mo_391516.main := by
  intro X _ _ _ _ _ _ f J d h g hJ hx hloc hh hg hcov
  obtain ⟨x0, hx0⟩ := hx
  have hc : IsCoveringMap f := by
    rw [← isLocalHomeomorph_iff_isCoveringMap]
    intro x
    apply hloc
    rw [hJ.apply_eq_of_compactSpace x x0]
    exact hx0
  refine ⟨hc, ?_⟩
  obtain ⟨c, l, h1, h2, h3⟩ := hcov hc
  have hl : ∀ i, l i = c i * d := by
    intro i
    obtain ⟨e⟩ := h3 i
    simpa using Fintype.card_congr e
  subst hg
  have hal : OMA.S_mo_391516.alt l = (d : ℤ) * OMA.S_mo_391516.alt c := by
    simp only [OMA.S_mo_391516.alt, hl]; push_cast; ring
  simp only [OMA.S_mo_391516.bettiEuler] at h1 h2
  rw [hal, h1] at h2
  have h5 : ((d : ℤ) - 1) * (2 * h) = 0 := by push_cast at h2; linear_combination h2
  rcases mul_eq_zero.mp h5 with h4 | h4
  · omega
  · omega
