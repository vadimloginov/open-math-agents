import OMAStatements.S_mo_180238
import Mathlib

-- ID: mo-180238
-- UTC: 2026-12-26T19:04:29Z
-- SHA: 78d8b55a7c89067272942d122925ba68dd431b92
-- Model: GPT-6

-- A counterexample must have a lower-dimensional associated prime containing Ann M.
-- It remains to rule out support confined to smaller components using Ext vanishing.
theorem OMA.partial_1 (R : Type) [CommRing R] [IsNoetherianRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    (h : OMA.S_mo_180238.IsTotallyReflexive R M) :
    ∃ P : Ideal R, IsAssociatedPrime P R ∧ Module.annihilator R M ≤ P ∧
      ringKrullDim (R ⧸ P) ≤ Module.supportDim R M := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have ex : ∃ f : Module.Dual R M, f x ≠ 0 := by
    by_contra! hzero
    apply hx
    apply h.2.2.1
    rw [map_zero]
    exact LinearMap.ext hzero
  obtain ⟨f, hf⟩ := ex
  obtain ⟨P, hp, hl⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R (f x) hf
  have ha : Module.annihilator R M ≤ P := by
    intro a ha
    apply hl
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul,
      Module.mem_annihilator.mp ha x, map_zero]
  refine ⟨P, hp, ha, ?_⟩
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
  exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective ha)
