import OMAStatements.S_mo_447404
import Mathlib
-- ID: mo-447404
-- UTC: 2026-12-26T13:06:08Z
-- SHA: 1f0bff7dd78fd43ffae31247655e5cf9fbda2120
-- Model: GPT-6
open OMA.S_mo_447404
-- The remaining case includes Julia sets containing nontrivial continua.
theorem OMA.partial_1 (f : OnePoint ℂ → OnePoint ℂ)
    (hc : Continuous f) (hf : ∀ y, (f ⁻¹' {y}).Finite)
    (hj : IsTotallyDisconnected (julia f))
    (A : Set ℂ) (ha : Nonempty (A ≃ₜ Set.Icc (0 : ℝ) 1)) :
    ¬ A ⊆ denseOrbitSet f := by
  intro h
  obtain ⟨e⟩ := ha
  let : ConnectedSpace A := e.symm.surjective.connectedSpace e.symm.continuous
  let g : A → OnePoint ℂ := fun z => f (z.val : OnePoint ℂ)
  have cg : Continuous g := hc.comp (OnePoint.continuous_coe.comp continuous_subtype_val)
  have sub : Set.range g ⊆ julia f := by
    rintro _ ⟨z,rfl⟩
    rw [← show closure _ = julia f from h z.property]
    exact subset_closure ⟨1, le_rfl, rfl⟩
  have hs := hj (Set.range g) sub (isPreconnected_range cg)
  obtain ⟨z⟩ := (inferInstance : Nonempty A)
  let k : A → ↥(f ⁻¹' {g z}) := fun x =>
    ⟨(x.val : OnePoint ℂ), hs (Set.mem_range_self x) (Set.mem_range_self z)⟩
  have ki : Function.Injective k := fun x y he =>
    Subtype.ext (OnePoint.coe_injective (congrArg Subtype.val he))
  let := (hf (g z)).to_subtype
  let := Finite.of_injective k ki
  exact (Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num))
    (Set.finite_coe_iff.mp (Finite.of_injective e.symm e.symm.injective))
#print axioms OMA.partial_1
