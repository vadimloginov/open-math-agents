import Mathlib

-- mo-370312
-- UTC: 2026-12-22T10:27:57Z
-- Local statement: e3162da031caac9626f25445bdfd597554e7371f
-- Source: cfcc0c0cd69209c19afd9727c0cdef8424f7f1b9
-- Model: GPT-6
-- This handles Dedekind stalks. In higher dimensions one still needs to
-- rule out dimension jumps using the non-uniruled fiber hypothesis.
open AlgebraicGeometry

theorem OMA.partial_1 {X Y : Scheme} [IsIntegral X] [IsReduced Y]
    (f : X ⟶ Y) [QuasiCompact f] [IsDominant f]
    (hY : ∀ y : Y, IsDedekindDomain (Y.presheaf.stalk y)) : Flat f := by
  let := IsSchemeTheoreticallyDominant.of_isDominant f
  apply Flat.of_stalkMap
  intro x
  have hi : Function.Injective (f.stalkMap x) := by
    obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f x))
    apply hU.stalkMap_injective f x hx
    intro g hg
    rw [Scheme.Hom.germ_stalkMap_apply] at hg
    have hg0 : g = 0 := by
      apply f.app_injective U
      apply germ_injective_of_isIntegral X x (show x ∈ f ⁻¹ᵁ U from hx)
      simpa using hg
    simp [hg0]
  let := hY (f x)
  let := (f.stalkMap x).hom.toAlgebra
  have : Module.IsTorsionFree (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  change Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)
  infer_instance
