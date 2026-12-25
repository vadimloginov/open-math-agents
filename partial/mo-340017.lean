import OMAStatements.S_mo_340017
import Mathlib
-- ID: mo-340017
-- UTC: 2026-12-25T21:44:58Z
-- SHA: 7a60272231810cf68064f7898e6a09c0cc1e38ef
-- Model: GPT-6

open OMA.S_mo_340017

-- A manifold witnessing the obstruction must admit a coordinate functional
-- whose entire level 1 misses smoothly embedded spheres. It remains to
-- construct such a manifold and rule out all spherical bases.
theorem OMA.partial_1 {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    {r : ℕ} (B₀ : Module.Basis (Fin r) ℤ (H₂.obj (TopCat.of X)))
    (h : ∀ B : Module.Basis (Fin r) ℤ (H₂.obj (TopCat.of X)), ∃ i, ¬ HasSphere (B i)) :
    ∃ B : Module.Basis (Fin r) ℤ (H₂.obj (TopCat.of X)),
      (∃ i, ¬ HasSphere (B i)) ∧ ∀ i, ¬ HasSphere (B i) →
        ∀ x, B.coord i x = 1 → ¬ HasSphere x := by
  classical
  let s := fun B : Module.Basis (Fin r) ℤ (H₂.obj (TopCat.of X)) =>
    {j | HasSphere (B j)}
  obtain ⟨B, _, hm⟩ := Set.Finite.exists_maximalFor' s Set.univ
    (Set.toFinite _) ⟨B₀, Set.mem_univ _⟩
  refine ⟨B, h B, ?_⟩
  intro i hi x hx hs
  have hz : B.coord i (x - B i) = 0 := by rw [map_sub, hx]; simp
  let C := B.map (LinearEquiv.transvection hz)
  have he (j) : C j = B j + B.coord i (B j) • (x - B i) :=
    (B.map_apply _ _).trans (LinearEquiv.transvection.apply hz _)
  have sub : s B ≤ s C := by
    intro j hj
    have hij : i ≠ j := by rintro rfl; exact hi hj
    change HasSphere (C j)
    rw [he]
    simpa [Module.Basis.coord_apply, hij, Ne.symm hij] using (show HasSphere (B j) from hj)
  apply hi
  apply (show s C ≤ s B from hm (Set.mem_univ C) sub)
  change HasSphere (C i)
  rw [he]
  simpa using hs

