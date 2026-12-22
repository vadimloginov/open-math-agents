import Mathlib
-- mo-428599
-- UTC: 2026-12-22T19:13:44Z
-- Source: 86914b9150360e37793a5da7e8d21235f93aa4ea
-- Model: unknown
-- It remains to prove finiteness of the reduced relation modules
-- for the completed smooth local rings in the question.

open AdicCompletion

theorem OMA.partial_1 (R : Type) [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (h : ∀ (J : Ideal R) (n : ℕ) (f : (Fin n → R) →ₗ[R] J), Function.Surjective f →
      Module.Finite R ((LinearMap.ker f) ⧸ (I • (⊤ : Submodule R (LinearMap.ker f))))) :
    ∀ J : Ideal R, J.FG → Module.FinitePresentation R J := by
  intro J hJ
  let := Module.Finite.of_fg hJ
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R J
  apply Module.finitePresentation_of_surjective f hf
  let K := LinearMap.ker f
  let L : Submodule R K := I • ⊤
  have : Module.Finite R (K ⧸ L) := h J n f hf
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' R (K ⧸ L)
  obtain ⟨u, hu⟩ := Module.projective_lifting_property L.mkQ g L.mkQ_surjective
  have : IsPrecomplete I (Fin m → R) := by
    apply of_surjective_iff.mp
    intro x
    choose y hy using fun j => of_surjective I R (piEquivFin I m x j)
    refine ⟨y, (piEquivFin I m).injective ?_⟩
    funext j
    rw [piEquivFin_apply I m (of _ _ _)]
    change AdicCompletion.map I (LinearMap.proj j) (of I _ y) = _
    rw [map_of]
    exact hy j
  have : IsHausdorff I K := by
    refine isHausdorff_iff.mpr fun x hx => Subtype.ext ?_
    funext j
    let a : K →ₗ[R] R := (LinearMap.proj j).comp K.subtype
    change a x = 0
    apply IsHausdorff.haus (inferInstance : IsHausdorff I R)
    intro k
    have e := (hx k).map a
    rw [_root_.map_zero, Submodule.map_smul''] at e
    apply e.mono; gcongr; exact le_top
  apply Module.Finite.iff_fg.mp
  apply Module.Finite.of_surjective u
  apply surjective_of_mkQ_comp_surjective (I := I)
  change Function.Surjective (L.mkQ.comp u)
  rwa [hu]
