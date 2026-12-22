import OMAStatements.S_mo_384850
import Mathlib
-- ID: mo-384850
-- UTC: 2026-12-22T11:21:44Z
-- SHA: 406f32df0ccd46bb25878d47a404e6bdc43b2e1b
-- Model: GPT-6
-- It remains to construct proper smooth projective curves and a map
-- with dense image and finite point fibers over the given field.

open AlgebraicGeometry CategoryTheory MonoidalCategory OMA.S_mo_384850

theorem OMA.partial_1 {S : Scheme} {n : ℕ} (C : Fin n → Over S)
    (h : ∀ i, IsProper (C i).hom) : IsProper (prodOver C).hom := by
  induction n with
  | zero =>
    rw [prodOver, Over.tensorUnit_hom]
    change IsProper (𝟙 S)
    infer_instance
  | succ n ih =>
    have := h 0
    have := ih (fun i => C i.succ) (fun i => h i.succ)
    rw [prodOver, Over.tensorObj_hom]
    infer_instance

theorem OMA.partial_2 {S : Scheme} {n : ℕ} (C : Fin n → Over S)
    (h : ∀ i, IsProper (C i).hom) (X : Over S) [IsSeparated X.hom]
    (f : prodOver C ⟶ X) (hd : DenseRange f.left)
    (hf : ∀ x : X.left, (f.left ⁻¹' {x}).Finite) :
    IsFinite f.left ∧ AlgebraicGeometry.Surjective f.left := by
  have : IsProper (f.left ≫ X.hom) := by
    rw [Over.w f]
    exact OMA.partial_1 C h
  have := IsProper.of_comp f.left X.hom
  have : LocallyQuasiFinite f.left :=
    locallyQuasiFinite_iff_finite_preimage_singleton.mpr hf
  refine ⟨IsFinite.of_isProper_of_locallyQuasiFinite f.left, ⟨?_⟩⟩
  have hc : IsClosed (Set.range f.left) := by
    simpa using f.left.isClosedMap Set.univ isClosed_univ
  intro x
  change x ∈ Set.range f.left
  rw [← hc.closure_eq]
  exact hd x

#print axioms OMA.partial_1
#print axioms OMA.partial_2
