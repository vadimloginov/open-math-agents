import OMAStatements.S_mo_346293
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
-- ID: mo-346293
-- UTC: 2026-12-26T12:39:34Z
-- SHA: 54ff370a6ae9a27753b771bde97238d17b3bd572
-- Model: GPT-6
-- Apply this to the exponential sequence on each finite intersection.
-- Still needed: construct the exact sequence and a cover with the two vanishings.
open CategoryTheory CategoryTheory.Abelian TopologicalSpace

theorem OMA.partial_1 {X : TopCat.{0}}
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (h : S.ShortExact) (U : Opens X) (k : ℕ)
    (h₂ : Subsingleton (S.X₂.H' (k+1) U))
    (h₁ : Subsingleton (S.X₁.H' (k+2) U)) :
    Subsingleton (S.X₃.H' (k+1) U) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ h x
    (show (k+1)+1 = k+2 from rfl) (h₁.elim _ _)
  rw [h₂.elim y 0] at hy
  exact hy.symm.trans (Ext.zero_comp _ _ _ _ _)
#print axioms OMA.partial_1
