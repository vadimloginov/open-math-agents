import OMAStatements.S_mo_179573
import Mathlib
-- ID: mo-179573
-- UTC: 2026-12-25T22:09:02Z
-- SHA: c63ad4677458bf2dd7359c5cbefc114c4fe9ed3a
-- Model: GPT-6
-- Scalar local frames suffice. General nonscalar frames still require a deformation.
open OMA.S_mo_179573
theorem OMA.partial_1 {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (u : B → Space 4) (v : F → Space 2) (T : B → B → Frame)
    (U : B → OpenPartialHomeomorph B (Space 3)) (A : Atlas (B × F))
    (h : Projectivizes u v T U A)
    (hs : ∀ i x, x ∈ (U i).source → ∃ c : ℂ, T i x = c • (1 : Frame)) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
      Relation.EqvGen Direct A A₀ := by
  refine ⟨A, ⟨h.1, h.2.1, ?_⟩, .refl _⟩
  intro a
  obtain ⟨i,j,hij⟩ := h.2.2 a
  refine ⟨i,j,?_⟩
  intro p hp
  obtain ⟨hi,hj,he⟩ := hij p hp
  obtain ⟨c,hc⟩ := hs i p.1 hi
  simp only [hc, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hj he ⊢
  refine ⟨hi, right_ne_zero_of_mul hj, he.trans ?_⟩
  congr 1
  funext k
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hj)
#print axioms OMA.partial_1

