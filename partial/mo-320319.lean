import OMAStatements.S_mo_320319
import Mathlib
-- ID: mo-320319
-- UTC: 2026-12-26T16:20:55Z
-- SHA: 098beae1e21358e154de2080d7b3e0b7422d9ae7
-- Model: GPT-6
-- The doubles are homeomorphic. It remains to construct a twist
-- whose doubles admit no diffeomorphism, even one mixing the halves.
open OMA.S_mo_320319 Manifold Set Topology
open scoped Manifold ContDiff

theorem OMA.partial_1 {X B D E : Type}
        [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
        [ChartedSpace HalfSpace X] [IsManifold (𝓡∂ 4) ∞ X]
        [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
        [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
        [TopologicalSpace D] [T2Space D] [SecondCountableTopology D]
        [ChartedSpace (R 4) D] [IsManifold (𝓡 4) ∞ D]
        [TopologicalSpace E] [T2Space E] [SecondCountableTopology E]
        [ChartedSpace (R 4) E] [IsManifold (𝓡 4) ∞ E]
        (b : B → X) (τ : B ≃ₘ⟮𝓡 3, 𝓡 3⟯ B)
    (h : X ≃ₜ X) (hh : ∀ z, h (b z) = b (τ z))
    (hd : IsDouble (D := D) b (Diffeomorph.refl (𝓡 3) B ∞))
    (he : IsDouble (D := E) b τ) : Nonempty (D ≃ₜ E) := by
  obtain ⟨l,r,hdm,hdc,hdg⟩ := hd
  obtain ⟨u,v,hem,hec,heg⟩ := he
  have hl := (hdm l (by simp)).1
  have hr := (hdm r (by simp)).1
  have hu := (hem u (by simp)).1
  have hv := (hem v (by simp)).1
  let f : C(X ⊕ X, D) := ⟨Sum.elim l r, hl.continuous.sumElim hr.continuous⟩
  let g : C(X ⊕ X, E) := ⟨Sum.elim u (v ∘ h),
    hu.continuous.sumElim (hv.continuous.comp h.continuous)⟩
  have hf : IsQuotientMap f := by
    apply (hl.isClosedMap.sumElim hr.isClosedMap).isQuotientMap f.continuous
    intro y
    have hy : y ∈ range l ∪ range r := by rw [hdc]; trivial
    rcases hy with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr x,rfl⟩
  have hg : IsQuotientMap g := by
    apply (hu.isClosedMap.sumElim (hv.isClosedMap.comp h.isClosedMap)).isQuotientMap g.continuous
    intro y
    have hy : y ∈ range u ∪ range v := by rw [hec]; trivial
    rcases hy with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr (h.symm x),congrArg v (h.apply_symm_apply x)⟩
  have cross (x y : X) : l x = r y ↔ u x = v (h y) := by
    rw [hdg, heg]
    change (∃ z, x = b z ∧ y = b z) ↔ _
    simp only [← hh, h.injective.eq_iff]
  have hk : Setoid.ker f = Setoid.ker g := by
    ext x y
    change f x = f y ↔ g x = g y
    cases x with
    | inl x =>
      cases y with
      | inl y => exact hl.injective.eq_iff.trans hu.injective.eq_iff.symm
      | inr y => exact cross x y
    | inr x =>
      cases y with
      | inl y => exact eq_comm.trans ((cross y x).trans eq_comm)
      | inr y => exact hr.injective.eq_iff.trans (hv.injective.comp h.injective).eq_iff.symm
  have e : Nonempty (Quotient (Setoid.ker f) ≃ₜ E) := by
    rw [hk]
    exact ⟨hg.homeomorph⟩
  exact e.map fun a => hf.homeomorph.symm.trans a
