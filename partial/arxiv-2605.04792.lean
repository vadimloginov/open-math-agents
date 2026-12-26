import OMAStatements.S_arxiv_2605_04792
import Mathlib

-- ID: arxiv-2605.04792
-- UTC: 2026-12-26T16:06:45Z
-- SHA: 39aed66c4efdf5a6b528e0ae25a15c0d973fd20f
-- Model: GPT-6
-- The density estimate for solvable groups remains open here.

open OMA.S_arxiv_2605_04792
open scoped IsMulCommutative

theorem OMA.partial_1 (G : Type*) [Group G] (n : ℕ) (X : ℝ)
    (K : NumberSubfield) (hk : K ∈ family G n X) : Group.IsSolvable G := by
  obtain ⟨_, _, ⟨e⟩, _, l, hl, hh, ht, hc⟩ := hk
  let F := OMA.S_arxiv_2605_04792.Subfield
  have aux (l : List F) (A : F) (last : (A :: l).getLast? = some K.val)
      (chain : (A :: l).IsChain AbelianStep) :
      ∃ h : A ≤ K.val, letI : Algebra A K.val :=
        (IntermediateField.inclusion h).toRingHom.toAlgebra
        Group.IsSolvable (K.val ≃ₐ[A] K.val) := by
    induction l generalizing A with
    | nil =>
      have ha : A = K.val := Option.some.inj last
      subst A
      refine ⟨le_rfl, ?_⟩
      apply Group.isSolvable_of_comm
      intro a b
      apply AlgEquiv.ext
      intro x
      exact ((a * b).commutes x).trans ((b * a).commutes x).symm
    | cons B l ih =>
      obtain ⟨⟨hab, ab⟩, tail⟩ := List.isChain_cons_cons.mp chain
      obtain ⟨hbk, bk⟩ := ih B (by simpa using last) tail
      refine ⟨hab.le.trans hbk, ?_⟩
      let : Algebra A B := (IntermediateField.inclusion hab.le).toRingHom.toAlgebra
      let : Algebra B K.val := (IntermediateField.inclusion hbk).toRingHom.toAlgebra
      let : Algebra A K.val := (IntermediateField.inclusion (hab.le.trans hbk)).toRingHom.toAlgebra
      have : IsScalarTower A B K.val := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : IsAbelianGalois A B := ab
      have : Group.IsSolvable (B ≃ₐ[A] B) := Group.isSolvable_of_comm mul_comm
      have : Group.IsSolvable (K.val ≃ₐ[B] K.val) := bk
      exact isSolvable_of_isScalarTower A B K.val
  cases l with
  | nil => simp at hl
  | cons A l =>
    have ha : A = ⊥ := Option.some.inj hh
    subst A
    obtain ⟨h, hs⟩ := aux l ⊥ ht hc
    let B : F := ⊥
    let : Algebra B K.val := (IntermediateField.inclusion h).toRingHom.toAlgebra
    have : IsScalarTower ℚ B K.val := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Group.IsSolvable (K.val ≃ₐ[B] K.val) := hs
    have : Group.IsSolvable (K.val ≃ₐ[ℚ] K.val) := by
      apply Group.isSolvable_of_surjective (f := AlgEquiv.restrictScalarsHom ℚ (S := B) (A := K.val))
      intro a
      refine ⟨AlgEquiv.ofRingEquiv (f := a.toRingEquiv) ?_, rfl⟩
      intro x
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp x.property
      have hx : x = algebraMap ℚ B q := Subtype.ext hq.symm
      rw [hx]
      exact a.commutes q
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

