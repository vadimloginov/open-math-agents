import OMAStatements.S_mo_218732
import Mathlib

-- Problem: mo-218732
-- Upstream: https://mathoverflow.net/questions/218732
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_218732

theorem frame (T B : Type) [CommRing T] [CommRing B] [Algebra T B]
    (n : ℕ) (M : Type) [AddCommGroup M] [Module T M]
    (values : (M ≃ₗ[T] (Fin n → B)) → Prop)
    (e : M ≃ₗ[T] (Fin n → B)) (h : values e) :
    OMA.S_mo_218732.NormalFrame T B n M values := by
  refine ⟨e, h, ?_⟩
  let := e.toAddEquiv.module B
  refine ⟨e.isScalarTower B, ?_⟩
  let b := (Pi.basisFun B (Fin n)).map (e.toAddEquiv.linearEquiv B).symm
  let d := b.dualBasis.exteriorPower n
  let : Unique (Set.powersetCard (Fin n) n) :=
    { default := ⟨Finset.univ, by simp⟩
      uniq := fun s => Subtype.ext (Finset.eq_univ_of_card s.val (by rw [Fintype.card_fin]; exact s.property)) }
  exact ⟨d.equivFun.trans (LinearEquiv.funUnique _ B B)⟩

end OMA.Aux_mo_218732

theorem OMA.solution : type_of% @OMA.S_mo_218732.main := by
  intro R T _ _ _ _ I n c
  let f := TensorProduct.AlgebraTensorModule.congr
    (LinearEquiv.refl T T) (c.restrictScalars R)
  let g := TensorProduct.piRight R T T (fun _ : Fin n => R ⧸ I)
  let a := I.tensorCotangentEquiv R T
  apply OMA.Aux_mo_218732.frame _ _ _ _ _ (a.symm.trans (f.trans g))
  intro t x i
  change g (f (a.symm (a (t ⊗ₜ[R] x)))) i = _
  rw [a.symm_apply_apply]
  rfl
