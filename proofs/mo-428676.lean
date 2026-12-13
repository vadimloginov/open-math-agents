import OMAStatements.S_mo_428676
import Mathlib

-- Problem: mo-428676
-- Upstream: https://mathoverflow.net/questions/428676
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory OMA.S_mo_428676

theorem OMA.solution : type_of% @OMA.S_mo_428676.main := by
  intro G X _ _
  let E (x : X) : Aut (ActionGroupoid.mk (G := G) x) ≃* MulAction.stabilizer G x :=
    { toFun := fun a => a.hom
      invFun := fun g =>
        { hom := g
          inv := (g⁻¹ : MulAction.stabilizer G x)
          hom_inv_id := Subtype.ext (inv_mul_cancel g.val)
          inv_hom_id := Subtype.ext (mul_inv_cancel g.val) }
      left_inv := fun _ => Aut.ext rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨fun x => ⟨E x⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h g x hg
    let := h x
    have he : (⟨g, hg⟩ : MulAction.stabilizer G x) = 1 :=
      (E x).symm.injective (Subsingleton.elim _ _)
    exact congrArg Subtype.val he
  · intro h x
    constructor
    intro a b
    apply (E x).injective
    apply Subtype.ext
    exact (h _ x ((E x) a).property).trans (h _ x ((E x) b).property).symm
  · intro h
    let q := Quotient.mk (MulAction.orbitRel G X)
    let F : ActionGroupoid G X ⥤ Discrete (MulAction.orbitRel.Quotient G X) :=
      { obj := fun x => Discrete.mk (q x.obj)
        map := fun {x y} f => Discrete.eqToHom (by
          change q x.obj = q y.obj
          symm
          apply Quotient.sound
          exact ⟨f.val, f.property⟩)
        map_id := fun _ => Subsingleton.elim _ _
        map_comp := fun _ _ => Subsingleton.elim _ _ }
    let : F.Full := by
      constructor
      intro x y f
      have he : q y.obj = q x.obj := (Discrete.eq_of_hom f).symm
      obtain ⟨g, hg⟩ := Quotient.exact he
      exact ⟨⟨g, hg⟩, Subsingleton.elim _ _⟩
    let : F.Faithful := by
      constructor
      intro x y f g _
      change {a : G // a • x.obj = y.obj} at f g
      apply Subtype.ext
      apply inv_mul_eq_one.mp
      apply h _ x.obj
      rw [mul_smul, g.property.trans f.property.symm, inv_smul_smul]
    let : F.EssSurj := by
      constructor
      intro y
      exact ⟨⟨y.as.out⟩, ⟨eqToIso (congrArg Discrete.mk y.as.out_eq)⟩⟩
    let : F.IsEquivalence := {}
    exact ⟨F.asEquivalence⟩
