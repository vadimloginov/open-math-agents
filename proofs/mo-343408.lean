import OMAStatements.S_mo_343408
import Mathlib

-- Problem: mo-343408
-- Upstream: https://mathoverflow.net/questions/343408
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_343408.main := by
  intro C D _ _ _ S
  let legs (s : Cocone ((Functor.const C).obj S)) : CategoryTheory.ConnectedComponents C → (S ⟶ s.pt) :=
    Quotient.lift (s := Zigzag.setoid C) (fun j => s.ι.app j) (by
      intro i j h
      change Relation.ReflTransGen Zag i j at h
      induction h with
      | refl => rfl
      | tail _ e ih =>
        refine ih.trans ?_
        rcases e with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
        · simpa using (s.w f).symm
        · simpa using s.w f)
  let t : IsColimit (OMA.S_mo_343408.constCocone C S) :=
    { desc := fun s => Sigma.desc (f := fun _ : CategoryTheory.ConnectedComponents C => S) (legs s)
      fac := fun s j => Sigma.ι_desc (f := fun _ : CategoryTheory.ConnectedComponents C => S) (legs s)
        (CategoryTheory.ConnectedComponents.mk j)
      uniq := by
        intro s m hm
        apply Sigma.hom_ext
        intro b
        rw [Sigma.ι_desc]
        refine Quotient.inductionOn b ?_
        intro j
        exact hm j }
  refine ⟨⟨t⟩, fun h => ?_⟩
  let j := Classical.choice (inferInstance : Nonempty C)
  let _ : Unique (CategoryTheory.ConnectedComponents C) :=
    { default := CategoryTheory.ConnectedComponents.mk j
      uniq := by
        intro b
        refine Quotient.inductionOn b ?_
        intro i
        exact Quotient.sound (isPreconnected_zigzag i j) }
  exact ⟨coproductUniqueIso (fun _ : CategoryTheory.ConnectedComponents C => S)⟩
