import OMAStatements.S_mo_405567
import Mathlib

-- Problem: mo-405567
-- Upstream: https://mathoverflow.net/questions/405567
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_405567.main := by
  have diag (α : Type) (f : α → Set α) :
      {a : α | a ∉ f a} ∉ Set.range f := by
    rintro ⟨x, hx⟩
    have h : x ∈ f x ↔ x ∉ f x := Set.ext_iff.mp hx x
    exact iff_not_self h
  have ns (α : Type) (f : α → Set α) : ¬ Function.Surjective f :=
    fun h => diag α f (h _)
  refine ⟨diag, ns, fun α => ⟨fun e => ns α e e.surjective⟩, ?_⟩
  intro α β j
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro S
    simp [Set.image_image]
  · intro T
    simp [Set.image_image]
  · intro p
    refine Sym2.inductionOn p fun a b => ?_
    simp only [Sym2.map_mk, Equiv.symm_apply_apply]
  · intro p
    refine Sym2.inductionOn p fun a b => ?_
    simp only [Sym2.map_mk, Equiv.apply_symm_apply]
