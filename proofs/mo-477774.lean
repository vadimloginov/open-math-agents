import OMAStatements.S_mo_477774
import Mathlib

-- Problem: mo-477774
-- Upstream: https://mathoverflow.net/questions/477774
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_477774

open OMA.S_mo_477774

lemma relExt {X Y : Type} {R S : ParBij X Y}
    (h : ∀ x y, R.rel x y ↔ S.rel x y) : R = S := by
  have e : R.rel = S.rel := funext fun x => funext fun y => propext (h x y)
  cases R
  cases S
  cases e
  rfl

lemma domain {X Y : Type} (R : ParBij X Y) (x z : X) :
    (pbComp R (pbDagger R)).rel x z ↔ x = z ∧ ∃ y, R.rel x y := by
  constructor
  · rintro ⟨y, h, k⟩
    exact ⟨R.injective x z y h k, y, h⟩
  · rintro ⟨rfl, y, h⟩
    exact ⟨y, h, h⟩

end OMA.Aux_mo_477774

open OMA.S_mo_477774 OMA.Aux_mo_477774

theorem OMA.solution : type_of% @OMA.S_mo_477774.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y R
    apply relExt
    simp [pbComp, pbId]
  · intro X Y R
    apply relExt
    simp [pbComp, pbId]
  · intro W X Y Z R S T
    apply relExt
    intro w z
    constructor
    · rintro ⟨y, ⟨x, h, k⟩, l⟩
      exact ⟨x, h, y, k, l⟩
    · rintro ⟨x, h, y, k, l⟩
      exact ⟨y, ⟨x, h, k⟩, l⟩
  · intro X Y R
    rfl
  · intro X
    apply relExt
    exact fun _ _ => eq_comm
  · intro X Y Z R S
    apply relExt
    exact fun _ _ => exists_congr fun _ => and_comm
  · intro X Y R
    apply relExt
    intro x y
    constructor
    · rintro ⟨z, h, k⟩
      exact ((domain R x z).mp h).1.symm ▸ k
    · intro h
      exact ⟨x, ⟨y, h, h⟩, h⟩
  · intro X Y Z R S
    apply relExt
    intro x z
    change (∃ u, (pbComp R (pbDagger R)).rel x u ∧
      (pbComp S (pbDagger S)).rel u z) ↔
      ∃ u, (pbComp S (pbDagger S)).rel x u ∧ (pbComp R (pbDagger R)).rel u z
    simp only [domain]
    constructor <;> rintro ⟨u, ⟨rfl, h⟩, rfl, k⟩ <;> exact ⟨x, ⟨rfl, k⟩, rfl, h⟩
