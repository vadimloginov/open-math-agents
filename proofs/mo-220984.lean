import OMAStatements.S_mo_220984
import Mathlib

-- Problem: mo-220984
-- Upstream: https://mathoverflow.net/questions/220984
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open CategoryTheory
open OMA.S_mo_220984

theorem OMA.solution : type_of% @OMA.S_mo_220984.main := by
  intro C inst
  let f := Quotient.mk (isoSetoid C)
  have bij (S : Set C) (h : IsSkeletonSet S) :
      Function.Bijective (fun x : S => f x.val) := by
    constructor
    · intro x y he
      exact Subtype.ext (h.1 _ x.property _ y.property (Quotient.exact he))
    · intro q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      obtain ⟨y, hy, e⟩ := h.2 x
      exact ⟨⟨y, hy⟩, (Quotient.sound (s := isoSetoid C) e).symm⟩
  let E (S : Set C) (h : IsSkeletonSet S) := Equiv.ofBijective _ (bij S h)
  constructor
  · constructor
    · rintro ⟨S, h⟩
      exact ⟨fun q => ((E S h).symm q).val, (E S h).apply_symm_apply⟩
    · rintro ⟨s, hs⟩
      refine ⟨Set.range s, ?_, ?_⟩
      · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ e
        have he := Quotient.sound (s := isoSetoid C) e
        rw [hs, hs] at he
        exact congrArg s he
      · intro x
        exact ⟨s (f x), ⟨_, rfl⟩, Quotient.exact (hs (f x)).symm⟩
  · intro S T h k
    refine ⟨(E S h).trans (E T k).symm, fun x => ?_⟩
    exact Quotient.exact ((E T k).apply_symm_apply (E S h x)).symm
