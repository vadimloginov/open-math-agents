import OMAStatements.S_mo_172386
import Mathlib

-- Problem: mo-172386
-- Upstream: https://mathoverflow.net/questions/172386
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory Limits


open OMA.S_mo_172386

theorem OMA.solution : type_of% @OMA.S_mo_172386.main := by
  intro C _ _ _ X Y f
  have fac : relDiag f ≫ pbToProd f = absDiag X := by
    apply prod.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd, prod.lift_fst, prod.lift_snd, relDiag, pbToProd, absDiag]
  have sq : IsPullback (pbToProd f) (pullback.fst f f ≫ f) (prod.map f f) (absDiag Y) := by
    apply IsPullback.mk'
    · apply prod.hom_ext <;> simp [prod.lift_fst, prod.lift_snd, pbToProd, absDiag, pullback.condition]
    · intro T u v h _
      apply pullback.hom_ext
      · simpa [prod.lift_fst, prod.lift_snd, pbToProd] using congrArg (fun k => k ≫ prod.fst) h
      · simpa [prod.lift_fst, prod.lift_snd, pbToProd] using congrArg (fun k => k ≫ prod.snd) h
    · intro T a b h
      have h₁ : (a ≫ prod.fst) ≫ f = b := by
        simpa [prod.lift_fst, prod.lift_snd, absDiag] using congrArg (fun k => k ≫ prod.fst) h
      have h₂ : (a ≫ prod.snd) ≫ f = b := by
        simpa [prod.lift_fst, prod.lift_snd, absDiag] using congrArg (fun k => k ≫ prod.snd) h
      refine ⟨pullback.lift _ _ (h₁.trans h₂.symm), ?_, ?_⟩
      · apply prod.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd, prod.lift_fst, prod.lift_snd, pbToProd]
      · rw [← Category.assoc, pullback.lift_fst, h₁]
  refine ⟨fac, sq, ?_⟩
  intro P comp base hy hr
  rw [← fac]
  exact comp _ _ hr (base sq hy)
