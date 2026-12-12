import OMAStatements.S_mo_280826
import Mathlib

-- Problem: mo-280826
-- Upstream: https://mathoverflow.net/questions/280826
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_280826.main := by
  intro F _ f hf
  classical
  have hs := Polynomial.SplittingField.splits f
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨hs⟩
  have hd := Subgroup.card_dvd_of_injective _
    (Polynomial.Gal.galActionHom_injective f f.SplittingField)
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := f.rootSet f.SplittingField),
    Polynomial.card_rootSet_eq_natDegree hf hs] at hd
  exact hd
