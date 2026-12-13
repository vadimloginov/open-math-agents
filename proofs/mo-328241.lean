import OMAStatements.S_mo_328241
import Mathlib

-- Problem: mo-328241
-- Upstream: https://mathoverflow.net/questions/328241
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory SimplexCategory OMA.S_mo_328241

theorem OMA.solution : type_of% @OMA.S_mo_328241.main := by
  intro m n f
  let W : MorphismProperty SimplexCategory := fun _ _ g => Generated g.toOrderHom
  have : W.IsMultiplicative := {
    id_mem X := Generated.id X.len
    comp_mem _ _ hf hg := Generated.comp hg hf }
  have h : W = ⊤ := by
    apply SimplexCategory.morphismProperty_eq_top
    · intro k i
      change Generated (Fin.succAboveOrderEmb i).toOrderHom
      have e : (Fin.succAboveOrderEmb i).toOrderHom = coface k i := by
        apply OrderHom.ext
        funext x
        change i.succAbove x = (if hx : x.val < i.val then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩)
        unfold Fin.succAbove
        split_ifs <;> first | rfl | (simp only [Fin.lt_def, Fin.val_castSucc] at *; omega)
      rw [e]
      exact Generated.coface k i
    · intro k j
      change Generated j.predAboveOrderHom
      have e : j.predAboveOrderHom = codegen k j := by
        apply OrderHom.ext
        funext x
        change j.predAbove x = (if hx : x.val ≤ j.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩)
        unfold Fin.predAbove
        by_cases h : x.val ≤ j.val
        · have hn : ¬ j.castSucc < x := not_lt_of_ge h
          rw [dif_neg hn, dif_pos h]
          rfl
        · have hp : j.castSucc < x := Nat.lt_of_not_ge h
          rw [dif_pos hp, dif_neg h]
          rfl
      rw [e]
      exact Generated.codegen k j
  change W (SimplexCategory.mkHom f)
  rw [h]
  trivial
