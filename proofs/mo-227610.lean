import OMAStatements.S_mo_227610
import Mathlib

-- Problem: mo-227610
-- Upstream: https://mathoverflow.net/questions/227610
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_227610.main := by
  intro n
  constructor
  · constructor
    · intro f
      exact ⟨Equiv.refl _, fun _ => rfl⟩
    · rintro f g ⟨π, h⟩
      refine ⟨π.symm, fun x => ?_⟩
      rw [h, Function.comp_assoc, π.symm_comp_self, Function.comp_id]
    · rintro f g k ⟨π, h⟩ ⟨σ, j⟩
      exact ⟨σ.trans π, fun x => (h x).trans (j (x ∘ π))⟩
  · rintro f g ⟨π, h⟩
    let e : Equiv.Perm (Fin n → Bool) :=
      { toFun := fun x => x ∘ π
        invFun := fun x => x ∘ π.symm
        left_inv := fun x => by funext i; simp
        right_inv := fun x => by funext i; simp }
    apply Finset.card_equiv e
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]
    rfl
