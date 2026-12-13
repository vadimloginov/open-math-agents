import OMAStatements.S_mo_339809
import Mathlib

-- Problem: mo-339809
-- Upstream: https://mathoverflow.net/questions/339809
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_339809

namespace OMA.Aux_mo_339809

lemma witness {X : Type} {A B : X → X → ℂ} {x z : X}
    (h : kMul A B x z ≠ 0) : ∃ y, A x y ≠ 0 ∧ B y z ≠ 0 := by
  by_contra! hn
  apply h
  have hz (y : X) : A x y * B y z = 0 := by
    by_cases ha : A x y = 0
    · exact mul_eq_zero_of_left ha _
    · exact mul_eq_zero_of_right _ (hn y ha)
  simp [kMul, hz]

end OMA.Aux_mo_339809

theorem OMA.solution : type_of% @OMA.S_mo_339809.main := by
  intro X inst A B r s pa pb fa fb
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨ha, hb⟩ := max_lt_iff.mp h
    simp [pa x y ha, pb x y hb]
  · intro x
    apply ((fa.1 x).union (fb.1 x)).subset
    intro y h
    exact not_and_or.mp (fun ⟨ha, hb⟩ => h (by simp [ha, hb]))
  · intro y
    apply ((fa.2 y).union (fb.2 y)).subset
    intro x h
    exact not_and_or.mp (fun ⟨ha, hb⟩ => h (by simp [ha, hb]))
  · intro x z h
    by_contra hn
    obtain ⟨y, ha, hb⟩ := OMA.Aux_mo_339809.witness hn
    exact h.not_ge ((dist_triangle x y z).trans
      (add_le_add (le_of_not_gt (ha ∘ pa x y)) (le_of_not_gt (hb ∘ pb y z))))
  · intro x
    apply ((fa.1 x).biUnion (t := fun y => {z | B y z ≠ 0}) (fun y _ => fb.1 y)).subset
    intro z h
    obtain ⟨y, ha, hb⟩ := OMA.Aux_mo_339809.witness h
    exact Set.mem_iUnion₂.mpr ⟨y, ha, hb⟩
  · intro z
    apply ((fb.2 z).biUnion (t := fun y => {x | A x y ≠ 0}) (fun y _ => fa.2 y)).subset
    intro x h
    obtain ⟨y, ha, hb⟩ := OMA.Aux_mo_339809.witness h
    exact Set.mem_iUnion₂.mpr ⟨y, hb, ha⟩
  · intro x y h
    rw [kAdj, pa y x (by rwa [dist_comm]), star_zero]
  · simpa [HasFinSupport, kAdj] using And.intro fa.2 fa.1
  · funext x z
    simp only [kAdj, kMul, tsum_star, star_mul]
  · funext x y
    exact star_star _
