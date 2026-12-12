import OMAStatements.S_mo_235581
import Mathlib

-- Problem: mo-235581
-- Upstream: https://mathoverflow.net/questions/235581
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_235581
open OMA.S_mo_235581

noncomputable def splitPair (p : GrPlus22) : S2 × S2 :=
  (⟨(p.val 0 + p.val 5, p.val 1 - p.val 4, p.val 2 + p.val 3), by
    dsimp
    linear_combination p.property.2 + 2 * p.property.1⟩,
   ⟨(p.val 0 - p.val 5, p.val 1 + p.val 4, p.val 2 - p.val 3), by
    dsimp
    linear_combination p.property.2 - 2 * p.property.1⟩)

noncomputable def joinPair (q : S2 × S2) : GrPlus22 :=
  let a := q.1.val
  let b := q.2.val
  ⟨![(a.1 + b.1) / 2, (a.2.1 + b.2.1) / 2, (a.2.2 + b.2.2) / 2,
     (a.2.2 - b.2.2) / 2, (b.2.1 - a.2.1) / 2, (a.1 - b.1) / 2], by
    constructor
    · simp [a, b]
      linear_combination q.1.property / 4 - q.2.property / 4
    · simp [a, b]
      linear_combination q.1.property / 2 + q.2.property / 2⟩

theorem equivExists : Nonempty (GrPlus22 ≃ S2 × S2) := by
  refine ⟨⟨splitPair, joinPair, ?_, ?_⟩⟩
  · intro p
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [joinPair, splitPair]
  · intro q
    apply Prod.ext <;> apply Subtype.ext <;>
      simp [splitPair, joinPair, Prod.ext_iff] <;> refine ⟨?_, ?_, ?_⟩ <;> ring

end OMA.Aux_mo_235581

theorem OMA.solution : type_of% @OMA.S_mo_235581.main := by
  refine ⟨?_, OMA.Aux_mo_235581.equivExists⟩
  intro u v hu hv huv
  simp [OMA.S_mo_235581.wedge]
  constructor
  · ring
  · linear_combination (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * hu + hv -
      (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) * huv
