import OMAStatements.S_mo_169153
import Mathlib

-- Problem: mo-169153
-- Upstream: https://mathoverflow.net/questions/169153
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_169153.main := by
  intro E _ _ _ D k M_D M_E A C hd hD hE hC
  have decomp (u : D) : A u = ∑ i, ∑ j, M_E i (A (M_D j u)) := by
    simp only [← map_sum, hD, hE]
  let K := ∑ i, ∑ j, C i j
  have bound (u : D) : ‖A u‖ ≤ K * ‖D.subtype u‖ := by
    rw [decomp]
    simp only [K, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hC i j u)
  have dense : DenseRange D.subtype := by
    change Dense (Set.range ((↑) : D → E))
    simpa using hd
  refine ⟨decomp, bound, A.extendOfNorm D.subtype, ⟨?_, ?_⟩, ?_⟩
  · exact LinearMap.extendOfNorm_eq (f := A) dense ⟨K, bound⟩
  · exact LinearMap.norm_extendOfNorm_apply_le (f := A) dense K bound
  · intro B hB
    exact (LinearMap.extendOfNorm_unique (f := A) dense K bound B
      (LinearMap.ext hB.1)).symm
